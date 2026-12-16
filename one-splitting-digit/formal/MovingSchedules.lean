import MovingCandidates

/-! Effective counters. At stage t the two outputs are cumulative quotas.
At the first successful halt test both quotas are attained (one event
per step) and the program then halts. Silent stages remain legal.
No machine issuing two simultaneous events is required. -/
namespace Moving
open StopOctal Binary Effective

def cut (p : Test) (w : Bits) : Nat → Nat
  | 0 => 0
  | t+1 => if p w (cut p w t) then cut p w t else t+1

namespace Cut
variable {p : Test} {w : Bits} {t : Nat}

theorem ready (h : Checks p) : Ready (cut p) := by
  intro X C u t hu ht
  apply Ground.rec_number ht (fun x => cut p (u x))
    (fun x i z => if p (u x) z then z else i+1) (numer C 0)
  · intro r _
    have hz : Number (C.extend (prodCode num num) r) (fun y => y.2.2) := current_value C num r
    exact Boolean.ite num (u:=fun y => y.2.2) (v:=fun y => y.2.1+1)
      (h (hu.lift (prodCode num num) r) hz) hz (current_count C num r).inc
  · intro x i; rfl

theorem le (p : Test) (w : Bits) (t : Nat) : cut p w t≤t := by
  induction t with
  | zero => exact Nat.le_refl _
  | succ t ih => rw [cut]; split <;> omega

theorem rising (p : Test) (w : Bits) : Rising (cut p w) := by
  intro i j hij
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le hij
  clear hij
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih => have := le p w i; rw [←Nat.add_assoc,cut];split <;> omega

theorem current (p : Test) (w : Bits) (t : Nat) :
    cut p w t=t ∨ p w (cut p w t)=true := by
  cases t with
  | zero => exact .inl rfl
  | succ t => rw [cut]; split <;> simp_all

theorem stays (e : p w (cut p w t)=true) {i : Nat} (hi : t≤i) :
    cut p w i=cut p w t := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le hi
  clear hi
  induction n with
  | zero => rfl
  | succ n ih => rw [←Nat.add_assoc,cut,ih,ite_eq_left e]

theorem found (e : p w t=true) {i : Nat} (hi : t≤i) : p w (cut p w i)=true := by
  have h : p w (cut p w t)=true := (current p w t).elim (fun q => q.symm ▸ e) id
  rw [stays h hi]; exact h

theorem never (h : ¬∃ t, p w t=true) (i : Nat) : cut p w i=i :=
  (current p w i).resolve_right fun e => h ⟨_,e⟩

end Cut

structure Counter where
  fn : NatFn
  ready : Ready fn
  zero : ∀ w, fn w 0=0
  mono : ∀ w, Rising (fn w)

namespace Counter

def locked (f : Counter) (p : Test) (h : Checks p) : Counter where
  fn w i := f.fn w (cut p w i)
  ready := fun hw hi => f.ready hw (Cut.ready h hw hi)
  zero := fun w => f.zero w
  mono := fun w _ _ hi => f.mono w (Cut.rising p w hi)

def total (f : Counter) (w : Bits) := Count.sup (f.fn w)

theorem reached (f : Counter) {w : Bits} {t : Nat}
    (h : ∀ i, t≤i → f.fn w i=f.fn w t) :
    f.total w=Count.of (f.fn w t) := by
  apply Count.ext
  intro k
  constructor
  · rintro ⟨i,hi⟩
    exact Nat.le_trans hi ((Nat.le_total i t).elim (fun e => f.mono w e)
      (fun e => Nat.le_of_eq (h i e)))
  · intro e; exact ⟨t,e⟩

theorem frozen (f : Counter) {p : Test} (h : Checks p) {w : Bits} {t : Nat}
    (e : p w t=true) :
    (f.locked p h).total w=Count.of (f.fn w (cut p w t)) := by
  apply reached (t:=t) (f:=f.locked p h)
  intro i hi
  exact congrArg (f.fn w) (Cut.stays (Cut.found e (Nat.le_refl _)) hi)

theorem untouched (f : Counter) {p : Test} (h : Checks p) {w : Bits}
    (e : ¬∃ t, p w t=true) : (f.locked p h).total w=f.total w := by
  simp only [total,locked,Cut.never e]

theorem finite_iff (f : Counter) {p : Test} (h : Checks p) (w : Bits) :
    ((f.locked p h).total w).finite ↔ (∃ t, p w t=true) ∨ (f.total w).finite := by
  by_cases e : ∃ t, p w t=true
  · obtain ⟨i,hi⟩ := e
    rw [f.frozen h hi]
    exact iff_of_true (Count.of_finite _) (.inl ⟨i,hi⟩)
  · rw [f.untouched h e,or_iff_right e]

end Counter

structure Plan where
  stop : Test
  check : Checks stop
  records : Counter
  deletions : Counter

namespace Plan

def halt (P : Plan) (w : Bits) := ∃ t, P.stop w t=true
def U (P : Plan) := P.records.locked P.stop P.check
def V (P : Plan) := P.deletions.locked P.stop P.check

def stats (P : Plan) (w : Bits) : Stats where
  halt := P.halt w
  u := P.U.total w
  v := P.V.total w
  stopped := fun h =>
    ⟨(P.records.finite_iff P.check w).mpr (.inl h),
      (P.deletions.finite_iff P.check w).mpr (.inl h)⟩

theorem ceilings (P : Plan) (w : Bits) :
    ((P.stats w).u.finite ↔ P.halt w ∨ (P.records.total w).finite) ∧
    ((P.stats w).v.finite ↔ P.halt w ∨ (P.deletions.total w).finite) :=
  ⟨P.records.finite_iff P.check w,P.deletions.finite_iff P.check w⟩

end Plan

def candidate (p : Bits → Nat → Nat → Bool) (h : DoubleChecks p) : Counter :=
  ⟨Candidates.start (Candidates.b p),Candidates.start_ready (Candidates.ready h),
   Candidates.initial _,fun w => Candidates.start_mono (Candidates.mono p w)⟩

theorem counter_exists {B : Bits → Prop} (h : Transducer.SigmaTwo B) :
    ∃ f : Counter, ∀ w, (f.total w).finite ↔ B w := by
  obtain ⟨p,hp,h⟩ := checked_two.mp h
  refine ⟨candidate p hp,fun w => ?_⟩
  rw [h,Counter.total,Count.finite_sup]
  exact (Candidates.start_bound _ _).trans (Candidates.bounded p w)

def Model (P : Plan) (A B D : Bits → Prop) :=
  ∀ x, ((P.stats x).halt ↔ A x) ∧ ((P.stats x).u.finite ↔ B x) ∧
    ((P.stats x).v.finite ↔ D x)

/-- The full logical lower bound, independently of any circuit. -/
theorem schedule {A B D : Bits → Prop} (h : Admissible A B D) :
    ∃ P : Plan, Model P A B D := by
  obtain ⟨p,hp,ha⟩ := checked_one.mp h.first
  obtain ⟨u,hu⟩ := counter_exists h.second
  obtain ⟨v,hv⟩ := counter_exists h.third
  let Q : Plan := ⟨p,hp,u,v⟩
  refine ⟨Q,fun x => ?_⟩
  have halt : Q.halt x ↔ A x := (ha x).symm
  exact ⟨halt,(Q.ceilings x).1.trans
    ⟨fun e => e.elim (fun a => (h.inclusion x (halt.mp a)).1) (hu x).mp,
     fun e => .inr ((hu x).mpr e)⟩,
    (Q.ceilings x).2.trans
    ⟨fun e => e.elim (fun a => (h.inclusion x (halt.mp a)).2) (hv x).mp,
     fun e => .inr ((hv x).mpr e)⟩⟩

end Moving
