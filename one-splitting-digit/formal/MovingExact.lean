import MovingClassification

/-!
A lower semicomputable extended integer is the supremum of a total
effective nondecreasing counter, starting at zero.  Partial agreement on
A uses a machine-readable stage flag plus a machine-readable answer.
All outputs on A are correct; there is at least one there.  Nothing is
required elsewhere.  The first successful flag can always be retained.
-/
namespace Moving
open StopOctal Binary Effective

abbrev Profile := Bits → Count
def Lower (u : Profile) := ∃ f : Counter, ∀ w, f.total w=u w

def PartialOn (A : Bits → Prop) (u : Profile) :=
  ∃ (p : Test) (f : NatFn), Checks p ∧ Ready f ∧ ∀ w, A w →
    (∃ t, p w t=true) ∧ ∀ t, p w t=true → u w=Count.of (f w t)

structure Prescribable (A : Bits → Prop) (u v : Profile) : Prop where
  ce : Transducer.SigmaOne A
  left : Lower u
  right : Lower v
  stop_left : PartialOn A u
  stop_right : PartialOn A v

def Joint (A : Bits → Prop) (u v : Profile) :=
  ∃ (p : Test) (f g : NatFn), Checks p ∧ Ready f ∧ Ready g ∧
    (∀ w, A w ↔ ∃ t, p w t=true) ∧
    ∀ w t, p w t=true → u w=Count.of (f w t) ∧ v w=Count.of (g w t)

variable {A : Bits → Prop} {u v : Profile}

theorem PartialOn.finite (h : PartialOn A u) {w : Bits} (ha : A w) : (u w).finite := by
  obtain ⟨p,f,_,_,d⟩ := h
  obtain ⟨⟨t,ht⟩,hu⟩ := d w ha
  rw [hu t ht]
  exact Count.of_finite _

def reached (p : Test) (w : Bits) (t : Nat) := p w (cut p w t)
def readAt (p : Test) (f : NatFn) (w : Bits) (t : Nat) := f w (cut p w t)

theorem reached_check {p : Test} (h : Checks p) : Checks (reached p) :=
  fun hw ht => h hw (Cut.ready h hw ht)

theorem readAt_ready {p : Test} {f : NatFn} (h : Checks p) (hf : Ready f) :
    Ready (readAt p f) := fun hw ht => hf hw (Cut.ready h hw ht)

theorem synchronized :
    Joint A u v ↔ Transducer.SigmaOne A ∧ PartialOn A u ∧ PartialOn A v := by
  constructor
  · rintro ⟨p,f,g,hp,hf,hg,ha,h⟩
    exact ⟨checked_one.mpr ⟨p,hp,ha⟩,
      ⟨p,f,hp,hf,fun w hw => ⟨(ha w).mp hw,fun t ht => (h w t ht).1⟩⟩,
      ⟨p,g,hp,hg,fun w hw => ⟨(ha w).mp hw,fun t ht => (h w t ht).2⟩⟩⟩
  · rintro ⟨a,⟨p,f,hp,hf,hu⟩,⟨q,g,hq,hg,hv⟩⟩
    obtain ⟨r,hr,ha⟩ := checked_one.mp a
    let d := fun w t => reached r w t && reached p w t && reached q w t
    have hd : Checks d := fun hw ht =>
      ((reached_check hr hw ht).conj (reached_check hp hw ht)).conj (reached_check hq hw ht)
    have he (w : Bits) (t : Nat) (h : d w t=true) :
        A w ∧ reached p w t=true ∧ reached q w t=true := by
      simp only [d,Bool.and_eq_true] at h
      exact ⟨(ha w).mpr ⟨_,h.1.1⟩,h.1.2,h.2⟩
    refine ⟨d,readAt p f,readAt q g,hd,readAt_ready hp hf,readAt_ready hq hg,?_,?_⟩
    · intro w
      constructor
      · intro hw
        obtain ⟨i,hi⟩ := (ha w).mp hw
        obtain ⟨j,hj⟩ := (hu w hw).1
        obtain ⟨k,hk⟩ := (hv w hw).1
        refine ⟨i+j+k,?_⟩
        simp only [d,reached,Bool.and_eq_true]
        exact ⟨⟨Cut.found hi (by omega),Cut.found hj (by omega)⟩,Cut.found hk (by omega)⟩
      · rintro ⟨t,ht⟩; exact (he w t ht).1
    · intro w t ht
      obtain ⟨hw,h1,h2⟩ := he w t ht
      exact ⟨(hu w hw).2 _ h1,(hv w hw).2 _ h2⟩

namespace Fill
variable {p : Test} {f : NatFn} {a : Counter}

/-- If a certificate is ready at t, finish paying its quota at stage t+1;
otherwise use the t-th approximation. The offset preserves the zero start. -/
def exactAt (p : Test) (f : NatFn) (a : Counter) (w : Bits) (t : Nat) :=
  if reached p w t then readAt p f w t else a.fn w t

theorem ready (hp : Checks p) (hf : Ready f) (a : Counter) :
    Ready (exactAt p f a) := by
  intro X C w t hw ht
  exact Boolean.ite num (u:=fun x => readAt p f (w x) (t x)) (v:=fun x => a.fn (w x) (t x))
    (reached_check hp hw ht) (readAt_ready hp hf hw ht) (a.ready hw ht)

theorem value (hu : ∀ w, a.total w=u w)
    (he : ∀ w t, p w t=true → u w=Count.of (f w t)) (w : Bits) (t : Nat)
    (h : reached p w t=true) : a.total w=Count.of (exactAt p f a w t) := by
  rw [exactAt,ite_eq_left h,hu]
  exact he w _ h

theorem rising (hu : ∀ w, a.total w=u w)
    (he : ∀ w t, p w t=true → u w=Count.of (f w t)) (w : Bits) :
    Rising (exactAt p f a w) := by
  intro i j hij
  by_cases hi : reached p w i=true
  · have e : cut p w j=cut p w i := Cut.stays hi hij
    unfold reached at hi
    simp only [exactAt,readAt,reached,e,hi,ite_true,Nat.le_refl]
  · rw [exactAt,ite_eq_right hi]
    by_cases hj : reached p w j=true
    · have h : (a.total w).has (a.fn w i) := ⟨i,Nat.le_refl _⟩
      rw [value hu he w j hj] at h
      exact h
    · rw [exactAt,ite_eq_right hj]
      exact a.mono w hij

def stop (p : Test) (w : Bits) (t : Nat) := decide (0<t) && p w (t-1)

theorem checks (hp : Checks p) : Checks (stop p) :=
  fun hw ht => ht.positive.conj (hp hw ht.pred)

theorem halted (p : Test) (w : Bits) :
    (∃ t, stop p w t=true) ↔ ∃ n, p w n=true := by
  constructor
  · rintro ⟨t,ht⟩
    exact ⟨t-1,(Bool.and_eq_true _ _ |>.mp ht).2⟩
  · rintro ⟨n,hn⟩
    exact ⟨n+1,by simp [stop,hn]⟩

theorem produce (hp : Checks p) (hf : Ready f) (hu : ∀ w, a.total w=u w)
    (he : ∀ w t, p w t=true → u w=Count.of (f w t)) :
    ∃ b : Counter, ∀ w, (b.locked (stop p) (checks hp)).total w=u w := by
  let b : Counter := ⟨Candidates.start (exactAt p f a), Candidates.start_ready (ready hp hf a),
    Candidates.initial _, fun w => Candidates.start_mono (rising hu he w)⟩
  refine ⟨b,fun w => ?_⟩
  by_cases r : ∃ t, stop p w t=true
  · obtain ⟨t,ht⟩ := r
    rw [b.frozen (checks hp) ht]
    let i := cut (stop p) w t
    have hv : stop p w i=true := Cut.found ht (Nat.le_refl _)
    obtain ⟨hi,ha⟩ := Bool.and_eq_true _ _ |>.mp hv
    have hpos := of_decide_eq_true hi
    have hh : reached p w (i-1)=true := Cut.found ha (Nat.le_refl _)
    change Count.of (Candidates.start (exactAt p f a) w i)=_
    rw [Candidates.start,ite_eq_left hpos,←value hu he w _ hh,hu]
  · have hn := mt (halted p w).mpr r
    rw [b.untouched (checks hp) r,←hu w]
    apply Count.ext
    intro k
    constructor
    · rintro ⟨t,ht⟩
      cases t with
      | zero => exact (a.total w).down ht (a.total w).zero
      | succ t =>
        have hv : ¬reached p w t=true := fun h => hn ⟨_,h⟩
        exact ⟨t,by simpa [b,Candidates.start,exactAt,hv] using ht⟩
    · rintro ⟨t,ht⟩
      have hv : ¬reached p w t=true := fun h => hn ⟨_,h⟩
      exact ⟨t+1,by simpa [b,Candidates.start,exactAt,hv] using ht⟩

end Fill

def ExactPlan (P : Plan) (A : Bits → Prop) (u v : Profile) :=
  (∀ w, P.halt w ↔ A w) ∧ (∀ w, (P.stats w).u=u w) ∧ (∀ w, (P.stats w).v=v w)

theorem exact_plan :
    (∃ P, ExactPlan P A u v) ↔ Prescribable A u v := by
  constructor
  · rintro ⟨P,ha,hu,hv⟩
    have hj : Joint A u v := by
      refine ⟨P.stop,P.U.fn,P.V.fn,P.check,P.U.ready,P.V.ready,fun w => (ha w).symm,?_⟩
      intro w t ht
      rw [←hu,←hv]
      exact ⟨P.records.frozen P.check ht,P.deletions.frozen P.check ht⟩
    obtain ⟨h1,h2,h3⟩ := synchronized.mp hj
    exact ⟨h1,⟨P.U,hu⟩,⟨P.V,hv⟩,h2,h3⟩
  · intro h
    obtain ⟨p,f,g,hp,hf,hg,ha,he⟩ := synchronized.mpr ⟨h.ce,h.stop_left,h.stop_right⟩
    obtain ⟨a,ha'⟩ := h.left
    obtain ⟨b,hb'⟩ := h.right
    obtain ⟨r,hr⟩ := Fill.produce hp hf ha' (fun w t h => (he w t h).1)
    obtain ⟨d,hd⟩ := Fill.produce hp hg hb' (fun w t h => (he w t h).2)
    exact ⟨⟨Fill.stop p,Fill.checks hp,r,d⟩,fun w => (Fill.halted p w).trans (ha w).symm,hr,hd⟩

end Moving
