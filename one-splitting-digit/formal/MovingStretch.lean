import MovingSerial

/-! Effective stretching of serial time.  The nth possible tick is
delayed even if the worker happens not to emit anything there. -/
namespace Moving.Serial
open StopOctal Binary Effective

def Computable (f : Nat → Nat) :=
  ∀ {X : Type} {C : Context X} {n : X → Nat},
    Number C n → Number C (fun x => f (n x))

structure Rate where
  h : Nat → Nat
  mono : Rising h
  unbounded : ∀ k, ∃ n, k≤h n
  ready : Computable h

structure Calendar where
  time : Nat → Nat
  early : ∀ i, i≤time i
  strict : ∀ {i j}, i<j → time i<time j
  ready : Computable time

namespace Rate

def Threshold (r : Rate) (i t : Nat) :=
  4*(i+1)≤r.h t ∧ 1≤t

theorem exists_min (r : Rate) (i : Nat) :
    ∃ t, r.Threshold i t ∧ ∀ n, n<t → ¬r.Threshold i n := by
  obtain ⟨n,hn⟩ := r.unbounded (4*(i+1))
  have he : r.Threshold i (n+1) :=
    ⟨Nat.le_trans hn (r.mono (Nat.le_succ n)),Nat.succ_pos _⟩
  suffices ∀ m, r.Threshold i m → ∃ t, r.Threshold i t ∧ ∀ n, n<t → ¬r.Threshold i n from
    this _ he
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro h
    by_cases e : ∃ t, t<m ∧ r.Threshold i t
    · obtain ⟨t,ht,hx⟩ := e
      exact ih t ht hx
    · exact ⟨m,h,fun t ht hx => e ⟨t,ht,hx⟩⟩

noncomputable def gap (r : Rate) (i : Nat) := Classical.choose (r.exists_min i)

theorem gap_spec (r : Rate) (i : Nat) :
    r.Threshold i (r.gap i) ∧ ∀ n, n<r.gap i → ¬r.Threshold i n :=
  Classical.choose_spec (r.exists_min i)

theorem gap_ready (r : Rate) : Computable r.gap := by
  intro X C n hn
  apply least_total (fun x k => decide (4*(n x+1)≤r.h k) && decide (1≤k))
  · intro t _
    have hk : Number (C.extend num t) Prod.snd := current C num t
    exact (((numer _ 4).mul (Number.inc (hn.lift num t))).le (r.ready hk)).conj
      ((numer _ 1).le hk)
  · intro x
    simp only [Bool.and_eq_true,decide_eq_true_eq]
    exact (r.gap_spec _).1
  · intro x k hk
    apply Bool.eq_false_iff.mpr
    intro h
    exact (r.gap_spec _).2 k hk ⟨of_decide_eq_true (Bool.and_eq_true _ _ |>.mp h).1,of_decide_eq_true (Bool.and_eq_true _ _ |>.mp h).2⟩

theorem gap_mono (r : Rate) : Rising r.gap := by
  intro i j hij
  have h := (r.gap_spec j).1
  exact Nat.le_of_not_lt fun e =>
    (r.gap_spec i).2 _ e ⟨by have := h.1;omega,h.2⟩

noncomputable def atTime (r : Rate) (i : Nat) := (i+1)*r.gap i

theorem spacing (r : Rate) {i j : Nat} (h : i<j) : r.atTime i+r.gap j≤r.atTime j := by
  have h1 := Nat.mul_le_mul_left (i+1) (r.gap_mono (Nat.le_of_lt h))
  have h2 := Nat.mul_le_mul_right (r.gap j) (show i+1≤j by omega)
  unfold atTime
  rw [Nat.succ_mul j]
  omega

noncomputable def schedule (r : Rate) : Calendar where
  time := r.atTime
  early i := Nat.le_trans (Nat.le_succ i)
    (Nat.le_mul_of_pos_right _ (r.gap_spec i).1.2)
  strict := by
    intro i j h
    have := r.spacing h
    have := (r.gap_spec j).1.2
    omega
  ready := fun hi => hi.inc.mul (r.gap_ready hi)

theorem growth (r : Rate) (i : Nat) : 4*(i+1) ≤ r.h (r.schedule.time i) :=
  Nat.le_trans (r.gap_spec i).1.1
    (r.mono (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)))

theorem spread (r : Rate) {i j : Nat} (h : i<j) :
    4*(j+1) ≤ r.h (r.schedule.time j-r.schedule.time i) := by
  have he : r.atTime i+r.gap j≤r.atTime j := r.spacing h
  exact Nat.le_trans (r.gap_spec _).1.1 (r.mono (show r.gap j≤r.atTime j-r.atTime i by omega))

end Rate

namespace Calendar

def tick (d : Calendar) (o : Nat) (p : Test) (w : Bits) (t : Nat) :=
  (List.range (t+1)).any (fun i => decide (d.time (3*i+o)=t) && p w i)

theorem tick_iff (d : Calendar) (o : Nat) (p : Test) (w : Bits) (t : Nat) :
    d.tick o p w t=true ↔ ∃ i, d.time (3*i+o)=t ∧ p w i=true := by
  simp only [tick,List.any_eq_true,List.mem_range,Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨i,_,hi⟩; exact ⟨i,hi⟩
  · rintro ⟨i,e,h⟩; exact ⟨i,by have := d.early (3*i+o);omega,e,h⟩

theorem checked (d : Calendar) (o : Nat) {p : Test} (h : Checks p) :
    Checks (d.tick o p) := by
  intro X C w t hw ht
  have len : Gets C (fun x => t x+1) := ht.inc
  have h0 : Gets C t := ht
  apply len.range.any (fun x i => decide (d.time (3*i+o)=t x) && p (w x) i)
  intro Y D r e i hi
  exact ((d.ready (((numer D 3).mul hi.nat).add (numer D o))).equals (h0.weaken e).nat).conj
    (h (hw.weaken e) hi.nat)

theorem reflect (d : Calendar) {i j : Nat} (h : d.time i<d.time j) : i<j := by
  apply Nat.lt_of_not_ge
  intro e
  rcases Nat.eq_or_lt_of_le e with rfl|lt
  · omega
  · have := d.strict lt;omega

theorem no_overlap (d : Calendar) {o b t : Nat} {P Q : Test} {w : Bits}
    (ho : o<3) (hb : b<3) (hne : o≠b)
    (hu : d.tick o P w t=true) (hv : d.tick b Q w t=true) : False := by
  obtain ⟨i,hi,_⟩ := (d.tick_iff _ _ _ _).mp hu
  obtain ⟨j,hj,_⟩ := (d.tick_iff _ _ _ _).mp hv
  rcases Nat.lt_trichotomy (3*i+o) (3*j+b) with lt|eq|gt
  · have := d.strict lt;omega
  · omega
  · have := d.strict gt;omega

theorem count (d : Calendar) (o : Nat) (p : Test) (w : Bits) :
    size (fun i => d.tick o p w i=true)=size (fun i => p w i=true) := by
  apply Count.ext
  intro k
  constructor
  · rintro ⟨f,hf,hs⟩
    have choose (i : Nat) : ∃ j, i<k → d.time (3*j+o)=f i ∧ p w j=true := by
      by_cases h : i<k
      · obtain ⟨j,hj⟩ := (d.tick_iff _ _ _ _).mp (hf _ h)
        exact ⟨j,fun _ => hj⟩
      · exact ⟨0,fun e => False.elim (h e)⟩
    let g (i : Nat) := Classical.choose (choose i)
    have hg (i : Nat) (hi : i<k) : d.time (3*g i+o)=f i ∧ p w (g i)=true :=
      Classical.choose_spec (choose i) hi
    refine ⟨g,fun i hi => (hg i hi).2,?_⟩
    intro i j hij hj
    have h : f i < f j := hs i j hij hj
    rw [←(hg i (by omega)).1,←(hg j hj).1] at h
    have := d.reflect h
    omega
  · rintro ⟨f,hf,hs⟩
    refine ⟨fun i => d.time (3*f i+o),fun i hi =>
      (d.tick_iff _ _ _ _).mpr ⟨f i,rfl,hf i hi⟩,?_⟩
    intro i j hij hj
    have := hs i j hij hj
    exact d.strict (by omega)

end Calendar
end Moving.Serial
