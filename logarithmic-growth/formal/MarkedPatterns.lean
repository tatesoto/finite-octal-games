import MarkedGeometric

/-! Exponential subword complexity along the *same* fixed ruler.
A computable test indexes a finite word by k and spells it starting
at k². Every finite pattern occurs arbitrarily late. -/
namespace StopOctal.Marked

open Effective Binary WordCode Second.Universal

namespace UniversalWord

def slot (n k : Nat) :=
  (decide (k*k≤n) && decide (n<(k+1)*(k+1))) &&
    ((unrank k)[n-k*k]?).getD false

def probe (n : Nat) := (List.range (n+1)).any (slot n)

theorem length_bound (w : Bits) : w.length≤rankBits w := by
  induction w with
  | nil => exact Nat.le_refl _
  | cons b w ih => cases b <;> simp only [List.length_cons,rankBits] <;> omega

theorem square_ge (k : Nat) : k≤k*k := by
  cases k with
  | zero => decide
  | succ k => rw [Nat.mul_succ];omega

theorem slot_exact {k n : Nat} (hl : k*k≤n) (hu : n<(k+1)*(k+1)) :
    probe n=((unrank k)[n-k*k]?).getD false := by
  apply Bool.eq_iff_iff.mpr
  simp only [probe,slot,List.any_eq_true,List.mem_range,Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨j,_,⟨h1,h2⟩,hj⟩
    have he : j=k := by
      rcases Nat.lt_trichotomy j k with h|h|h
      · have := Nat.mul_self_le_mul_self (show j+1≤k by omega)
        omega
      · exact h
      · have := Nat.mul_self_le_mul_self (show k+1≤j by omega)
        omega
    rwa [←he]
  · intro hh
    have := square_ge k
    exact ⟨k,by omega,⟨hl,hu⟩,hh⟩

theorem probe_letter (w : Bits) {i : Nat} (hi : i<w.length) :
    probe (rankBits w*rankBits w+i)=w[i] := by
  have hb := length_bound w
  rw [slot_exact (k:=rankBits w) (by omega) (by rw [Nat.mul_succ,Nat.succ_mul];omega),
      unrank_rank,Nat.add_sub_cancel_left,List.getElem?_eq_getElem hi]
  rfl

theorem recurrent (w : Bits) (B : Nat) :
    ∃ s, B≤s ∧ ∀ i (hi : i<w.length), probe (s+i)=w[i] := by
  let t := w ++ List.replicate B false
  have ht : t.length=w.length+B := by simp [t]
  have hb := length_bound t
  have hs := square_ge (rankBits t)
  refine ⟨rankBits t*rankBits t,by omega,fun i hi => ?_⟩
  rw [probe_letter t (by omega)]
  exact List.getElem_append_left hi

variable {X : Type} {C : Context X} {k n : X → Nat}

theorem slot_ready (hn : Number C n) (hk : Number C k) :
    Boolean C (fun x => slot (n x) (k x)) := by
  have hw : Many C bit (fun x => unrank (k x)) := by
    simpa using bitMap (unrank_ready hk) bit id
  have h1 := hk.mul hk
  have h2 := hk.inc.mul hk.inc
  exact ((h1.le hn).conj (hn.lt h2)).conj (Source.indexed hw (hn.sub h1) false)

theorem probe_ready (hn : Number C n) : Boolean C (fun x => probe (n x)) := by
  have hm : Gets C n := hn
  have ht : Gets C (fun x => n x+1) := hn.inc
  apply (ht.range.any (fun x i => slot (n x) i) ?_).bool
  intro Y D r e i hi
  exact slot_ready (hm.weaken e).nat hi.nat

theorem sigma : Second.SigmaTwo (fun w => probe (rankBits w)=true) := by
  let name := fun z : Bits × Nat => Second.arg z.1 z.2
  have h : Computes (inputCtx name) (fun z => pair z.1 (num z.2)) := input_value name
  have hv := (probe_ready (first_pair h).rank).neg
  obtain ⟨T,hT⟩ := search name (fun z _ => !(probe (rankBits z.1))) (hv.lift num 1)
  refine ⟨T,fun w => ?_⟩
  have hr (k : Nat) : Accepts T (Second.arg w k) ↔ probe (rankBits w)=false := by
    simpa [name] using hT (w,k)
  simp [hr]

end UniversalWord

def FullStride (X : Nat → Prop) (D : Nat) :=
  0<D ∧ ∀ w : Bits, ∀ B : Nat, ∃ s, B≤s ∧
    ∀ i (hi : i<w.length), (X (s+D*i) ↔ w[i]=true)

def DistinctWindows (X : Nat → Prop) (L B k : Nat) :=
  ∃ start : Fin k → Nat, (∀ x, B ≤ start x) ∧
    ∀ x y, x ≠ y → ∃ i, i<L ∧ ¬(X (start x+i) ↔ X (start y+i))

theorem full_of_track {X : Nat → Prop} {D : Nat} (hd : 0<D) (r : Nat)
    (h : ∀ n, UniversalWord.probe n=true ↔ X (r+D*n)) : FullStride X D := by
  refine ⟨hd,fun w B => ?_⟩
  obtain ⟨x,hx,hw⟩ := UniversalWord.recurrent w B
  have hp := Nat.le_mul_of_pos_left x hd
  refine ⟨r+D*x,by omega,fun i hi => ?_⟩
  have hh := h (x+i)
  rw [hw i hi,Nat.mul_add,←Nat.add_assoc] at hh
  exact hh.symm

def pattern {m : Nat} (x : Fin (2^m)) : Bits :=
  List.ofFn (fun i : Fin m => x.val.testBit i.val)

theorem distinct_bits {m : Nat} {x y : Fin (2^m)} (h : x≠y) :
    ∃ i, i<m ∧ x.val.testBit i≠y.val.testBit i := by
  apply Classical.byContradiction
  intro he
  apply h
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i<m
  · exact Classical.byContradiction (fun hh => he ⟨i,hi,hh⟩)
  · have hp := Nat.pow_le_pow_right (by decide : 0<(2:Nat)) (show m≤i by omega)
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le x.isLt hp),
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le y.isLt hp)]

theorem FullStride.windows {X : Nat → Prop} {D : Nat} (h : FullStride X D)
    (L B : Nat) : DistinctWindows X L B (2^(L/D)) := by
  let m := L/D
  have ha (x : Fin (2^m)) := h.2 (pattern x) B
  let f := fun x => Classical.choose (ha x)
  have hz (x : Fin (2^m)) (i : Nat) (hi : i<m) : X (f x+D*i) ↔ x.val.testBit i=true := by
    have hk : i<(pattern x).length := by simp [pattern,hi]
    have hu := (Classical.choose_spec (ha x)).2 i hk
    unfold pattern at hk hu
    rw [List.getElem_ofFn] at hu
    exact hu
  refine ⟨f,fun x => (Classical.choose_spec (ha x)).1,?_⟩
  intro x y hxy
  obtain ⟨i,hi,he⟩ := distinct_bits hxy
  refine ⟨D*i,Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left hi h.1) (Nat.mul_div_le L D),?_⟩
  intro hx
  exact he (Bool.eq_iff_iff.mpr ((hz x i hi).symm.trans (hx.trans (hz y i hi))))

theorem FullStride.nonperiodic {X : Nat → Prop} {D : Nat} (h : FullStride X D) :
    ¬EventuallyPeriodic X := by
  rintro ⟨T,p,hp,hT⟩
  let w : Bits := true :: List.replicate p false
  obtain ⟨s,hs,hw⟩ := h.2 w T
  have hlo : 0<w.length := by simp [w]
  have hhi : p<w.length := by simp [w]
  have hx : X s := by
    have ht := (hw 0 hlo).mpr (by rfl)
    simpa using ht
  have hn : ¬X (s+D*p) := by
    intro ha
    have hh := (hw p hhi).mp ha
    obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hp)
    subst p
    simp [w] at hh
  have he (n : Nat) : X (s+n*p) := by
    induction n with
    | zero => simpa using hx
    | succ n ih =>
      rw [Nat.succ_mul,←Nat.add_assoc,←hT _ (by omega)]
      exact ih
  exact hn (he D)

namespace Port
variable {G : Nat → Rules} {F : Nat → Nat} {N M I : Nat}
variable (p : Port G F N M I) {V : OctalWord → Prop}
include p

theorem full_stride (hv : ∀ (T : Binary.Program) (w : Bits),
    V (literal G T w) ↔ ∃ k, ¬Accepts T (Second.arg w k)) :
    ∃ d : Nat, 0<d ∧ FullStride (stream F N M I V) (2^d) := by
  obtain ⟨r,d,hd,h⟩ := p.subsequence hv UniversalWord.sigma
  refine ⟨d,hd,full_of_track (Nat.pow_pos (by decide)) r ?_⟩
  intro n
  simpa only [rank_unrank] using h n

/-- For one fixed D, every suffix contains at least 2^(L/D) distinct
contiguous truth blocks of length L. The stream indexes the separate
games located at the geometric terminal distances, not heap sizes. -/
theorem exponential (hv : ∀ (T : Binary.Program) (w : Bits),
    V (literal G T w) ↔ ∃ k, ¬Accepts T (Second.arg w k)) :
    ∃ D : Nat, 0<D ∧ ¬EventuallyPeriodic (stream F N M I V) ∧
      ∀ L B : Nat, DistinctWindows (stream F N M I V) L B (2^(L/D)) := by
  obtain ⟨d,_,h⟩ := p.full_stride hv
  exact ⟨2^d,h.1,h.nonperiodic,h.windows⟩

end Port

end StopOctal.Marked
