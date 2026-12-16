import ShiftPeaks
import ShiftPeaks466
import Literal466
import GoldenGap

/-! Direct statements using the paper's physical heap sizes and no
    reference to the auxiliary induction predicate. -/
open StopOctal
set_option maxHeartbeats 4000000
set_option maxRecDepth 30000

namespace Shift286
open Small286 (U u V f B B0 Bcongr initial low)
variable {S : Nat}

/-- The background on physical heap sizes. It is independent of S. -/
def base (n : Nat) : Nat :=
  let r := (n-1)%20+1
  let q := (n-1)/20
  (r%2 + (if r ∈ [10,16] then 2 else 0)) ^^^ (2*(q%2))

theorem base_eq {n : Nat} (hn : 0<n) : base n = B (n+107) := by
  unfold base B B0
  dsimp only
  rw [show (n+107+12)%40%20=(n-1)%20 by omega,
      show (n+107+12)%40/20=(n-1)/20%2 by omega]

/-- Every positive size. The paper's signed offset is t−17, k=j+2.
    Writing the group equation additively avoids all truncated subtraction. -/
theorem physical_formula (hr : S%40=0) (n : Nat) (hn : 0<n) :
    (n ∈ [8,12] → game (rules S) n = 2) ∧
    (n ∈ [28,32,42,68,72] → game (rules S) n = 4) ∧
    (n ∈ [128,132] → game (rules S) n = 5) ∧
    (∀ j t, t∈V → n+124+S=(400+2*S)*2^j+t → game (rules S) n = 4*(j+2)+f t) ∧
    (n ∉ [8,12,28,32,42,68,72,128,132] →
      (∀ j t, t∈V → n+124+S≠(400+2*S)*2^j+t) → game (rules S) n = base n) := by
  have w := exact_word hr (n+107) (by omega)
  have g : G S (n+107) = game (rules S) n := by simp [G]
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro h
    have tt : ∀ x ∈ [8,12], x≤132 ∧ initial x=2 := by decide +kernel
    exact (verified hr n (tt n h).1).trans (tt n h).2
  · intro h
    have tt : ∀ x ∈ [28,32,42,68,72], x≤132 ∧ initial x=4 := by decide +kernel
    exact (verified hr n (tt n h).1).trans (tt n h).2
  · intro h
    have tt : ∀ x ∈ [128,132], x≤132 ∧ initial x=5 := by decide +kernel
    exact (verified hr n (tt n h).1).trans (tt n h).2
  · intro j t ht he
    rw [←center] at he
    exact occurrence hr ht (by omega)
  · intro hs hd
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    have hh : ¬High S (n+107) := by
      rintro ⟨_,_,(⟨_,hu,_⟩|⟨j,t,_,ht,he,_⟩)⟩
      · simp only [U,List.mem_cons,List.not_mem_nil,or_false] at hu;omega
      · exact hd j t ht (by rw [←center];omega)
    rw [←g,w.2 hh,base_eq hn]
    unfold low
    split <;> omega

#print axioms physical_formula
/-- Sites where a loss of the periodic background has been turned into a win. -/
def defect (S n : Nat) : Prop :=
  n ∈ [8,12,42,128,132] ∨ ∃ j t, t ∈ [0,6,10] ∧ n+124+S=(400+2*S)*2^j+t

theorem defects (hr : S%40=0) (n : Nat) (hn : 0<n) :
    defect S n ↔ base n=0 ∧ game (rules S) n≠0 := by
  rw [base_eq hn]
  have fml := physical_formula hr n hn
  constructor
  · rintro (h|⟨j,t,ht,he⟩)
    · have small : ∀ x ∈ [8,12,42,128,132],
          x≤132 ∧ B (x+107)=0 ∧ initial x≠0 := by decide +kernel
      obtain ⟨hle,eb,ei⟩ := small n h
      rw [verified hr n hle]
      exact ⟨eb,ei⟩
    · have tab : ∀ i ∈ [0,6,10], i∈V ∧ B (23+i)=0 := by decide +kernel
      have hc := Cfacts hr j
      have ex : n+124=C S j+t := by rw [←center] at he;omega
      rw [fml.2.2.2.1 j t (tab t ht).1 he]
      exact ⟨(Bcongr (n:=n+107) (m:=23+t) (by omega)).trans (tab t ht).2,by omega⟩
  · rintro ⟨h0,hw⟩
    by_cases h : n ∈ [8,12,28,32,42,68,72,128,132]
    · have tab : ∀ i ∈ [8,12,28,32,42,68,72,128,132],
          B (i+107)=0 → i ∈ [8,12,42,128,132] := by decide +kernel
      exact .inl (tab n h h0)
    by_cases e : ∃ j t, t∈V ∧ n+124+S=(400+2*S)*2^j+t
    · obtain ⟨j,t,ht,he⟩ := e
      have tab : ∀ i ∈ V, B (23+i)=0 → i ∈ [0,6,10] := by decide +kernel
      have hc := Cfacts hr j
      have ex : n+124=C S j+t := by rw [←center] at he;omega
      rw [Bcongr (n:=n+107) (m:=23+t) (by omega)] at h0
      exact .inr ⟨j,t,tab t ht h0,he⟩
    exact False.elim (hw ((fml.2.2.2.2 h (fun j t ht he => e ⟨j,t,ht,he⟩)).trans
      ((base_eq hn).trans h0)))

theorem physical_losses (hr : S%40=0) (n : Nat) (hn : 0<n) :
    NormalPlay.losing (rules S) [n] ↔ base n=0 ∧ ¬defect S n := by
  rw [NormalPlay.single,defects hr n hn]
  constructor
  · intro hg
    have hnot : ¬High S (n+107) := by
      rintro ⟨k,v,h⟩
      have := band_bd h
      have hv := (exact_word hr (n+107) (by omega)).1 _ _ h
      simp only [G,Nat.add_sub_cancel,hg] at hv
      omega
    have h := (exact_word hr (n+107) (by omega)).2 hnot
    simp only [G,Nat.add_sub_cancel,hg,low] at h
    rw [base_eq hn]
    split at h <;> omega
  · rintro ⟨hb,hw⟩
    by_cases h : game (rules S) n=0
    · exact h
    · exact False.elim (hw ⟨hb,h⟩)

#print axioms physical_losses
end Shift286

namespace Shift466
open Small466 (U u V f B B0 Bcongr initial low)
variable {S : Nat}

/-- The background on physical heap sizes. It is independent of S. -/
def base (n : Nat) : Nat :=
  let r := (n-1)%32+1
  let q := (n-1)/32
  (r%2 + (if r ∈ [16,24,26] then 2 else 0)) ^^^ (2*(q%2))

theorem base_eq {n : Nat} (hn : 0<n) : base n = B (n+199) := by
  unfold base B B0
  dsimp only
  rw [show (n+199+56)%64%32=(n-1)%32 by omega,
      show (n+199+56)%64/32=(n-1)/32%2 by omega]

/-- Every positive size. The paper's signed offset is t−13, k=j+2.
    Writing the group equation additively avoids all truncated subtraction. -/
theorem physical_formula (hr : S%64=0) (n : Nat) (hn : 0<n) :
    (n ∈ [2,6,10] → game (rules S) n = 2) ∧
    (n ∈ [34,38,42,68,98,102,106] → game (rules S) n = 4) ∧
    (n ∈ [194,198,202] → game (rules S) n = 5) ∧
    (∀ j t, t∈V → n+212+S=(672+2*S)*2^j+t → game (rules S) n = 4*(j+2)+f t) ∧
    (n ∉ [2,6,10,34,38,42,68,98,102,106,194,198,202] →
      (∀ j t, t∈V → n+212+S≠(672+2*S)*2^j+t) → game (rules S) n = base n) := by
  have w := exact_word hr (n+199) (by omega)
  have g : G S (n+199) = game (rules S) n := by simp [G]
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro h
    have tt : ∀ x ∈ [2,6,10], x≤225 ∧ initial x=2 := by decide +kernel
    exact (verified hr n (tt n h).1).trans (tt n h).2
  · intro h
    have tt : ∀ x ∈ [34,38,42,68,98,102,106], x≤225 ∧ initial x=4 := by decide +kernel
    exact (verified hr n (tt n h).1).trans (tt n h).2
  · intro h
    have tt : ∀ x ∈ [194,198,202], x≤225 ∧ initial x=5 := by decide +kernel
    exact (verified hr n (tt n h).1).trans (tt n h).2
  · intro j t ht he
    rw [←center] at he
    exact occurrence hr ht (by omega)
  · intro hs hd
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    have hh : ¬High S (n+199) := by
      rintro ⟨_,_,(⟨_,hu,_⟩|⟨j,t,_,ht,he,_⟩)⟩
      · simp only [U,List.mem_cons,List.not_mem_nil,or_false] at hu;omega
      · exact hd j t ht (by rw [←center];omega)
    rw [←g,w.2 hh,base_eq hn]
    unfold low
    split <;> omega

#print axioms physical_formula

theorem physical_losses (hr : S%64=0) (n : Nat) (hn : 0<n) :
    NormalPlay.losing (rules S) [n] ↔ base n=0 ∧ n ∉ holes S := by
  rw [NormalPlay.single,losses hr hn,base_eq hn]

#print axioms physical_losses
end Shift466

#print axioms Small466.validDigits
#print axioms Small466.finite_initial
#print axioms Small466.bit0
#print axioms Small466.bit1
#print axioms Small466.bit2
