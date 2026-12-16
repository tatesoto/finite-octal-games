import Theorem286

/-! Check the printed code and unshifted formula, characterize all exceptional
    losses, and evaluate the exact running maximum in physical coordinates. -/
namespace Small286
open StopOctal
set_option maxHeartbeats 4000000
set_option maxRecDepth 30000

def code : String := "0.3000000111312001000220000001000100000000010000000000000000020000000000000000000000000000000000000000000000400000004000000000000100010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000010001"

theorem printed_code : rules.digit 0 = 0 ∧ code.toList = '0' :: '.' ::
    ((List.range rules.width).map (fun i => Char.ofNat (48 + rules.digit (i+1)))) := by
  decide +kernel

/-- The positive-heap background in physical coordinates. -/
def base (n : Nat) : Nat :=
  let r := (n-1)%20+1
  let q := (n-1)/20
  (r%2 + (if r ∈ [10,16] then 2 else 0)) ^^^ (2*(q%2))

theorem base_eq {n : Nat} (hn : 0<n) : base n = B (n+107) := by
  unfold base B B0
  dsimp only
  rw [show (n+107+12)%40%20=(n-1)%20 by omega,
      show (n+107+12)%40/20=(n-1)/20%2 by omega]

/-- All positive heaps, directly in the paper's unshifted sizes.
    Offsets 0,5,6,9,10,13 stand for -17,-12,-11,-8,-7,-4. -/
theorem physical_formula (n : Nat) (hn : 0<n) :
    (n ∈ [8,12] → game rules n = 2) ∧
    (n ∈ [28,32,42,68,72] → game rules n = 4) ∧
    (n ∈ [128,132] → game rules n = 5) ∧
    (∀ j t, t∈V → n+124 = 400*2^j+t → game rules n = 4*(j+2)+f t) ∧
    (n ∉ [8,12,28,32,42,68,72,128,132] →
      (∀ j t, t∈V → n+124 ≠ 400*2^j+t) → game rules n = base n) := by
  have w := exact_word (n+107) (by omega)
  have g : G (n+107) = game rules n := by simp [G]
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro h
    have tt : ∀ x ∈ [8,12], x≤132 ∧ initial x=2 := by decide +kernel
    exact (verified n (tt n h).1).trans (tt n h).2
  · intro h
    have tt : ∀ x ∈ [28,32,42,68,72], x≤132 ∧ initial x=4 := by decide +kernel
    exact (verified n (tt n h).1).trans (tt n h).2
  · intro h
    have tt : ∀ x ∈ [128,132], x≤132 ∧ initial x=5 := by decide +kernel
    exact (verified n (tt n h).1).trans (tt n h).2
  · intro j t ht he
    exact g.symm.trans (w.1 _ _ (.inr ⟨j,t,rfl,ht,he,rfl⟩))
  · intro hs hd
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    have hh : ¬High (n+107) := by
      rintro ⟨_,_,(⟨_,hu,_⟩|⟨j,t,_,ht,he,_⟩)⟩
      · simp only [U,List.mem_cons,List.not_mem_nil,or_false] at hu; omega
      · exact hd j t ht he
    rw [←g,w.2 hh,base_eq hn]
    unfold low
    split <;> omega

/-- Sites where a loss of the periodic background has been turned into a win. -/
def defect (n : Nat) : Prop :=
  n ∈ [8,12,42,128,132] ∨ ∃ j t, t ∈ [0,6,10] ∧ n+124 = 400*2^j+t

theorem defects (n : Nat) (hn : 0<n) :
    defect n ↔ base n=0 ∧ game rules n≠0 := by
  rw [base_eq hn]
  have fml := physical_formula n hn
  constructor
  · rintro (h|⟨j,t,ht,he⟩)
    · have small : ∀ x ∈ [8,12,42,128,132],
          x≤132 ∧ B (x+107)=0 ∧ initial x≠0 := by decide +kernel
      obtain ⟨hle,eb,ei⟩ := small n h
      rw [verified n hle]
      exact ⟨eb,ei⟩
    · have tab : ∀ i ∈ [0,6,10], i∈V ∧ B (23+i)=0 := by decide +kernel
      have hc := Cfacts j
      have ex : n+124=C j+t := he
      rw [fml.2.2.2.1 j t (tab t ht).1 he]
      exact ⟨(Bcongr (n:=n+107) (m:=23+t) (by omega)).trans (tab t ht).2,by omega⟩
  · rintro ⟨h0,hw⟩
    by_cases h : n ∈ [8,12,28,32,42,68,72,128,132]
    · have tab : ∀ i ∈ [8,12,28,32,42,68,72,128,132],
          B (i+107)=0 → i ∈ [8,12,42,128,132] := by decide +kernel
      exact .inl (tab n h h0)
    by_cases e : ∃ j t, t∈V ∧ n+124=400*2^j+t
    · obtain ⟨j,t,ht,he⟩ := e
      have tab : ∀ i ∈ V, B (23+i)=0 → i ∈ [0,6,10] := by decide +kernel
      have hc := Cfacts j
      have ex : n+124=C j+t := he
      rw [Bcongr (n:=n+107) (m:=23+t) (by omega)] at h0
      exact .inr ⟨j,t,tab t ht h0,he⟩
    exact False.elim (hw ((fml.2.2.2.2 h (fun j t ht he => e ⟨j,t,ht,he⟩)).trans
      ((base_eq hn).trans h0)))

theorem physical_losses (n : Nat) (hn : 0<n) :
    NormalPlay.losing rules [n] ↔ base n=0 ∧ ¬defect n := by
  rw [NormalPlay.single,defects n hn]
  constructor
  · intro hg
    have hnot : ¬High (n+107) := by
      rintro ⟨k,v,h⟩
      have := band_bd h
      have hv := (exact_word (n+107) (by omega)).1 _ _ h
      simp only [G,Nat.add_sub_cancel,hg] at hv
      omega
    have h := (exact_word (n+107) (by omega)).2 hnot
    simp only [G,Nat.add_sub_cancel,hg,low] at h
    rw [base_eq hn]
    split at h <;> omega
  · rintro ⟨hb,hw⟩
    by_cases h : game rules n=0
    · exact h
    · exact False.elim (hw ⟨hb,h⟩)

/-- The running maximum jumps first to 4(j+2) and, six heap sizes later,
    to 4(j+2)+1.  The maximum is witnessed by a particular physical heap. -/
def peak (N : Nat) : Nat :=
  let j := ((N+124)/400).log2
  4*(j+2) + (if C j+6 ≤ N+124 then 1 else 0)

theorem running_max (N : Nat) (hN : 276 ≤ N) :
    (∀ n ≤ N, game rules n ≤ peak N) ∧ (∃ n ≤ N, game rules n = peak N) := by
  let j := ((N+124)/400).log2
  have le : C j ≤ N+124 := by
    have h := Nat.log2_self_le (show (N+124)/400 ≠ 0 by omega)
    unfold C j; omega
  have lt : N+124 < C (j+1) := by
    have h := Nat.lt_log2_self (n:=(N+124)/400)
    unfold C j; omega
  have pc : peak N = 4*(j+2)+(if C j+6 ≤ N+124 then 1 else 0) := rfl
  rw [pc]
  constructor
  · intro n hn
    by_cases z : n=0
    · rw [z,game_zero]; omega
    by_cases sm : game rules n < 4
    · omega
    have w := exact_word (n+107) (by omega)
    obtain ⟨r,v,hb,he⟩ := decomp w (by simpa [G] using Nat.le_of_not_gt sm)
    simp only [G,Nat.add_sub_cancel] at he
    have := band_bd hb
    rcases hb with (⟨_,_,_⟩|⟨i,t,_,ht,et,rfl⟩)
    · omega
    have tab : ∀ t∈V, f t ≤ 1 ∧ (t<6 → f t=0) := by decide +kernel
    have := tab _ ht
    rcases Nat.lt_trichotomy i j with hij|hij|hij
    · omega
    · subst i; split <;> omega
    · have := Cstep hij
      rw [CS] at lt
      omega
  · have hc := Cfacts j
    split
    · refine ⟨C j-118,by omega,?_⟩
      exact (physical_formula (C j-118) (by omega)).2.2.2.1 j 6 (by decide)
        (by change _ = C j + 6; omega)
    · exact ⟨C j-124,by omega,first j⟩

theorem nonperiodic_grundy : ¬∃ N p : Nat, p>0 ∧ ∀ n ≥ N,
    game rules (n+p)=game rules n := by
  rintro ⟨N,p,hp,h⟩
  exact not_periodic ⟨N,p,hp,fun n hn => by rw [h n hn]⟩

#print axioms StopOctal.NormalPlay.position_mex
#print axioms StopOctal.NormalPlay.single
#print axioms bit0
#print axioms bit1
#print axioms bit2
#print axioms printed_code
#print axioms physical_formula
#print axioms defects
#print axioms physical_losses
#print axioms running_max
#print axioms nonperiodic_grundy

end Small286
