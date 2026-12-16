import ShiftTheorem286
import PairConsequences

/-! First occurrences and a direct obstruction to eventual agreement after
    any fixed translation. Physical heap sizes are used throughout. -/
open StopOctal StopOctal.NormalPlay HeapDFA
set_option maxHeartbeats 4000000
set_option maxRecDepth 30000

namespace Shift286
open Small286 (U u V f B Bcongr)
variable {S T : Nat}

theorem occurrence (hr : S%40=0) {n j t : Nat} (ht : t∈V) (eq : n+124=C S j+t) :
    game (rules S) n=4*(j+2)+f t := by
  have := Cfacts hr j
  have p := exact_word hr (n+107) (by omega)
  have e := p.1 (j+2) (f t) (.inr ⟨j,t,rfl,ht,by omega,rfl⟩)
  simpa [G] using e

/-- No earlier heap can have entered the indicated block or any higher block. -/
theorem position_lower (hr : S%40=0) {j n : Nat} (hm : 4*(j+2)≤game (rules S) n) :
    C S j ≤ n+124 := by
  by_cases z : n=0
  · rw [z,game_zero] at hm;omega
  have p := exact_word hr (n+107) (by omega)
  have h : 4 ≤ G S (n+107) := by simp only [G,Nat.add_sub_cancel];omega
  obtain ⟨k,v,b,e⟩ := decomp p h
  have bnd := band_bd b
  simp only [G,Nat.add_sub_cancel] at e
  rcases b with (⟨_,_,_⟩|⟨i,t,_,_,_,_⟩)
  · omega
  by_cases eq : i=j
  · subst i;omega
  have := Cstep (S:=S) (show j<i by omega)
  omega

theorem center_spread (h : S<T) (j : Nat) : C S j+j<C T j := by
  induction j with
  | zero => rw [C0,C0];omega
  | succ j ih => rw [CS,CS];omega

theorem earlier_disagrees (hs : S%40=0) (ht : T%40=0) (h : S<T) (a b N : Nat) :
    ∃ n ≥ N, game (rules S) (n+a) ≠ game (rules T) (n+b) := by
  let j := N+a+b+124
  have hc := Cfacts hs j
  have hj : j=N+a+b+124 := rfl
  let n := C S j-124-a
  have he : n+a=C S j-124 := by unfold n;omega
  refine ⟨n,by unfold n;omega,?_⟩
  intro e
  rw [he,first hs] at e
  have := position_lower ht (Nat.le_of_eq e)
  have := center_spread h j
  omega

/-- Two nonnegative offsets cover any fixed signed translation. -/
theorem no_translation (hs : S%40=0) (ht : T%40=0) (h : S≠T) (a b N : Nat) :
    ∃ n ≥ N, game (rules S) (n+a) ≠ game (rules T) (n+b) := by
  rcases Nat.lt_or_gt_of_ne h with e|e
  · exact earlier_disagrees hs ht e a b N
  · obtain ⟨n,hn,ne⟩ := earlier_disagrees ht hs e b a N
    exact ⟨n,hn,Ne.symm ne⟩

theorem no_six (hr : S%40=0) (n : Nat) : game (rules S) n≠6 := by
  by_cases hz : n=0
  · rw [hz,game_zero]; decide
  have p := exact_word hr (n+107) (by omega)
  intro he
  have eq : G S (n+107)=6 := by simpa [G] using he
  obtain ⟨k,v,b,e⟩ := decomp p (by omega)
  rcases b with (⟨_,_,rfl⟩|⟨_,_,_,_,_,_⟩)
  · unfold u at e;split at e <;>omega
  · omega

theorem consequences (hr : S%40=0) : PairConsequences.Summary (rules S) :=
  PairConsequences.summary (unbounded hr) (no_six hr)

theorem shifted_split :
    796=155+316+325 ∧ allow (rules 40) 2 155 ∧ game (rules 40) 316=8 ∧
    game (rules 40) 325=8 ∧ game (rules 40) 796=12 := by
  have h : 40%40=0 := by decide
  have x := first h 0
  have y := occurrence h (n:=325) (j:=0) (t:=9) (by decide) (by rw [C0])
  have z := first h 1
  exact ⟨rfl,(bit2 _ _).mpr (by decide),x,y,z⟩

#print axioms shifted_split

#print axioms displacement
#print axioms no_translation
#print axioms consequences
end Shift286

