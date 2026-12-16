import ShiftLoss466
import PairConsequences
open StopOctal StopOctal.NormalPlay HeapDFA
set_option maxHeartbeats 4000000

namespace Shift466
open Small466 (U u V f B Bcongr)
variable {S T : Nat}

theorem occurrence (hr : S%64=0) {n j t : Nat} (ht : t∈V) (eq : n+212=C S j+t) :
    game (rules S) n=4*(j+2)+f t := by
  have := Cfacts hr j
  have p := exact_word hr (n+199) (by omega)
  have e := p.1 (j+2) (f t) (.inr ⟨j,t,rfl,ht,by omega,rfl⟩)
  simpa [G] using e

/-- No earlier heap can have entered the indicated block or any higher block. -/
theorem position_lower (hr : S%64=0) {j n : Nat} (hm : 4*(j+2)≤game (rules S) n) :
    C S j ≤ n+212 := by
  by_cases z : n=0
  · rw [z,game_zero] at hm;omega
  have p := exact_word hr (n+199) (by omega)
  have h : 4 ≤ G S (n+199) := by simp only [G,Nat.add_sub_cancel];omega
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

theorem earlier_disagrees (hs : S%64=0) (ht : T%64=0) (h : S<T) (a b N : Nat) :
    ∃ n ≥ N, game (rules S) (n+a) ≠ game (rules T) (n+b) := by
  let j := N+a+b+212
  have hc := Cfacts hs j
  have hj : j=N+a+b+212 := rfl
  let n := C S j-212-a
  have he : n+a=C S j-212 := by unfold n;omega
  refine ⟨n,by unfold n;omega,?_⟩
  intro e
  rw [he,first hs] at e
  have := position_lower ht (Nat.le_of_eq e)
  have := center_spread h j
  omega

/-- Two nonnegative offsets cover any fixed signed translation. -/
theorem no_translation (hs : S%64=0) (ht : T%64=0) (h : S≠T) (a b N : Nat) :
    ∃ n ≥ N, game (rules S) (n+a) ≠ game (rules T) (n+b) := by
  rcases Nat.lt_or_gt_of_ne h with e|e
  · exact earlier_disagrees hs ht e a b N
  · obtain ⟨n,hn,ne⟩ := earlier_disagrees ht hs e b a N
    exact ⟨n,hn,Ne.symm ne⟩

theorem no_six (hr : S%64=0) (n : Nat) : game (rules S) n≠6 := by
  by_cases hz : n=0
  · rw [hz,game_zero]; decide
  have p := exact_word hr (n+199) (by omega)
  intro he
  have eq : G S (n+199)=6 := by simpa [G] using he
  obtain ⟨k,v,b,e⟩ := decomp p (by omega)
  rcases b with (⟨_,_,rfl⟩|⟨_,_,_,_,_,_⟩)
  · unfold u at e;split at e <;>omega
  · omega


theorem consequences (hr : S%64=0) : PairConsequences.Summary (rules S) :=
  PairConsequences.summary (unbounded hr) (no_six hr)

theorem with_six (hr : S%64=0) (j : Nat) (hj : 0<j) :
    let n := C S j-212
    game (variant S []) n=2 ∧ game (variant S []) 6=2 ∧
    game (rules S) n=4*(j+2) ∧ game (rules S) 6=2 ∧
    losing (variant S []) [n,6] ∧ ¬losing (rules S) [n,6] := by
  dsimp only
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j≠0)
  have c := Cfacts hr i
  have step := CS (S:=S) i
  have small : game (variant S []) 6=2 := by
    rw [Controls.shadow hr _,Controls.shadowWord,ite_eq_right (by omega)]
    decide +kernel
  have other : game (rules S) 6=2 := (verified hr _ (by decide)).trans (by decide +kernel)
  have big : game (variant S []) (C S (i+1)-212)=2 := by
    rw [Controls.shadow hr _,Controls.shadowWord,ite_eq_right (by omega :
        ¬(C S (i+1)-212=460+S ∨ C S (i+1)-212=462+S ∨ C S (i+1)-212=466+S)),
        Controls.background (by omega),Bcongr (m:=51) (by omega)]
    decide +kernel
  rw [pair_loss,pair_loss,big,small,other,first hr]
  omega

theorem singles_automaton (hr : S%64=0) :
    ∃ A : DFA, ∀ n, A.reads [n] ↔ losing (rules S) [n] := by
  apply singles
  refine ⟨467+S,64,by omega,?_⟩
  intro n h
  simp only [period64 hr n h]

#print axioms with_six
#print axioms singles_automaton

#print axioms displacement
#print axioms no_translation
#print axioms consequences
end Shift466
