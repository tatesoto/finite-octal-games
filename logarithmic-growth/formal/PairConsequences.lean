import Consequences286
import HeapDFA

/-! Consequences for concrete codes; all heap sizes below are
    physical sizes rather than the coordinates used in the induction. -/
open StopOctal StopOctal.NormalPlay HeapDFA
set_option maxHeartbeats 4000000

namespace Small286
theorem no_six (n : Nat) : game rules n≠6 := by
  by_cases hz : n=0
  · rw [hz,game_zero]; decide
  have p := exact_word (n+107) (by omega)
  intro he
  have eq : G (n+107)=6 := by simpa [G] using he
  obtain ⟨k,v,b,e⟩ := decomp p (by omega)
  rcases b with (⟨_,_,rfl⟩|⟨_,_,_,_,_,_⟩)
  · unfold u at e;split at e <;>omega
  · omega
end Small286

namespace PairConsequences
def Summary (R : Rules) :=
  (∀ z, ∃ s, Positive s ∧ s.length≤2 ∧ value R s=z) ∧
  (∀ n, game R n≠6) ∧ ¬EP (game R) ∧ ¬∃ A, Decides A R

theorem summary {R : Rules} (hu : ∀ b, ∃ n, 0<n ∧ b<game R n)
    (h6 : ∀ n, game R n≠6) : Summary R :=
  ⟨every_two hu,h6,no_ep hu,fun h => no_ep hu ((equivalence R).mp h)⟩

theorem first_family : Summary Small286.rules := summary Small286.unbounded Small286.no_six

#print axioms first_family
end PairConsequences
