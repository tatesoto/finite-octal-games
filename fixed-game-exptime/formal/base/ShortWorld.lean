import ShortGrid
import ShortStencil

namespace FixedOctal.Synthesis
open Pack

theorem world {P : Type} (τ : P → Nat) : World τ := by
  refine ⟨floorGrid_built τ,fun a => deltas_built τ a.wei ?_⟩
  cases a <;> decide

end FixedOctal.Synthesis

