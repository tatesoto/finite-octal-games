import MovingWireBoard
import MovingCatalogue

namespace Moving.Catalogue
open Moving.Uniform
variable {α : Type}
theorem catalogue {J : Design α} (K : Fabric J) :
    Nonempty (Index K.erase (K.raise false) (K.raise true)) := by
  obtain ⟨A⟩ := rank (K.eraseCoincidence false) (K.eraseCoincidence true)
    K.distinct K.keys K.covers K.spare
  exact ⟨A.indices⟩

end Moving.Catalogue
