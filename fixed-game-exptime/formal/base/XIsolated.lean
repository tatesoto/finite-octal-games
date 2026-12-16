import XRoute
import ShortKeep

namespace FixedOctal.Board
open Octal.Binary.Short Octal.Binary.Short.Board Octal.Binary.Short.Board.Literal
open Octal.Binary.Short.Board.Timing Numerical
open Moving.Bands

theorem isolated_row_of {w : Nat} {S : Signals w} {a : Site w}
    (p : paired a.tag=false)
    (q : ∀ i,Active S a i → Main (layout w).C (i*(layout w).R))
    (h : ∀ i,FireAt S a i ↔ Active S a i) :
    Pattern (periodIndex w) (Active S a)
      (fun j => paired a.tag=true ∧ center (periodIndex w) j) (FireAt S a) := by
  have d : (fun j => paired a.tag=true ∧ center (periodIndex w) j)=NoneAt := by
    funext j
    simp [p,NoneAt]
  have fn : FireAt S a=Active S a := funext fun i => propext (h i)
  rw [d,fn]
  exact isolated (period_size w).1 (period_size w).2
    (fun i hi => ((main_page w i).mp (q i hi)).2)

theorem active_main_only {w : Nat} {S : Signals w} {a : Site w} {i : Int}
    (q : ∀ k, Occurs (layout w).R (layout w).C a.tag k → Main (layout w).C k)
    (h : Active S a i) : Main (layout w).C (i*(layout w).R) := by
  obtain ⟨z,hz⟩ := h
  exact q _ (paintValue_occ S hz)

end FixedOctal.Board
