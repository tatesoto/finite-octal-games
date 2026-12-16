import ShortRun
import XRegular

namespace FixedOctal.Board
open Octal.Binary.Short Octal.Binary.Short.Board Octal.Binary.Short.Board.Literal
open Octal.Binary.Short.Board.Timing Numerical

theorem top_of_run {w : Nat} {S : Signals w} (run : Run S) : ∃ n,lab S n=14 := by
  obtain ⟨j,hj⟩ := run.seed
  have yes : isPrimary w (.key .master)=true := rfl
  have bit := (run.k (.key .master) j 0 yes).mpr ⟨0,0,rfl,run.master 0,hj⟩
  let a := sumSite w false (.key .master) j
  have ha := sum_legal w false (.key .master) j
  have htag : a.tag=.sum false (some false) := rfl
  have h0 : kIndex w 0=0 := by simp [kIndex]
  have occ : Occurs (layout w).R (layout w).C a.tag 0 := by
    rw [htag]
    exact ⟨0,by decide,by simp⟩
  have hm : paintValue S a 0=some 14 := by
    classical
    unfold paintValue
    rw [ite_eq_left occ,potential,htag]
    simp [h0]
    exact bit
  exact ⟨_,paint_high S (low w) (low_lt w) (low_par w) ha hm⟩

end FixedOctal.Board
