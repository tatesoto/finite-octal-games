import XMarkedWindow
import XPrelude
import XDouble
import ShortDirect
import ShortRun
import ShortMixed
import ShortDonors
import XSheet

namespace FixedOctal.Board
open Octal.Binary.Short Octal.Binary.Short.Board Octal.Binary.Short.Board.Literal
open Octal.Binary.Short.Board.Timing Numerical
open Moving.Bands StopOctal

/-- Remaining, purely local contact obligations on one column. -/
def Rows {w : Nat} (S : Signals w) :=
  ∀ a : Site w, legal a → col w (addr w a)≠crownCol w →
    Pattern (periodIndex w) (Active S a)
      (fun j => paired a.tag=true ∧ center (periodIndex w) j) (FireAt S a)

theorem all_windows {w : Nat} (W : Wires w) (S : Signals w) (rows : Rows S)
    (n : Nat) (h : 2*Wires.radius w<n) :
    Window (W.rules true) (lab S) (Wires.radius w) (Wires.long w) (Wires.splitAmount w true) n := by
  by_cases e : col w n=crownCol w
  · exact tower_window W S h e
  by_cases q : n≤Wires.long w
  · exact prelong_window W S true h q e
  by_cases u : Unmarked w n
  · exact regular_window W S h u
  · unfold Unmarked at u
    simp only [Classical.not_forall,Decidable.not_not] at u
    obtain ⟨a,ha,ca⟩ := u
    have f : (n:Int)=addr w a + (page (layout w).R n-page (layout w).R (addr w a))*(layout w).R := by
      have a₀ := rejoin (layout w).R n
      have b₀ := rejoin (layout w).R (addr w a)
      rw [Int.sub_mul,Int.mul_comm (page _ n),Int.mul_comm (page _ (addr w a))]
      exact by change column (layout w).R n=column (layout w).R (addr w a) at ca;omega
    exact marked_window W S ha f (by omega) e (rows a ha (fun z => e (ca.trans z)))

theorem physical_correct {w : Nat} (W : Wires w) (S : Signals w)
    (F : Flow W S) (r : Rows S) (top : ∃n,lab S n=14) :
    lab S=game (W.rules true) := by
  let P := paint S (low w) (low_lt w) (low_par w)
  have dp := (split_bounds w).1
  have hd : (Wires.splitAmount w true:Int)=removal w := by
    change (↑(removal w).toNat:Int)=removal w
    exact Int.toNat_of_nonneg (by have := (layout w).rpos;omega)
  have gd := (W.split_iff true (Wires.splitAmount w true)).mpr ⟨rfl,hd⟩
  have grid := W.grid true (lab S) (fun _ => P.parity) (by simpa using lab_phase S 1 (.inl rfl))
    (by simpa using lab_phase S 2 (.inr rfl))
  have ledger : FixedOctal.Board.Ledger (W.rules true) (lab S) (Wires.radius w)
      (Wires.long w) (Wires.splitAmount w true) := { 
    grid := grid
    start := lab_start W S true
    top := P.bounds
    arrives := top
    window := all_windows W S r
    witnesses := paint_witnesses S gd hd grid.step2 (F.xy_eight true P rfl)
    odd_wire := F.odd_wire true P rfl
    double := fun _ _ _ hn _ _ _ eq hx hy => paint_double S _ _ _ hd eq hn hx hy
    mixed := fun _ _ _ hn _ hy _ eq hx hl => paint_mixed S _ _ _ (low_stable w) hd eq hy hn hx hl
  }
  exact ledger.game

end FixedOctal.Board
