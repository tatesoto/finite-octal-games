import XDPUniversal
import XUniversalCorrect

/-! No assumptions on a universal simulator remain. The board-facing
selection law for the given circuit is the input to the last theorem. -/
set_option autoImplicit false
namespace FixedOctal.Universal
open StopOctal Steps Listed FixedOctal Bits Standard OneHead.Physical

theorem coded : Mass.Coded universal := universal_coded

theorem source_complete (b : Nat) : SharpComplete (Mass.Language universal b) :=
  Mass.mass_complete coded b (E_universal b)

theorem source_diagonal (b : Nat) (D : Decider)
    (m : Nat) (hm : (Mass.record (Binary.encode (accepting D))).length+2 ≤ m) :
    ∃ x : Word, x.length=m ∧ ¬Life D x (Mass.lang universal b x) (2^(b*m)) :=
  Mass.all_lengths coded b D m hm

open Octal.Binary.Short Octal.Binary.Short.Board Octal.Binary.Short.Board.Literal
open Octal.Binary.Short.Board.Timing Numerical

theorem compiled {N : Nat} (C : Circuit.Design N) (o : Fin N) (c : Nat) (hc : 3≤c)
    (hb : 65*Board.outputJ (Board.Compile.widthOf N)<Block.Q c)
    (hz : Board.outputZ (Board.Compile.widthOf N)<Block.Q c)
    (b : Nat) (h : Board.SelectsMachine C o c universal b) :
    Board.CompleteGame (Board.selectedGame C o c hc) :=
  Board.machine_full coded C o c hc hb hz b h

theorem compiled_exists {N : Nat} (h : ∀ m, ∃ c, m≤c ∧
    ∃ C : Circuit.Design N, ∃ o b, Board.SelectsMachine C o c universal b) :
    ∃ R : Rules, Board.CompleteGame R :=
  Board.from_machine coded h

end FixedOctal.Universal
