import XPacketWrapper
import XCompiledMass
import ShortLower

/-! The packet machine discharges the input-conversion premise of the
arithmetic-progression lower bound, with its actual linear startup cost. -/
set_option autoImplicit false
namespace FixedOctal.Mass
open StopOctal FixedOctal Bits Standard

theorem length_coded {ed : Edits} {c Z J : Nat} {S : Nat → Prop} {U : Simulator}
    (u : Coded U) (P : Port ed Z J S) (hc : 0<c)
    (hj : 65*J<Block.Q c) (hz : Z<Block.Q c)
    (b : Nat) (hb : 0<b) (hS : Port.Selects c S (Language U b)) :
    LengthBound (ed.rules true true) b c J :=
  length_target u P hc hj hz b hb hS (Packet.wrapper (Z:=Z) hc hj)

end FixedOctal.Mass

namespace FixedOctal.Universal
open StopOctal Steps Listed FixedOctal Bits Standard OneHead.Physical
open Octal.Binary.Short Octal.Binary.Short.Board Octal.Binary.Short.Board.Literal
open Octal.Binary.Short.Board.Timing Numerical

theorem compiled_time {N : Nat} (C : Circuit.Design N) (o : Fin N) (c : Nat) (hc : 3≤c)
    (hb : 65*Board.outputJ (Board.Compile.widthOf N)<Block.Q c)
    (hz : Board.outputZ (Board.Compile.widthOf N)<Block.Q c)
    (b : Nat) (hpos : 0<b) (h : Board.SelectsMachine C o c universal b) :
    Mass.LengthBound (Board.selectedGame C o c hc) b c (Board.outputJ (Board.Compile.widthOf N)) :=
  Mass.length_coded coded (Board.compiledPort C o (Block.threshold c) (Block.threshold_ok hc))
    (by omega) hb hz b hpos h

theorem compiled_full {N : Nat} (C : Circuit.Design N) (o : Fin N) (c : Nat) (hc : 3≤c)
    (hb : 65*Board.outputJ (Board.Compile.widthOf N)<Block.Q c)
    (hz : Board.outputZ (Board.Compile.widthOf N)<Block.Q c)
    (b : Nat) (hpos : 0<b) (h : Board.SelectsMachine C o c universal b) :
    Board.CompleteGame (Board.selectedGame C o c hc) ∧
    Mass.LengthBound (Board.selectedGame C o c hc) b c (Board.outputJ (Board.Compile.widthOf N)) :=
  ⟨compiled C o c hc hb hz b h,compiled_time C o c hc hb hz b hpos h⟩

end FixedOctal.Universal
