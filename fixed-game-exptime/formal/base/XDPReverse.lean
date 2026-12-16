import XReverse
import XDFASelected
import XSelectedGame
import XMassGuarded

/-! Forward and reverse finite-control reductions for the actual selected
board. The inverse agrees with literal decoding on the whole image; its
off-image branch makes the reduction total, including on noncanonical words.
The control period here comes from the assembled split-free board. -/
set_option autoImplicit false
namespace FixedOctal.OneHead.Physical
open StopOctal FixedOctal Bits

theorem reversible {ed : Edits} {c Z J : Nat} {S : Nat → Prop} {L : Word → Prop}
    (P : Port ed Z J S) (hc : 0<c)
    (hj : 65*J<Block.Q c) (hz : Z<Block.Q c) (hS : Port.Selects c S L)
    (non : Nontrivial L) (ctl : TailPeriod (fun n => NormalPlay.losing (ed.rules false false) [n])) :
    Reduces L (Wins (ed.rules true true)) ∧ Reduces (Wins (ed.rules true true)) L :=
  mutual_game P hc hj hz hS non (FiniteRead.encoding_regular hc P.scale_pos hj Z)
    (FiniteRead.control_regular ctl)

end FixedOctal.OneHead.Physical

namespace FixedOctal.Board
open Octal.Binary.Short Octal.Binary.Short.Board Octal.Binary.Short.Board.Literal
open Octal.Binary.Short.Board.Timing Numerical
open StopOctal Bits OneHead.Physical

variable {N : Nat} (C : Circuit.Design N) (o : Fin N) (c : Nat) (hc : 3≤c)
  (hb : 65*outputJ (Compile.widthOf N)<Block.Q c)
  (hz : outputZ (Compile.widthOf N)<Block.Q c)
  {L : Word → Prop}
  (sel : Port.Selects c (fun t => Block.threshold c≤t ∧ Circuit.run C (Block.threshold c) t o) L)

theorem selected_control_period :
    TailPeriod (fun n => NormalPlay.losing ((selectedEdits C o c hc).rules false false) [n]) := by
  let D := Compile.designPins C o
  let clock := Compile.designClock N (Block.threshold c) (Block.threshold_ok hc)
  have pr := control_least (D.board clock false)
  obtain ⟨n,h⟩ := pr.2.1
  refine ⟨n,_,pr.1,?_⟩
  intro t p
  dsimp only
  rw [NormalPlay.single,NormalPlay.single]
  change game ((D.board clock false).rules false) _=0 ↔
    game ((D.board clock false).rules false) _=0
  rw [←h t p]

include hb hz sel

theorem selected_regular :
    FiniteRead.Regular (Wins (selectedGame C o c hc)) ↔ FiniteRead.Regular L :=
  FiniteRead.regular_iff (compiledPort C o (Block.threshold c) (Block.threshold_ok hc))
    (by omega) hb hz sel (selected_control_period C o c hc)

theorem selected_mutual (non : Nontrivial L) :
    Reduces L (Wins (selectedGame C o c hc)) ∧ Reduces (Wins (selectedGame C o c hc)) L :=
  reversible (compiledPort C o (Block.threshold c) (Block.threshold_ok hc))
    (by omega) hb hz sel non (selected_control_period C o c hc)

theorem selected_decoder (non : Nontrivial L) :
    ∃ (T : Stream.Block 1) (F : Word → Word), Stream.Prints 0 T F ∧ LogReduction F ∧
      (∀ x,F (Block.encode c (outputZ (Compile.widthOf N)) (outputJ (Compile.widthOf N)) x)=x) ∧
      ∀ w,L (F w) ↔ Wins (selectedGame C o c hc) w := by
  have P := compiledPort C o (Block.threshold c) (Block.threshold_ok hc)
  obtain ⟨T,F,p,d,r⟩ := reverse_stream P (by omega) hb hz sel non
    (FiniteRead.encoding_regular (by omega) P.scale_pos hb _)
    (FiniteRead.control_regular (selected_control_period C o c hc))
  exact ⟨T,F,p,of_prints p,d,r⟩

end FixedOctal.Board

namespace FixedOctal.Universal
open OneHead.Physical

theorem checked_nontrivial (b : Nat) : Nontrivial (fun w => checkedMass b w=true) :=
  ⟨⟨[false,false],rfl⟩,[false,true],by intro h; cases h⟩

end FixedOctal.Universal
