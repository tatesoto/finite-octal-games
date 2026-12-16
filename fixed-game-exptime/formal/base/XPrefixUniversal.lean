import ShortDialSelect
import XAssemble
import XWord
import XAffine

namespace FixedOctal.Board
open Octal.Binary.Short.Board Octal.Binary.Short.Board.Literal
open Octal.Binary.Short.Board.Timing Numerical
open StopOctal Standard

/-- The very same prefix admits every linear-exponential-time language;
only the last nonzero digit's position varies. -/
theorem one_fixed_prefix :
    ∃ (Pfx : List Nat) (A K J Z : Nat),
      0<K ∧ K<A ∧ 0<J ∧
      ∀ f : Bits.Word→Bool, E f → ∀ lower,
        ∃ c,lower≤c ∧ 3≤c ∧ 65*J<Block.Q c ∧ Z<Block.Q c ∧
          ∃ e : Edits,
            e.terminal=A*(Block.threshold c-1)+K ∧
            game (parseWord (appendDigit Pfx e.terminal))=game (e.rules true true) ∧
            (∀ n,game (e.rules true true) n≤14) ∧
            ∃ O : Nat→Prop, Nonempty (Port e Z J O) ∧
              Port.Selects c O (fun x=>f x=true) := by
  obtain ⟨N,C,o,sel⟩ := Dial.all_E
  let w := Compile.widthOf N
  let D := Compile.designPins C o
  let r := (Compile.designClock N 32 (by decide)).target
  have rp : r≠.key .master := (Compile.designClock N 32 (by decide)).proper
  have rb := intercept_bounds rp
  change 0<intercept w r ∧ intercept w r < origin w*(layout w).C at rb
  have ap := (frame w).scale
  refine ⟨fixedPrefix D, (origin w*(layout w).C).toNat,(intercept w r).toNat,
    outputJ w,outputZ w,by omega,by omega,?_,?_⟩
  · exact (compiledPort C o 32 (by decide)).scale_pos
  · intro f hf lower
    obtain ⟨c,m,hc,h⟩ := sel f hf (lower+65*outputJ w+outputZ w)
    have q : 6*c<Block.Q c := Nat.lt_two_pow_self
    let clock := Compile.designClock N (Block.threshold c) (Block.threshold_ok hc)
    let e := D.edit clock
    refine ⟨c,by omega,hc,by omega,by omega,e,?_,literal_game D clock,?_,_,?_,h⟩
    · exact affine_terminal D clock
    · exact (compiled_maximum C o (Block.threshold c) (Block.threshold_ok hc)).1
    · exact ⟨compiledPort C o (Block.threshold c) (Block.threshold_ok hc)⟩

end FixedOctal.Board

