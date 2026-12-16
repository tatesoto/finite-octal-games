import XAssemble
import ShortLeast
import XThreshold

namespace FixedOctal.Board
open Octal.Binary.Short Octal.Binary.Short.Board Octal.Binary.Short.Board.Literal
open Octal.Binary.Short.Board.Timing Numerical
open StopOctal

noncomputable def selectedEdits {N : Nat} (C : FixedOctal.Circuit.Design N)
    (o : Fin N) (c : Nat) (hc : 3≤c) : Edits :=
  (Compile.designPins C o).edit (Compile.designClock N (Block.threshold c) (Block.threshold_ok hc))

noncomputable def selectedGame {N : Nat} (C : FixedOctal.Circuit.Design N)
    (o : Fin N) (c : Nat) (hc : 3≤c) : Rules :=
  (selectedEdits C o c hc).rules true true

theorem no_other_splits {N : Nat} (C : FixedOctal.Circuit.Design N)
    (o : Fin N) (c : Nat) (hc : 3≤c) :
    ∃ k,0<k ∧ (selectedGame C o c hc).digit k=4 ∧
      ∀ j,allow (selectedGame C o c hc) 2 j ↔ j=k := by
  let e := selectedEdits C o c hc
  exact ⟨e.split,e.split_pos,e.split_digit true,fun j => by
    change allow (e.rules true true) 2 j ↔ j=e.split
    rw [e.split_iff];simp⟩

theorem selected_maximum {N : Nat} (C : FixedOctal.Circuit.Design N)
    (o : Fin N) (c : Nat) (hc : 3≤c) :
    (∀ n,game (selectedGame C o c hc) n≤14) ∧
      ∃ n,game (selectedGame C o c hc) n=14 :=
  compiled_maximum C o (Block.threshold c) (Block.threshold_ok hc)

theorem selected_exact {N : Nat} (C : FixedOctal.Circuit.Design N)
    (o : Fin N) (c : Nat) (hc : 3≤c) (L : Bits.Word → Prop)
    (hb : 65*outputJ (Compile.widthOf N)<Block.Q c)
    (hz : outputZ (Compile.widthOf N)<Block.Q c)
    (h : Port.Selects c (fun t => Block.threshold c≤t ∧ FixedOctal.Circuit.run C (Block.threshold c) t o) L)
    (n : Nat) :
    NormalPlay.losing (selectedGame C o c hc) [n] ↔
      NormalPlay.losing ((selectedEdits C o c hc).rules false false) [n] ∧
      ¬∃ x,L x ∧ Bits.canonical n=
        Block.encode c (outputZ (Compile.widthOf N)) (outputJ (Compile.widthOf N)) x :=
  (compiledPort C o (Block.threshold c) (Block.threshold_ok hc)).exact_words (by omega) hb hz h n

end FixedOctal.Board
