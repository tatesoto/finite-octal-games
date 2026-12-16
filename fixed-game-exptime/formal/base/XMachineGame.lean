import XInterval
import XWord
import XAffine
import ShortUniform
import ShortLeast

namespace FixedOctal.Board
open Octal.Binary.Short Octal.Binary.Short.Board Octal.Binary.Short.Board.Literal
open Octal.Binary.Short.Board.Timing Numerical
open StopOctal StopOctal.Tape
open FixedOctal.Synthesis.Observation

structure Simulation {q a : Nat} (M : Machine q a) (low high neg : Fin a) where
  N : Nat
  C : Circuit.Design N
  port : Fin N
  resolved : ∀ c, 3≤c →
    Port.Selects c (fun t => Block.threshold c≤t ∧ Circuit.run C (Block.threshold c) t port)
      (seen M low high neg c)

theorem simulation {q a : Nat} (M : Machine q a) (low high neg : Fin a) :
    Nonempty (Simulation M low high neg) := by
  obtain ⟨N,C,i,h⟩ := uniform M low high neg
  exact ⟨⟨N,C,i,h⟩⟩

namespace Simulation
variable {q a : Nat} {M : Machine q a} {low high neg : Fin a} (S : Simulation M low high neg)

noncomputable def rules (c : Nat) (hc : 3≤c) := selectedGame S.C S.port c hc
def Z := outputZ (Compile.widthOf S.N)
def J := outputJ (Compile.widthOf S.N)

noncomputable def verify (c : Nat) (hc : 3≤c) :
    Port (selectedEdits S.C S.port c hc) S.Z S.J
      (fun t => Block.threshold c≤t ∧ Circuit.run S.C (Block.threshold c) t S.port) :=
  compiledPort S.C S.port (Block.threshold c) (Block.threshold_ok hc)

theorem maximum (c : Nat) (hc : 3≤c) :
    (∀ n,game (S.rules c hc) n≤14) ∧ ∃ n,game (S.rules c hc) n=14 :=
  selected_maximum S.C S.port c hc

theorem pure_split (c : Nat) (hc : 3≤c) :
    ∃ k,0<k ∧ (S.rules c hc).digit k=4 ∧ ∀ j,allow (S.rules c hc) 2 j ↔ j=k :=
  no_other_splits S.C S.port c hc

theorem answer (c : Nat) (hc : 3≤c) (hb : 65*S.J<Block.Q c) (hz : S.Z<Block.Q c)
    (x : Bits.Word) :
    (Wins (S.rules c hc) (Block.encode c S.Z S.J x) ↔ seen M low high neg c x) ∧
    (Loses (S.rules c hc) (Block.encode c S.Z S.J x) ↔ ¬seen M low high neg c x) :=
  (S.verify c hc).reduction (by omega) hb hz (S.resolved c hc) x

theorem exact_disagreement (c : Nat) (hc : 3≤c) (hb : 65*S.J<Block.Q c) (hz : S.Z<Block.Q c)
    (n : Nat) :
    NormalPlay.losing (S.rules c hc) [n] ↔
      NormalPlay.losing ((selectedEdits S.C S.port c hc).rules false false) [n] ∧
      ¬∃ x,seen M low high neg c x ∧ Bits.canonical n=Block.encode c S.Z S.J x :=
  selected_exact S.C S.port c hc _ hb hz (S.resolved c hc) n

end Simulation
end FixedOctal.Board
