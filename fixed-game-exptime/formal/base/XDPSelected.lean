import XDPComplete
import XSelectedGame

/-! Interface for a finite circuit supplying the exact selection law.
The board, the two mex sheets, the reductions and the deciders are constructed;
the circuit itself is an explicit argument. -/
set_option autoImplicit false
namespace FixedOctal.Board
open Octal.Binary.Short Octal.Binary.Short.Board Octal.Binary.Short.Board.Literal
open Octal.Binary.Short.Board.Timing Numerical
open StopOctal Steps Listed OneHead.Physical Standard

def SourceSelection {N : Nat} (C : Circuit.Design N) (o : Fin N) (c b : Nat) : Prop :=
  Port.Selects c (fun t => Block.threshold c ≤ t ∧ Circuit.run C (Block.threshold c) t o)
    (fun w => Mass.lang strict b w=true)

theorem selected_complete {N : Nat} (C : Circuit.Design N)
    (o : Fin N) (c : Nat) (hc : 3≤c)
    (hb : 65*outputJ (Compile.widthOf N)<Block.Q c)
    (hz : outputZ (Compile.widthOf N)<Block.Q c)
    (b : Nat) (h : SourceSelection C o c b) :
    EXPComplete (Wins (selectedGame C o c hc)) ∧
    EXPComplete (Loses (selectedGame C o c hc)) :=
  complete_pair (compiledPort C o (Block.threshold c) (Block.threshold_ok hc))
    (by omega) hb hz b h

def CompleteGame (R : Rules) : Prop :=
  (∃ k, 0<k ∧ R.digit k=4 ∧ ∀ j, allow R 2 j ↔ j=k) ∧
  ((∀ n,game R n≤14) ∧ ∃ n,game R n=14) ∧
  SharpComplete (Wins R) ∧ SharpComplete (Loses R)

theorem selected_full {N : Nat} (C : Circuit.Design N)
    (o : Fin N) (c : Nat) (hc : 3≤c)
    (hb : 65*outputJ (Compile.widthOf N)<Block.Q c)
    (hz : outputZ (Compile.widthOf N)<Block.Q c)
    (b : Nat) (h : SourceSelection C o c b) :
    CompleteGame (selectedGame C o c hc) :=
  ⟨no_other_splits C o c hc,selected_maximum C o c hc,
    sharp_pair (compiledPort C o (Block.threshold c) (Block.threshold_ok hc))
      (by omega) hb hz b h⟩

/-- A fixed width and arbitrarily large available radices suffice.
The gates and the selected output may depend on the radix. -/
theorem from_unbounded {N : Nat}
    (h : ∀ m, ∃ c, m≤c ∧ ∃ C : Circuit.Design N, ∃ o b, SourceSelection C o c b) :
    ∃ R : Rules, CompleteGame R := by
  obtain ⟨c,k,C,o,b,h⟩ :=
    h (3 + 65*outputJ (Compile.widthOf N) + outputZ (Compile.widthOf N))
  have q : 6*c < Block.Q c := Nat.lt_two_pow_self
  exact ⟨_,selected_full C o c (by omega) (by omega) (by omega) b h⟩

end FixedOctal.Board
