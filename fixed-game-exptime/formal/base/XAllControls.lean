import XAssemble
import XWord
import XAffine
import ShortLeast

namespace FixedOctal.Board
open Octal.Binary.Short.Board Octal.Binary.Short.Board.Literal
open Octal.Binary.Short.Board.Timing Numerical
open StopOctal

theorem three_controls {N : Nat} (C : Circuit.Design N) (o : Fin N)
    (t : Nat) (ht : 32≤t) (n : Nat) :
    let w := Compile.widthOf N
    let D := Compile.designPins C o
    let clock := Compile.designClock N t ht
    let e := D.edit clock
    game (e.rules true false) n=raw w n ∧
    game (e.rules false false) n=raw w n ∧
    (game (e.rules false true) n=0 ↔ raw w n=0) := by
  dsimp only
  let D := Compile.designPins C o
  let clock := Compile.designClock N t ht
  let S := Compile.signal C o t false
  have exact := exact_of_run _ S (Compile.run C o t false) (Compile.flow C o t false ht)
  have off (k : Nat) : S.on (outputSite (Compile.widthOf N)) k=false :=
    Compile.separated C o t k
  exact ⟨congrFun (split_deleted D clock true) n,congrFun (split_deleted D clock false) n,
    no_output (D.board clock false) exact off n⟩

theorem entire_affine_family {N : Nat} (C : Circuit.Design N) (o : Fin N) :
    ∃ (Pfx : List Nat) (A K : Nat), 0<K ∧ K<A ∧
      ∀ t, 32≤t → ∃ e : Edits, e.terminal=A*(t-1)+K ∧
        game (parseWord (appendDigit Pfx e.terminal))=game (e.rules true true) ∧
        (∀ n,game (e.rules true true) n≤14) ∧
        (∃ n,game (e.rules true true) n=14) ∧
        (e.rules true true).digit e.split=4 ∧
        ∀ d, allow (e.rules true true) 2 d ↔ d=e.split := by
  let w := Compile.widthOf N
  let D := Compile.designPins C o
  let T := (Compile.designClock N 32 (by decide)).target
  have p := intercept_bounds (Compile.designClock N 32 (by decide)).proper
  change 0<intercept w T ∧ intercept w T<origin w*(layout w).C at p
  refine ⟨fixedPrefix D,(origin w*(layout w).C).toNat,(intercept w T).toNat,by omega,by omega,?_⟩
  intro t ht
  let c := Compile.designClock N t ht
  let e := D.edit c
  have h := compiled_maximum C o t ht
  exact ⟨e,affine_terminal D c,literal_game D c,h.1,h.2,
    e.split_digit true,fun d => by rw [e.split_iff];simp⟩

end FixedOctal.Board

