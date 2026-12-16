import ShortSumRows
import XGlue
import XFixed
import XSilent
import XYRow
import XTRow
import XURow
import XTop
import ShortCompile
import ShortZ
import ShortPort

namespace FixedOctal.Board
open Octal.Binary.Short Octal.Binary.Short.Board Octal.Binary.Short.Board.Literal
open Octal.Binary.Short.Board.Timing Numerical
open Moving.Bands StopOctal

def SumRows {w : Nat} (S : Signals w) :=
  ∀ a : Site w, legal a → (∃ b s,a.tag=.sum b s) →
    Pattern (periodIndex w) (Active S a)
      (fun j => paired a.tag=true ∧ center (periodIndex w) j) (FireAt S a)

theorem rows_of_run {w : Nat} {S : Signals w} (run : Run S) : Rows S := by
  intro a ha crown
  cases h : a.tag with
  | Q | N =>
    have p := legal_slots_empty ha (by rw [h];rfl) (by rw [h];rfl)
    have e : addr w a=Numerical.crown w := by
      rcases a with ⟨t,p',a'⟩
      obtain ⟨pp,qq⟩ := p
      change p'=none at pp
      change a'=none at qq
      change t=_ at h
      subst t;subst p';subst a';rfl
    exact False.elim (crown (congrArg (col w) e))
  | Z => simpa only [h] using row_Z run ha h
  | E j => simpa only [h] using (row_dormant run (.inl h))
  | O j => simpa only [h] using (row_dormant run (.inr h))
  | lane k r =>
    cases k with
    | X => simpa only [h] using row_X S h
    | Y => simpa only [h] using row_Y S ha h
    | U => simpa only [h] using row_U run ha h
    | T => simpa only [h] using row_T run ha h
    | padY => simpa only [h] using row_pad S h
  | sum b u => simpa only [h] using row_sum run ha h
  | _ => simpa only [h] using fixed_row S ha (by rw [h]; rfl)

theorem exact_of_run {w : Nat} (W : Wires w) (S : Signals w) (run : Run S)
    (flow : Flow W S) :
    lab S=game (W.rules true) :=
  physical_correct W S flow (rows_of_run run) (top_of_run run)


noncomputable def compiledPort {N : Nat} (C : FixedOctal.Circuit.Design N)
    (o : Fin N) (τ : Nat) (hτ : 32≤τ) :
    FixedOctal.Port ((Compile.designPins C o).edit (Compile.designClock N τ hτ))
      (outputZ (Compile.widthOf N)) (outputJ (Compile.widthOf N))
      (fun t => τ≤t ∧ FixedOctal.Circuit.run C τ t o) :=
  physicalPort (Compile.designPins C o) (Compile.designClock N τ hτ)
    (Compile.signal C o τ true) _
    (exact_of_run _ _ (Compile.run C o τ true) (Compile.flow C o τ true hτ))
    (Compile.aligned C o τ (by omega))


theorem compiled_maximum {N : Nat} (C : FixedOctal.Circuit.Design N)
    (o : Fin N) (τ : Nat) (hτ : 32≤τ) :
    let R := ((Compile.designPins C o).edit (Compile.designClock N τ hτ)).rules true true
    (∀ n, game R n≤14) ∧ ∃ n, game R n=14 := by
  let S := Compile.signal C o τ true
  have h := exact_of_run _ _ (Compile.run C o τ true) (Compile.flow C o τ true hτ)
  change (∀ n, game (((Compile.designPins C o).board (Compile.designClock N τ hτ) true).rules true) n≤14) ∧
    ∃ n, game (((Compile.designPins C o).board (Compile.designClock N τ hτ) true).rules true) n=14
  rw [←h]
  change (∀ n,lab S n≤14) ∧ ∃ n,lab S n=14
  exact ⟨(paint S (low _) (low_lt _) (low_par _)).bounds,top_of_run (Compile.run C o τ true)⟩

end FixedOctal.Board
