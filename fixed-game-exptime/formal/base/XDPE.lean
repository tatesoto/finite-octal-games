import XDPTable
import XPolyOps
import XReadout

/-! Unconditional time upper bound for every fixed octal rule.
Both machines reject malformed binary words; in particular their languages
are not complements on the entire word domain. -/
set_option autoImplicit false
namespace FixedOctal.DP
open StopOctal Effective Assembler Listed FixedOctal Bits Cost

def validBit : Word → Bool
  | [] => false
  | [false] => true
  | true::_ => true
  | false::_::_ => false

theorem validBit_iff (w : Word) : validBit w = true ↔ Valid w := by
  cases w with
  | nil => unfold Valid; decide
  | cons b t =>
    cases b with
    | true => exact iff_of_true rfl (valid_cons t)
    | false =>
      cases t with
      | nil => unfold Valid; decide
      | cons b s =>
        change false = true ↔ false::b::s = canonical (value (false::b::s))
        rw [canonical]
        split <;> simp

def scale (w : Word) : Nat := 2^(w.length+1)

theorem raw : Poly (inputCtx (id : Word → Word)) scale id := by
  apply Poly.rawInput.scale
  intro w
  exact Nat.le_trans (Nat.le_succ _) (Nat.le_of_lt Nat.lt_two_pow_self)

theorem poly_valid : PolyB (inputCtx (id : Word → Word)) scale validBit := by
  have y := Poly.flag (inputCtx (id : Word → Word)) scale true
  have n := Poly.flag (inputCtx (id : Word → Word)) scale false
  apply (raw.choose n (raw.tail.choose y n n) y).eq
  intro w
  cases w with
  | nil => rfl
  | cons b t =>
    cases t with
    | nil => cases b <;> rfl
    | cons c u => cases b <;> cases c <;> rfl

theorem binary_heap : PolyN (inputCtx (id : Word → Word)) scale value := by
  apply Poly.decodeNat (input_local id) raw
  refine (Growth.base scale).bound ?_
  intro w
  exact Nat.le_trans (Nat.le_of_lt (value_lt _))
    (Nat.pow_le_pow_right (by decide) (Nat.le_succ _))

theorem binary_game (R : Rules) :
    PolyN (inputCtx (id : Word → Word)) scale (fun w => game R (value w)) :=
  poly_game R (input_local id) binary_heap

def win (R : Rules) (w : Word) : Bool := validBit w && decide (0 < game R (value w))
def lose (R : Rules) (w : Word) : Bool := validBit w && decide (game R (value w) = 0)

theorem win_spec (R : Rules) (w : Word) : win R w=true ↔ Wins R w := by
  rw [win,Wins,NormalPlay.single,Bool.and_eq_true,validBit_iff,decide_eq_true_eq,Nat.pos_iff_ne_zero]

theorem lose_spec (R : Rules) (w : Word) : lose R w=true ↔ Loses R w := by
  rw [lose,Loses,NormalPlay.single,Bool.and_eq_true,validBit_iff,decide_eq_true_eq]

theorem win_machine (R : Rules) : Standard.E (win R) :=
  Poly.closedE (poly_valid.and (binary_game R).pos)

theorem lose_machine (R : Rules) : Standard.E (lose R) :=
  Poly.closedE (poly_valid.and ((binary_game R).equals (Poly.numeral _ _ 0)))

theorem wins_E (R : Rules) : ∃ f, Standard.E f ∧ ∀ w, f w=true ↔ Wins R w :=
  ⟨win R,win_machine R,win_spec R⟩

theorem loses_E (R : Rules) : ∃ f, Standard.E f ∧ ∀ w, f w=true ↔ Loses R w :=
  ⟨lose R,lose_machine R,lose_spec R⟩

end FixedOctal.DP
