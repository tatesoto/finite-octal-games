import Consequences286

/-! The parameter s in each namespace is the physical shift, not its
    quotient by the background period. Only the indicated permissions move. -/
open StopOctal
namespace Shift286
def allOut (s : Nat) : List Nat :=
  [1,8,9,10,11,12,16,28,32,42,128,132,276+s,282+s,286+s]
def two (s : Nat) := Small286.shift.map (fun k => k+107+s)
def variant (s : Nat) (xs : List Nat) : Rules :=
  ⟨286+s, fun n => Small286.encode (decide (n∈allOut s)) (decide (n∈Small286.one)) (decide (n∈xs))⟩
def rules (s : Nat) := variant s (two s)
theorem base_rules : rules 0=Small286.rules := rfl
end Shift286
