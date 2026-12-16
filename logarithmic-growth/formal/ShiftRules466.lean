import Tables466
import NormalPlay

open StopOctal
namespace Shift466
def allOut (s : Nat) : List Nat := [1,2,3,6,7,10,16,24,26,34,38,42,68,194,198,202,460+s,462+s,466+s]
def two (s : Nat) := Small466.shift.map (fun k => k+199+s)
def variant (s : Nat) (xs : List Nat) : Rules :=
  ⟨466+s, fun n => Small466.encode (decide (n∈allOut s)) (decide (n∈Small466.one)) (decide (n∈xs))⟩
def rules (s : Nat) := variant s (two s)
theorem base_rules : rules 0=Small466.rules := rfl
end Shift466
