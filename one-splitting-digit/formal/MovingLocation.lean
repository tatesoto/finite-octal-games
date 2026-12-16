import MovingNumbers
import MovingMarkColors

namespace Moving.AddressBook
open Moving.Addr
variable {n : Nat}

def loc (n : Nat) (z : Mark) := (z.addr n).toNat

theorem loc_ok (h : 15≤n) {z : Mark} (hz : z.valid n) :
    (loc n z:Int) = z.addr n := by
  have e := (Mark.range h z hz).1
  rw [←span_eq] at e
  exact Int.toNat_of_nonneg (by omega)

end Moving.AddressBook
