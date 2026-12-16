import Std

set_option autoImplicit false

namespace FixedOctal.Multi

theorem rational {D N r u v : Nat} (hr : 0<r) (hu : 0<u) (hv : v≤r)
    (hN : 0<N) (h : D^r ≤ 4^r*N) : D^v ≤ 4^v*N^u := by
  apply (Nat.pow_le_pow_iff_left (Nat.ne_of_gt hr)).mp
  rw [←Nat.pow_mul,Nat.mul_comm v r,Nat.pow_mul,Nat.mul_pow,
      ←Nat.pow_mul 4,Nat.mul_comm v r,Nat.pow_mul 4,←Nat.pow_mul N]
  have e := Nat.pow_le_pow_left h v
  rw [Nat.mul_pow] at e
  exact Nat.le_trans e (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hN
    (Nat.le_trans hv (Nat.le_mul_of_pos_left _ hu))))

#print axioms rational
end FixedOctal.Multi

