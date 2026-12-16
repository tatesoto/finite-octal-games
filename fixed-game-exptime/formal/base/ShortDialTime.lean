import ShortDial

set_option autoImplicit false

namespace FixedOctal.Dial
open StopOctal Bits Cost ClockMargin

/-- A single polynomial handles the parser and the subsequent computation.
Its coefficients do not depend on the program being simulated. -/
theorem joint {s T : Word → Nat} (g : Growth s T) :
    ∃ A b : Nat, ∀ (w : Word) (L n : Nat), s w<n → L≤10*n →
      L*(2*L+5)+T w+2≤A*n^b := by
  obtain ⟨a,d,h⟩ := g
  have p := (Growth.base (id : Nat → Nat)).addC 1
  have l := p.mulC 10
  obtain ⟨A,b,u⟩ := ((l.mul ((l.mulC 2).addC 5)).add ((p.pow d).mulC a)).addC 2
  refine ⟨A,b,fun w L n k e => ?_⟩
  have v := u (n-1)
  simp only [id,Nat.sub_add_cancel (by omega : 1≤n)] at v
  exact Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add
    (Nat.mul_le_mul e (by omega)) (Nat.le_trans (h w)
      (Nat.mul_le_mul_left a (Nat.pow_le_pow_left k d)))) 2) v

/-- The time budget is sufficient at every large stride, not only
along a sequence chosen for a prescribed two-adic valuation. -/
theorem ample (A b d : Nat) {c : Nat} (hc : 2^(A+4*b+d+8)≤c) (m : Nat) :
    A*(c*(m+3)+2^(d*(m+1)))^b<2^(c*(m+2)) := by
  have pos : 0<c := Nat.lt_of_lt_of_le (Nat.pow_pos (by decide : 0<2)) hc
  let s := c.log2
  have lo : A+4*b+d+8≤s := (Nat.le_log2 (by omega)).mpr hc
  have hi : c≤2^s+2^s := by
    have e : c<2^(s+1) := Nat.lt_log2_self
    rw [Nat.two_pow_succ] at e
    omega
  have cp : s*s≤c := Nat.le_trans (sq s (by omega)) (Nat.log2_self_le (by omega))
  have w := one_bound A b d s m lo
  have a := Nat.mul_le_mul_right (m+1) cp
  have b' := Nat.mul_lt_mul_of_pos_left (show m+1<m+2 by omega) pos
  refine Nat.lt_of_le_of_lt ?_ (Nat.pow_lt_pow_right (by decide : 1<2)
    (Nat.lt_of_le_of_lt a b'))
  exact Nat.le_trans (Nat.mul_le_mul_left A (Nat.pow_le_pow_left
    (Nat.add_le_add_right (Nat.mul_le_mul_right _ hi) _) _)) w

theorem allowance {T : Word → Nat} (g : Growth size T) :
    ∃ A b : Nat,∀ (name x : Word) (d c : Nat), 3≤c → exactTwo (selector name d) c →
      let L := 10*(c*(x.length+3)+1)
      L*(2*L+5)+T (Parse.packet c x)+2 ≤ A*(c*(x.length+3)+2^(d*(x.length+1)))^b := by
  obtain ⟨A,b,h⟩ := joint g
  refine ⟨A,b,fun name x d c hc he => ?_⟩
  have e := Nat.mul_le_mul_right x.length hc
  have y : 0<2^(d*(x.length+1)) := Nat.pow_pos (by decide)
  apply h
  · rw [(packet_exact name x d hc he).2,Nat.mul_add c]
    omega
  · omega

#print axioms allowance
#print axioms ample
end FixedOctal.Dial

