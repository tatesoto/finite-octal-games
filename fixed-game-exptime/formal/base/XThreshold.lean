import XBlock

/-! The sole variable threshold, all block widths and the clock comparison
in the published reduction are congruent for arbitrary allowed c. -/
namespace FixedOctal.Block

def threshold (c : Nat) := (P c-1)/63

theorem radix {c : Nat} : P c=64^(c-1) := by
  rw [P,Nat.pow_mul]

theorem sixtyfour_mod (c : Nat) : 64^c % 63=1 := by
  induction c with
  | zero => decide
  | succ c ih =>
    rw [Nat.pow_succ,Nat.mul_mod,ih]

theorem position (c : Nat) : 63*threshold c+1=P c := by
  have h : P c%63=1 := by rw [radix,sixtyfour_mod]
  have s := Nat.div_add_mod (P c) 63
  have e : (P c-1)/63=P c/63 := by omega
  unfold threshold
  rw [e]
  omega

theorem threshold_ok {c : Nat} (h : 3≤c) : 32≤threshold c := by
  have e := position c
  have t : 64^2≤P c := by
    rw [radix]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  omega

theorem index_above (c : Nat) (x : Bits.Word) : threshold c < index c x := by
  have h := position c
  let A := packed c x * Q c ^ 2 + P c * Q c
  have p : threshold c <16*(A+P c) := by omega
  unfold index
  change _ < 1+5*Q c^(x.length+2)+16*(A+P c)
  omega

theorem literal_cut {c : Nat} (h : 0<c) (d : Nat) :
    16*(4*d)*(63*threshold c+1)=d*Q c := by rw [position,carry_eq h]

end FixedOctal.Block

