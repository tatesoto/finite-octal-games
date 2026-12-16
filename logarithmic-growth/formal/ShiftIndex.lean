import DyadicCounts

/-! Index and count bounds for arbitrary (not necessarily small) centers. -/
namespace DyadicCounts
open OctalGap
set_option maxHeartbeats 4000000

/-- The implied constant depends on A; there is no uniform-in-A assertion. -/
theorem variable_logs {A d N : Nat} (ha : 256+d≤A) (hn : A≤N+d) :
    idx A d N + 8 ≤ N.log2 ∧ N.log2 ≤ idx A d N + A.log2 + 1 := by
  obtain ⟨le,lt⟩ := index_range ha hn
  let j := idx A d N
  change A*2^j≤N+d at le
  change N+d<A*2^(j+1) at lt
  change j+8≤N.log2 ∧ N.log2≤j+A.log2+1
  have hl := Nat.mul_le_mul_right (2^j) ha
  rw [Nat.add_mul] at hl
  have hd := Nat.mul_le_mul_left d (Nat.two_pow_pos j)
  have hu := Nat.mul_le_mul_right (2^(j+1)) (Nat.le_of_lt (Nat.lt_log2_self (n:=A)))
  rw [←Nat.pow_add] at hu
  constructor
  · rw [Nat.le_log2 (by omega),Nat.pow_add,show 2^8=256 by decide];omega
  · have e : N.log2<A.log2+1+(j+1) := by
      rw [Nat.log2_lt (by omega)];omega
    omega

theorem count_stable (g v : Nat → Nat) (N S : Nat)
    (eq : ∀ n, N<n → n≤N+S → g n=v n) :
    count g v (N+S) = count g v N := by
  induction S with
  | zero => rfl
  | succ S ih =>
    rw [←Nat.add_assoc,count,ite_eq_left (eq _ (by omega) (by omega)),Nat.add_zero]
    exact ih (by intro n hl hu;exact eq n hl (by omega))

#print axioms variable_logs
end DyadicCounts
