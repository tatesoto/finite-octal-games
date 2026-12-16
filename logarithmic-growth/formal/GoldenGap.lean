import FibonacciCount

/-! Integer arithmetic in the ordered embedding of the golden ratio.
    The pair (a,b) denotes a + b φ, so multiplication by φ sends it to
    (b,a+b). To compare N with a+bφ, compare 2N with 2a+b+b√5. -/
namespace OctalGap
open StopOctal

def phiPow : Nat → Nat × Nat
  | 0 => (1,0)
  | k+1 => ((phiPow k).2,(phiPow k).1+(phiPow k).2)

def BelowPhi (N k : Nat) :=
  let a := (phiPow k).1
  let b := (phiPow k).2
  2*N < 2*a+b ∨ (2*N-(2*a+b))^2 < 5*(b^2)

theorem second (k : Nat) : (phiPow k).2=fib k := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    cases k with
    | zero => rfl
    | succ k =>
      cases k with
      | zero => rfl
      | succ j =>
        change (phiPow j).2 + (phiPow (j+1)).2 = fib (j+2)
        rw [ih j (by omega),ih (j+1) (by omega),fib_step,Nat.add_comm]

theorem below {n k : Nat} (h : n<fib k) : BelowPhi n k := by
  unfold BelowPhi
  dsimp only
  rw [second]
  right
  have t : 2*n-(2*(phiPow k).1+fib k) ≤ fib k := by omega
  have le := Nat.mul_le_mul t t
  have hp := Nat.mul_pos (show 0<fib k by omega) (show 0<fib k by omega)
  rw [Nat.pow_two,Nat.pow_two]
  omega

theorem scaled (k c : Nat) : c * fib k ≤ fib (k+c+1) := by
  induction c with
  | zero => simp
  | succ c ih =>
    rw [Nat.succ_mul,show k+(c+1)+1=k+c+2 by omega,fib_step (k+c)]
    have := fib_mono (show k≤k+c by omega)
    omega

/-- Exact algebraic-number version: N < φ^(M(N)+c), for every N.
    This is equivalent to the stated lower bound with an additive constant. -/
theorem golden_lower_bound {R : Rules} {Z : Prop} {g : Nat → Nat} {p : Nat}
    (law : Recurrence R Z g) (hp : 0<p) (v : Int → Nat) (hv : ∀ n, v (n+p)=v n)
    (hu : ∀ B, ∃ N, B<count g (fun n => v n) N) :
    ∃ c, ∀ N, BelowPhi N (count g (fun n => v n) N+c) := by
  obtain ⟨C,_,h⟩ := integer_background law hp v hv hu
  refine ⟨3+C+1,?_⟩
  intro N
  apply below
  have := Nat.lt_of_lt_of_le (h N) (scaled _ C)
  simpa only [Nat.add_assoc] using this

#print axioms golden_lower_bound
end OctalGap
