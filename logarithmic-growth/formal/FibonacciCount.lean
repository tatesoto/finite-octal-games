import FibonacciGap

/-! Convert the local recurrence into the exact integer version of
    M(N) ≥ log_phi N - O(1).  The Fibonacci numbers here start at 0,1. -/
namespace OctalGap
open StopOctal
set_option maxHeartbeats 4000000

def count (g v : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => count g v n + if g (n+1)=v (n+1) then 0 else 1

variable {g v : Nat → Nat} {a b : Nat}

theorem count_list (g v : Nat → Nat) (N : Nat) :
    count g v N = ((List.range (N+1)).filter (fun i => decide (0<i ∧ g i≠v i))).length := by
  induction N with
  | zero => simp [count]
  | succ n ih =>
    rw [count,List.range_succ,List.filter_append,List.length_append,←ih]
    by_cases h : g (n+1)=v (n+1) <;> simp [h]

theorem count_le (g v : Nat → Nat) (h : a≤b) : count g v a ≤ count g v b := by
  induction b with
  | zero => rw [show a=0 by omega]; omega
  | succ n ih =>
    by_cases e : a=n+1
    · rw [e]; omega
    have := ih (by omega)
    rw [count]; omega

theorem count_lt (h : a<b) (bad : Bad g v b) : count g v a<count g v b := by
  cases b with
  | zero => omega
  | succ n =>
    have := count_le g v (show a≤n by omega)
    rw [count,ite_eq_right bad.2]; omega

theorem first_above {N k : Nat} (hk : count g v N < count g v k) :
    ∃ e, N<e ∧ Bad g v e ∧ count g v e=count g v N+1 := by
  induction k with
  | zero => rw [count] at hk; omega
  | succ j ih =>
    by_cases h : count g v N<count g v j
    · exact ih h
    have hn : N<j+1 := by
      by_cases hn : N<j+1
      · exact hn
      have := count_le g v (show j+1≤N by omega)
      omega
    refine ⟨j+1,hn,?_⟩
    rw [count] at hk ⊢
    by_cases e : g (j+1)=v (j+1)
    · rw [ite_eq_left e] at hk;omega
    rw [ite_eq_right e] at hk ⊢
    exact ⟨⟨by omega,e⟩,by omega⟩

def fib : Nat → Nat
  | 0 => 0
  | 1 => 1
  | n+2 => fib (n+1)+fib n

theorem fib_step (n : Nat) : fib (n+2)=fib (n+1)+fib n := by rw [fib]

theorem fib_pos (n : Nat) : 1≤fib (n+1) := by
  induction n with
  | zero => decide
  | succ n ih => rw [fib]; omega

theorem fib_mono (h : a≤b) : fib a ≤ fib b := by
  induction b with
  | zero => rw [show a=0 by omega]; omega
  | succ n ih =>
    by_cases e : a=n+1
    · rw [e]; omega
    have := ih (by omega)
    cases n with
    | zero => simp [fib] at *; omega
    | succ j => rw [fib]; omega

theorem extension {i j : Nat} (h : i<j) (c : Nat) :
    c*fib (i+2)+c ≤ c*fib (j+2) := by
  have hmono := Nat.mul_le_mul_left c (fib_mono (show i+1+2≤j+2 by omega))
  have hpos := Nat.mul_le_mul_left c (fib_pos i)
  rw [fib_step (i+1),show i+1+1=i+2 by omega,Nat.mul_add] at hmono
  omega

theorem combine {i j k : Nat} (hi : i<j) (hj : j<k) (c : Nat) :
    c*fib (i+2)+c*fib (j+2) ≤ c*fib (k+2) := by
  have h1 := Nat.mul_le_mul_left c (fib_mono (show i+2≤j+1 by omega))
  have h2 := Nat.mul_le_mul_left c (fib_mono (show j+1+2≤k+2 by omega))
  rw [fib_step (j+1),show j+1+1=j+2 by omega,Nat.mul_add] at h2
  omega

theorem exponential {L : Nat} (h : ∀ n, Bad g v n → Local g v L n)
    (e : Nat) (bad : Bad g v e) : e+L ≤ (2*L)*fib (count g v e+2) := by
  induction e using Nat.strongRecOn with
  | ind e ih =>
    rcases h e bad with small | ⟨a,ha,ea,bound⟩ | ⟨a,b,ha,hb,ab,be,bound⟩
    · have h₀ : 1≤fib (count g v e+2) := fib_pos (count g v e+1)
      have := Nat.mul_le_mul_left (2*L) h₀; omega
    · have := ih a ea ha
      have := extension (count_lt ea bad) (2*L)
      omega
    · have := ih a (by omega) ha
      have := ih b be hb
      have := combine (count_lt ab hb) (count_lt be bad) (2*L)
      omega

/-- The bound holds for every N with one positive constant C.
    The Boolean alternative Z=True permits a 0-removal split. -/
theorem fibonacci_lower_bound {R : Rules} {Z : Prop} {p : Nat}
    (law : Recurrence R Z g) (hp : 0<p) (hv : ∀ n, v (n+p)=v n)
    (hu : ∀ B, ∃ N, B<count g v N) :
    ∃ C, 0<C ∧ ∀ N, N < C*fib (count g v N+3) := by
  obtain ⟨L,hL,h⟩ := local_bound law hp hv
  refine ⟨2*L,by omega,?_⟩
  intro N
  obtain ⟨k,hk⟩ := hu (count g v N)
  obtain ⟨e,he,bad,ec⟩ := first_above hk
  have := exponential h e bad
  rw [ec,show count g v N+1+2=count g v N+3 by omega] at this; omega

theorem integer_background {R : Rules} {Z : Prop} {p : Nat}
    (law : Recurrence R Z g) (hp : 0<p) (v : Int → Nat) (hv : ∀ n, v (n+p)=v n)
    (hu : ∀ B, ∃ N, B<count g (fun n => v n) N) :
    ∃ C, 0<C ∧ ∀ N, N < C*fib (count g (fun n => v n) N+3) :=
  fibonacci_lower_bound (v:=fun n => v n) law hp (by intro n; simp only [Int.natCast_add]; apply hv) hu

theorem ordinary_bound (R : Rules) {p : Nat} (hp : 0<p) (hv : ∀ n, v (n+p)=v n)
    (hu : ∀ B, ∃ N, B<count (game R) v N) :
    ∃ C, 0<C ∧ ∀ N, N < C*fib (count (game R) v N+3) :=
  fibonacci_lower_bound (ordinary R) hp hv hu

#print axioms local_bound
#print axioms count_list
#print axioms fibonacci_lower_bound
#print axioms integer_background
#print axioms ordinary_bound
end OctalGap
