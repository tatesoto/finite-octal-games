import XCarryBase

namespace FixedOctal.Pack

def delta (B : Int) : Nat → Int
  | 0 => 1
  | k+1 => B*delta B k-1

def ones (B : Int) : Nat → Int
  | 0 => 0
  | k+1 => 1+B*ones B k

theorem delta_formula (B : Int) (k : Nat) : delta B k=B^k-ones B k := by
  induction k with
  | zero => simp [delta,ones]
  | succ k ih =>
    rw [delta,ones,ih,Int.mul_sub,Int.pow_succ,Int.mul_comm (B^k) B]
    omega

theorem delta_two (k : Nat) : delta 2 k=1 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [delta,ih];decide

theorem delta_pos {B : Int} (h : 2≤B) (k : Nat) : 0<delta B k := by
  induction k with
  | zero => simp [delta]
  | succ k ih =>
    rw [delta]
    have k := Int.mul_le_mul_of_nonneg_left (show 1≤delta B k by omega) (show 0≤B by omega)
    rw [Int.mul_one] at k;omega

theorem eval_const0 (B : Int) (n : Nat) : eval B n (fun _ => 0)=0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [eval,ih]

theorem eval_coef (B : Int) {n k : Nat} (h : k<n) :
    eval B n (coefficient k)=delta B k := by
  induction k generalizing n with
  | zero =>
    cases n with
    | zero => omega
    | succ n =>
      rw [eval,coef_eq]
      have q : (fun j => coefficient 0 (j+1))=(fun _ => 0) := by
        funext j;exact coef_gt (by omega)
      rw [q,eval_const0];simp [delta]
  | succ k ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [eval,coef_lt (by omega : 0<k+1),delta]
      have q : (fun j => coefficient (k+1) (j+1))=coefficient k := by
        funext j;exact coef_next k j
      rw [q,ih (by omega)]
      omega

def spread (x : Nat) : Int :=
  if x=0 then 0 else ((x%2:Nat):Int)+64*spread (x/2)
termination_by x

theorem spread_zero : spread 0=0 := by rw [spread];simp

theorem spread_step (x : Nat) : spread x=bit x 0+64*spread (x/2) := by
  by_cases h : x=0
  · subst x;rw [show (0:Nat)/2=0 by decide,spread_zero];decide
  conv => lhs; rw [spread]
  rw [ite_eq_right h,bit_first]

theorem eval_two {n x : Nat} (h : x<2^n) : eval 2 n (bit x)=(x:Int) := by
  induction n generalizing x with
  | zero =>
    have u : x=0 := by simp at h;omega
    subst x;rfl
  | succ n ih =>
    rw [Nat.pow_succ] at h
    rw [eval,bit_first,show (fun j => bit x (j+1))=bit (x/2) by funext j;exact bit_next x j,
      ih (by omega)]
    have e := Nat.div_add_mod x 2
    omega

theorem eval_sixtyfour {n x : Nat} (h : x<2^n) : eval 64 n (bit x)=spread x := by
  induction n generalizing x with
  | zero =>
    have u : x=0 := by simp at h;omega
    subst x;rw [spread_zero];rfl
  | succ n ih =>
    rw [Nat.pow_succ] at h
    rw [eval,show (fun j => bit x (j+1))=bit (x/2) by funext j;exact bit_next x j,
      ih (by omega),←spread_step]

theorem spread_nonnegative (x : Nat) : 0≤spread x := by
  induction x using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : n=0
    · subst n;simp [spread_zero]
    rw [spread_step]
    have a := (bit_bound n 0).1
    have b := ih (n/2) (by omega)
    omega

end FixedOctal.Pack

