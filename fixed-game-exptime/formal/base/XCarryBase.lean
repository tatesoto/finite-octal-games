import Std

/-! Finite signed digits and the single-coordinate binary carry. -/
namespace FixedOctal.Pack

def eval (B : Int) : Nat → (Nat → Int) → Int
  | 0,_ => 0
  | n+1,f => f 0+B*eval B n (fun j => f (j+1))

theorem eval_eq (B : Int) (n : Nat) {f g : Nat → Int} (h : ∀ j,j<n → f j=g j) :
    eval B n f=eval B n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    rw [eval,eval,h 0 (by omega),ih (fun j hj => h (j+1) (by omega))]

theorem eval_add (B : Int) (n : Nat) (f g : Nat → Int) :
    eval B n (fun j => f j+g j)=eval B n f+eval B n g := by
  induction n generalizing f g with
  | zero => simp [eval]
  | succ n ih =>
    rw [eval,eval,eval,ih,Int.mul_add]
    omega

theorem eval_mul (B a : Int) (n : Nat) (f : Nat → Int) :
    eval B n (fun j => a*f j)=a*eval B n f := by
  induction n generalizing f with
  | zero => simp [eval]
  | succ n ih =>
    rw [eval,eval,ih,Int.mul_add,←Int.mul_assoc,Int.mul_comm B a,Int.mul_assoc]

theorem noMultiple {B t : Int} (p : 0<B) (u : -B<t) (v : t<B) (h : B∣t) :
    t=0 := by
  obtain ⟨k,rfl⟩ := h
  by_cases h : 1≤k
  · have := Int.mul_le_mul_of_nonneg_left h (Int.le_of_lt p)
    rw [Int.mul_one] at this;omega
  by_cases h₁ : k≤ -1
  · have := Int.mul_le_mul_of_nonneg_left h₁ (Int.le_of_lt p)
    rw [Int.mul_neg,Int.mul_one] at this;omega
  rw [show k=0 by omega,Int.mul_zero]

theorem eval_inj {B : Int} {n : Nat} {f g : Nat → Int} (p : 0<B)
    (d : ∀ j,j<n → -B<f j-g j ∧ f j-g j<B)
    (e : eval B n f=eval B n g) :
    ∀j,j<n → f j=g j := by
  induction n generalizing f g with
  | zero => omega
  | succ n ih =>
    rw [eval,eval] at e
    let f' := fun j => f (j+1)
    let g' := fun j => g (j+1)
    have u := d 0 (by omega)
    have div : B∣(f 0-g 0) := by
      refine ⟨eval B n g' - eval B n f',?_⟩
      unfold f' g'
      rw [Int.mul_sub];omega
    have h := noMultiple p u.1 u.2 div
    have t : eval B n f'=eval B n g' := by
      apply Int.eq_of_mul_eq_mul_left (Int.ne_of_gt p)
      unfold f' g'
      omega
    intro j hj
    cases j with
    | zero => omega
    | succ j =>
      exact ih (fun k hk => d (k+1) (by omega)) t j (by omega)

def bit (x j : Nat) : Int := (x.testBit j).toNat

theorem bit_bound (x j : Nat) : 0≤bit x j ∧ bit x j≤1 := by
  unfold bit
  cases x.testBit j <;> decide

theorem bit_first (x : Nat) : bit x 0 = ((x%2:Nat):Int) := by
  unfold bit
  rw [Nat.testBit_zero]
  rcases Nat.mod_two_eq_zero_or_one x with h|h <;> simp [h]

theorem bit_next (x j : Nat) : bit x (j+1)=bit (x/2) j := by
  unfold bit
  rw [Nat.testBit_succ]

def coefficient (k j : Nat) : Int := if j<k then -1 else if j=k then 1 else 0

theorem coef_lt {k j : Nat} (h : j<k) : coefficient k j= -1 := by simp [coefficient,h]
theorem coef_eq (k : Nat) : coefficient k k=1 := by simp [coefficient]
theorem coef_gt {k j : Nat} (h : k<j) : coefficient k j=0 := by
  simp [coefficient,Nat.not_lt_of_gt h,Nat.ne_of_gt h]

theorem coef_bdd (k j : Nat) : -1≤coefficient k j ∧ coefficient k j≤1 := by
  rcases Nat.lt_trichotomy j k with a|a|a
  · simp [coef_lt a]
  · subst j;simp [coef_eq]
  · simp [coef_gt a]

theorem coef_next (k j : Nat) : coefficient (k+1) (j+1)=coefficient k j := by
  simp [coefficient]

theorem change_bit (x : Nat) : ∃ k, ∀ j, bit (x+1) j=bit x j+coefficient k j := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    rcases Nat.mod_two_eq_zero_or_one x with h|h
    · refine ⟨0,fun j => ?_⟩
      cases j with
      | zero => rw [bit_first,bit_first,coef_eq,h,show (x+1)%2=1 by omega]; decide
      | succ j =>
        rw [bit_next,bit_next,show (x+1)/2=x/2 by omega,coef_gt (show 0<j+1 by omega),Int.add_zero]
    · obtain ⟨k,g⟩ := ih (x/2) (by omega)
      refine ⟨k+1,fun j => ?_⟩
      cases j with
      | zero =>
        rw [bit_first,bit_first,coef_lt (show 0<k+1 by omega),h,show (x+1)%2=0 by omega];decide
      | succ j =>
        rw [bit_next,bit_next,show (x+1)/2=x/2+1 by omega,coef_next]
        exact g j

end FixedOctal.Pack

