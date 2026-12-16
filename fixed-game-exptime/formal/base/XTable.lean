import XRules
import XBits

/-! Executable sequential table evaluation of the true normal-play nim sequence
and structural bounds on the option lists. This is not a machine-time model. -/
namespace FixedOctal.Table
open StopOctal Bits

def seek (R : Rules) (t : List Nat) (n : Nat) : List Nat :=
  options R (fun i => t[i]?.getD 0) n

def tab (R : Rules) : Nat → List Nat
  | 0 => []
  | n+1 =>
    let t := tab R n
    t++[mex (seek R t n)]

@[simp] theorem tab_length (R : Rules) (n : Nat) : (tab R n).length=n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [tab,ih]

theorem tab_at (R : Rules) {n i : Nat} (h : i<n) : (tab R n)[i]?=some (game R i) := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    rw [tab]
    by_cases e : i<n
    · rw [List.getElem?_append_left (by simpa using e), ih e]
    have g : i=n := by omega
    subst i
    rw [List.getElem?_append_right (by simp only [tab_length];exact Nat.le_refl _),tab_length,Nat.sub_self]
    change some (mex (seek R (tab R n) n)) = _
    congr 1
    have u := mex_correct (seek R (tab R n) n)
    refine (u.convert (fun z => (options_correct R _ _ z).trans ?_)).unique (game_spec R n)
    exact move_congr R _ _ _ (fun j hj => by rw [ih hj];rfl) z

def compute (R : Rules) (h : Nat) : Nat := ((tab R (h+1))[h]?).getD 0

theorem compute_spec (R : Rules) (h : Nat) : compute R h=game R h := by
  unfold compute
  rw [tab_at R (by omega)]
  rfl

theorem one_len {P : Prop} [Decidable P] (a : Unit → Nat) : (oneIf P a).length≤1 := by
  unfold oneIf
  split <;> simp

theorem flat_len {α β : Type} (x : List α) (f : α → List β) (K : Nat)
    (h : ∀ a∈x,(f a).length≤K) : (x.flatMap f).length≤x.length*K := by
  induction x with
  | nil => simp
  | cons a x ih =>
    have l := h a (List.mem_cons_self ..)
    have u := ih (fun b e => h b (List.mem_cons_of_mem _ e))
    simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul]
    omega

def budget (R : Rules) (n : Nat) := 1+(R.width+1)+(R.width+1)*n

theorem options_len (R : Rules) (g : Nat → Nat) (n : Nat) :
    (options R g n).length≤budget R n := by
  unfold options budget
  have a := one_len (P:=allow R 0 n) (fun _ => 0)
  have b := flat_len (List.range (R.width+1))
    (fun d => oneIf (allow R 1 d ∧ d<n) (fun _ => g (n-d))) 1 (fun _ _ => one_len _)
  have base (d : Nat) :
      ((List.range n).flatMap (fun x => oneIf (allow R 2 d ∧ 0<x ∧ x+d<n)
        (fun _ => g x ^^^ g (n-d-x)))).length≤n := by
    have h := flat_len (List.range n)
      (fun x => oneIf (allow R 2 d ∧ 0<x ∧ x+d<n) (fun _ => g x ^^^ g (n-d-x)))
      1 (fun _ _ => one_len _)
    simpa only [List.length_range,Nat.mul_one] using h
  have c := flat_len (List.range (R.width+1))
    (fun d => (List.range n).flatMap (fun x => oneIf
      (allow R 2 d ∧ 0<x ∧ x+d<n) (fun _ => g x ^^^ g (n-d-x)))) n
    (fun d _ => base d)
  simp only [List.length_range,Nat.mul_one] at b c
  simp only [List.length_append]
  omega

theorem mex_len (xs : List Nat) : mex xs≤xs.length := by
  have a := mex_correct xs
  have b : List.range (mex xs) ⊆ xs := fun z h => a.2 z (List.mem_range.mp h)
  have c := (List.nodup_range).length_le_of_subset b
  simpa only [List.length_range] using c

theorem game_bound (R : Rules) (n : Nat) : game R n≤budget R n := by
  rw [game]
  exact Nat.le_trans (mex_len _) (options_len R _ n)

theorem monotone_budget (R : Rules) {n m : Nat} (h : n≤m) : budget R n≤budget R m := by
  unfold budget
  exact Nat.add_le_add_left (Nat.mul_le_mul_left (R.width+1) h) _

theorem budget_le (R : Rules) (n : Nat) : budget R n < (R.width+3)*(n+1) := by
  unfold budget
  have e : (R.width+3)*(n+1)=1+(R.width+1)+(R.width+1)*n+(2*n+1) := by grind only
  omega

theorem canonical_size {n k : Nat} (hk : 0<k) (h : n<2^k) : (canonical n).length≤k := by
  by_cases e : n=0
  · subst n; simp [canonical];omega
  rw [canonical_positive (by omega),List.length_cons,padded_length]
  have u := (Nat.log2_lt e).mpr h
  omega

theorem budget_word (R : Rules) {n k : Nat} (hn : n<2^k) :
    game R n<2^((R.width+3).log2+1+k) := by
  have hu : R.width+3 < 2^((R.width+3).log2+1) :=
    (Nat.log2_eq_iff (by omega : R.width+3≠0)).mp rfl |>.2
  have w := budget_le R n
  have v : 0<n+1 := by omega
  have b := Nat.mul_lt_mul_of_pos_right hu v
  have c := Nat.mul_le_mul_left (2^((R.width+3).log2+1)) (show n+1≤2^k by omega)
  rw [Nat.pow_add]
  exact Nat.lt_of_lt_of_le (Nat.lt_trans (Nat.lt_of_le_of_lt (game_bound R n) w) b) c

theorem lookup (R : Rules) {m i : Nat} (h : i<m) :
    ((tab R m)[i]?.getD 0).log2 ≤ (R.width+3).log2+1+m := by
  rw [tab_at R h]
  change (game R i).log2≤_
  by_cases a : game R i=0
  · simp [a]
  have g := budget_word R (n:=i) (k:=m) (by have := Nat.lt_two_pow_self (n:=m); omega)
  have q := (Nat.log2_lt a).mpr g
  omega

end FixedOctal.Table

