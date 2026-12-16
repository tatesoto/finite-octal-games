import Std

/-! Carry-free comparison of small multisets of atom identifiers.
Adapted from the base-100 comparison in the multi-split proof. -/
namespace StopOctal.One17.Geo
def weight : Nat → Nat
  | 0 => 0
  | i+1 => 16^i

def mass (xs : List Nat) := (xs.map weight).sum

theorem carry (xs : List Nat) :
    mass xs = xs.count 1 + 16*mass (xs.map Nat.pred) := by
  induction xs with
  | nil => simp [mass]
  | cons x xs ih =>
    have eq (t : Nat) (ys : List Nat) : mass (t::ys)=weight t + mass ys := by
      simp [mass]
    rw [eq,List.count_cons,List.map_cons,eq,ih]
    cases x with
    | zero => simp [weight]
    | succ x =>
      cases x with
      | zero => simp [weight]; omega
      | succ y =>
        simp [weight,Nat.pow_succ]
        omega

theorem shifted_count (xs : List Nat) (i : Nat) :
    (xs.map Nat.pred).count (i+1) = xs.count (i+2) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons,List.count_cons,List.count_cons,ih]
    cases x <;> simp

def Fits (depth : Nat) (xs : List Nat) : Prop :=
  xs.length < 16 ∧ ∀ i ∈ xs, i ≤ depth

theorem Fits.lower {d : Nat} {xs : List Nat} (h : Fits (d+1) xs) :
    Fits d (xs.map Nat.pred) := by
  constructor
  · simpa using h.1
  · intro i hi
    obtain ⟨j,hj,hji⟩ := List.mem_map.mp hi
    have hh := h.2 j hj
    rw [←hji,Nat.pred_eq_sub_one]; omega

theorem Fits.flat {xs : List Nat} (h : Fits 0 xs) : mass xs=0 := by
  induction xs with
  | nil => simp [mass]
  | cons x xs ih =>
    have h0 : x=0 := Nat.eq_zero_of_le_zero (h.2 x (by simp))
    have hs := ih ⟨by have h' := h.1; simp at h'; omega,
      fun y hy => h.2 y (List.mem_cons_of_mem x hy)⟩
    simpa [h0,mass,weight] using hs

theorem no_carry {d : Nat} {xs ys : List Nat} {u v : Nat}
    (hx : Fits d xs) (hy : Fits d ys)
    (he : u*16^d+mass xs=v*16^d+mass ys) :
    u=v ∧ ∀ i, 0<i → xs.count i = ys.count i := by
  induction d generalizing xs ys with
  | zero =>
    rw [hx.flat,hy.flat] at he
    refine ⟨by simpa using he,?_⟩
    intro i hi
    rw [List.count_eq_zero_of_not_mem (fun h => Nat.not_le_of_gt hi (hx.2 i h)),
        List.count_eq_zero_of_not_mem (fun h => Nat.not_le_of_gt hi (hy.2 i h))]
  | succ d ih =>
    rw [carry xs,carry ys,Nat.pow_succ,←Nat.mul_assoc,←Nat.mul_assoc v] at he
    have hx1 := Nat.lt_of_le_of_lt (List.count_le_length (a:=1)) hx.1
    have hy1 := Nat.lt_of_le_of_lt (List.count_le_length (a:=1)) hy.1
    have h1 : xs.count 1 = ys.count 1 := by omega
    have he' : u*16^d+mass (xs.map Nat.pred) = v*16^d+mass (ys.map Nat.pred) :=
      by omega
    obtain ⟨hu,hi⟩ := ih hx.lower hy.lower he'
    refine ⟨hu,?_⟩
    intro i hp
    cases i with
    | zero => omega
    | succ i =>
      cases i with
      | zero => exact h1
      | succ j => rw [←shifted_count,←shifted_count,hi _ (by omega)]


end StopOctal.One17.Geo
