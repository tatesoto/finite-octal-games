import XDPOption

/-! Bounded mex evaluation without any assumption that the game is bounded. -/
set_option autoImplicit false
namespace FixedOctal.DP
open StopOctal Effective Assembler Listed FixedOctal Bits Cost

def mexStep (R : Rules) (u : Word) (n b : Nat) :=
  if has R u n b then b+1 else b

def mexLoop (R : Rules) (u : Word) (n : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => mexStep R u n (mexLoop R u n k)

theorem mexLoop_eq (R : Rules) (t : List Nat) (n k : Nat) :
    mexLoop R (packed t) n k = min k (mex (Table.seek R t n)) := by
  induction k with
  | zero => simp [mexLoop]
  | succ k ih =>
    rw [mexLoop,ih,mexStep]
    have is := mex_correct (Table.seek R t n)
    by_cases h : k < mex (Table.seek R t n)
    · rw [Nat.min_eq_left (Nat.le_of_lt h), ite_eq_left ((has_seek R t n k).mpr (is.2 k h))]
      exact (Nat.min_eq_left h).symm
    · rw [Nat.min_eq_right (by omega),ite_eq_right (fun e => is.1 ((has_seek R t n _).mp e))]
      exact (Nat.min_eq_right (by omega)).symm

theorem next_bound (R : Rules) (t : List Nat) (n : Nat) :
    mex (Table.seek R t n) ≤ Table.budget R n :=
  Nat.le_trans (Table.mex_len _) (Table.options_len _ _ _)

theorem next_eq (R : Rules) (t : List Nat) (n : Nat) :
    mexLoop R (packed t) n (Table.budget R n) = mex (Table.seek R t n) := by
  rw [mexLoop_eq,Nat.min_eq_right (next_bound ..)]

variable {X : Type} {C : Context X} {s p : X → Nat} {v : X → List Nat}

theorem poly_budget (R : Rules) (j : PolyN C s p) :
    PolyN C s (fun x => Table.budget R (p x)) :=
  (Poly.numeral C s (1+(R.width+1))).plus (j.fixed_num_mul (R.width+1))

theorem poly_next (R : Rules) (l : Local C) (h : Poly C s (fun x => packed (v x)))
    (j : PolyN C s p) :
    PolyN C s (fun x => mex (Table.seek R (v x) (p x))) := by
  have cur := Poly.current (C:=C) s Effective.num C.size
  have inc := cur.plus (Poly.numeral _ _ 1)
  have test := poly_has R (l.extends Effective.num C.size)
    (lifted h Effective.num) (lifted j Effective.num) cur
  let F := fun x b => mexStep R (packed (v x)) (p x) b
  have step : PolyN (C.extend Effective.num C.size) (wt s Effective.num)
      (fun x : X × Nat => F x.1 x.2) := by
    apply (test.ite inc cur).eq
    intro x
    dsimp only [F,mexStep]
    split <;> rfl
  have a := poly_budget R j
  have loop : PolyN C s (fun x => mexLoop R (packed (v x)) (p x) (Table.budget R (p x))) := by
    refine Poly.iterate_spec (repr:=Effective.num) (step:=F) l a
      (fun x i => mexLoop R (packed (v x)) (p x) i)
      (Poly.numeral _ _ 0) step _ a.as_num (fun _ _ => rfl) ?_
    intro x i hi
    rw [Effective.num,List.length_replicate,mexLoop_eq]
    exact Nat.le_trans (Nat.min_le_left _ _) hi
  exact loop.eq (fun x => congrArg Effective.num (next_eq ..))

end FixedOctal.DP
