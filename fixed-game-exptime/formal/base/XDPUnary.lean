import XDPBits
import XRawFields
import XTable

/-! Unary rows are enough: even without a global bound on SG, a fixed
octal rule has only linearly many options at any one heap. -/
set_option autoImplicit false
namespace FixedOctal.DP
open StopOctal Effective Assembler Listed FixedOctal Bits Cost

def packed (t : List Nat) : Word :=
  t.flatMap (fun n => Effective.num n ++ [false])

def skipEntry (v : Word) := v.drop (onesPrefix v+1)

def skipN : Nat → Word → Word
  | 0,w => w
  | i+1,w => skipEntry (skipN i w)

def atVal (u : Word) (i : Nat) := onesPrefix (skipN i u)

theorem head_eq (n : Nat) (ys : Word) :
    onesPrefix (Effective.num n ++ false::ys) = n := by
  unfold Effective.num
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [List.replicate_succ,List.cons_append,onesPrefix,ih]
    omega

theorem skip_one (n : Nat) (ys : Word) :
    skipEntry (Effective.num n ++ false::ys) = ys := by
  rw [skipEntry,head_eq]
  have h := List.drop_left (l₁:=Effective.num n ++ [false]) (l₂:=ys)
  simpa [Effective.num] using h

theorem skip_packed (t : List Nat) (i : Nat) :
    skipN i (packed t)=packed (t.drop i) := by
  induction i with
  | zero => simp [skipN]
  | succ i ih =>
    rw [skipN,ih,← List.drop_drop (j:=i) (i:=1)]
    cases t.drop i with
    | nil => rfl
    | cons n ys => simp [packed,skip_one]

theorem at_packed (t : List Nat) (i : Nat) :
    atVal (packed t) i = t[i]?.getD 0 := by
  rw [atVal,skip_packed,←List.head?_drop]
  cases t.drop i with
  | nil => rfl
  | cons n ys => simp [packed,head_eq]

theorem skip_le (i : Nat) (u : Word) : (skipN i u).length ≤ u.length := by
  induction i with
  | zero => exact Nat.le_refl _
  | succ i ih =>
    rw [skipN,skipEntry,List.length_drop]
    omega

variable {X : Type} {C : Context X} {s p : X → Nat} {u : X → Word}

theorem poly_at (l : Local C) (h : Poly C s u) (j : PolyN C s p) :
    PolyN C s (fun x => atVal (u x) (p x)) := by
  have cur := Poly.current (C:=C) s (id : Word → Word) C.size
  have step := cur.drop (cur.onesPrefix.plus (Poly.numeral _ _ 1))
  have result := Poly.iterate_spec (repr:=(id : Word → Word))
    (step:=fun _ w => skipEntry w) l j (fun x i => skipN i (u x))
    h step (fun x => (u x).length) h.1 (fun _ _ => rfl) (fun _ i _ => skip_le i _)
  exact result.onesPrefix

end FixedOctal.DP
