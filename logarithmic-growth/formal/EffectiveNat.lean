import EffectivePair

/-!
Primitive recursion and arithmetic. Natural n is represented by n true
bits; Booleans are singleton bit strings. Representations need not be
efficient: all closure theorems here concern exact computability only.
-/
namespace StopOctal.Effective
open StopOctal.Binary

def num (n : Nat) : Bits := List.replicate n true

def bit (b : Bool) : Bits := [b]

def prodCode {A B : Type} (ra : A → Bits) (rb : B → Bits) (x : A × B) :=
  pair (ra x.1) (rb x.2)

variable {X Y A : Type} {C : Context X} {D : Context Y}
variable {f g : X → Nat} {p q : X → Bool}

abbrev Number (C : Context X) (f : X → Nat) := Computes C (fun x => num (f x))
abbrev Boolean (C : Context X) (p : X → Bool) := Computes C (fun x => bit (p x))

theorem numer (C : Context X) (k : Nat) : Number C (fun _ => k) := constant _ _
theorem bool (C : Context X) (b : Bool) : Boolean C (fun _ => b) := constant _ _

theorem Number.inc (h : Number C f) : Number C (fun x => f x + 1) :=
  (h.cons true).eq (fun _ => (List.replicate_succ).symm)

theorem Number.pred (h : Number C f) : Number C (fun x => f x - 1) :=
  h.tail.eq (fun _ => List.tail_replicate)

theorem Number.add (h : Number C f) (k : Number C g) : Number C (fun x => f x+g x) :=
  (h.append k).eq (fun _ => List.replicate_append_replicate)

theorem Number.positive (h : Number C f) : Boolean C (fun x => decide (0<f x)) := by
  apply (h.choose (bool _ false) (bool _ true) (bool _ true)).eq
  intro x
  dsimp only
  cases f x <;> simp [num,List.replicate_succ,choose]

theorem Boolean.cond {u v : X → Bits} (h : Boolean C p)
    (hu : Computes C u) (hv : Computes C v) :
    Computes C (fun x => if p x then u x else v x) := by
  apply (h.choose hv hv hu).eq
  intro x
  cases p x <;> rfl

theorem Boolean.ite (repr : A → Bits) {u v : X → A} (h : Boolean C p)
    (hu : Computes C (fun x => repr (u x))) (hv : Computes C (fun x => repr (v x))) :
    Computes C (fun x => repr (if p x then u x else v x)) :=
  (h.cond hu hv).eq (fun x => by cases p x <;> rfl)

theorem Boolean.neg (h : Boolean C p) : Boolean C (fun x => !p x) :=
  (h.cond (bool _ false) (bool _ true)).eq (fun x => by dsimp only; cases p x <;> rfl)

theorem Boolean.conj (h : Boolean C p) (k : Boolean C q) :
    Boolean C (fun x => p x && q x) :=
  (h.cond k (bool _ false)).eq (fun x => by dsimp only; cases p x <;> rfl)

theorem Boolean.disj (h : Boolean C p) (k : Boolean C q) :
    Boolean C (fun x => p x || q x) :=
  (h.cond (bool _ true) k).eq (fun x => by dsimp only; cases p x <;> rfl)

def recur (z : A) (s : Nat → A → A) : Nat → A
  | 0 => z
  | n+1 => s n (recur z s n)

theorem recur_fold (z : A) (s : Nat → A → A) (n : Nat) :
    (num n).foldl (fun p (_ : Bool) => (p.1+1,s p.1 p.2)) (0,z) =
      (n,recur z s n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show num (n+1)=num n ++ [true] from List.replicate_succ',
      List.foldl_append,ih]
    rfl

/-- Primitive recursion with unrestricted original inputs and a
represented previous result of any type A. -/
theorem primitive (repr : A → Bits) {z : X → A} {s : X → Nat → A → A}
    (hn : Number C f) (hz : Computes C (fun x => repr (z x)))
    (hs : ∀ n, C.size≤n → Computes (C.extend (prodCode num repr) n)
      (fun u => repr (s u.1 u.2.1 u.2.2))) :
    Computes C (fun x => repr (recur (z x) (s x) (f x))) := by
  let out := prodCode num repr
  let act : X → Nat × A → Bool → Nat × A :=
    fun x v _ => (v.1+1,s x v.1 v.2)
  have hi : Computes C (fun x => out (0,z x)) := (numer C 0).pair hz
  have hb : ∀ j, C.size≤j → ∀ b, Computes (C.extend out j)
      (fun p => out (act p.1 p.2 b)) := by
    intro j hj _
    have hk : Number (C.extend out j) (fun p => p.2.1) :=
      first_pair (C:=C.extend out j) (f:=fun p => num p.2.1) (g:=fun p => repr p.2.2) (current C out j)
    exact hk.inc.pair (hs j hj)
  have h := fold (repr:=out) (init:=fun x => (0,z x)) (step:=act) hn hi hb
  have hh : Computes C (fun x => out (f x,recur (z x) (s x) (f x))) :=
    h.eq (fun x => congrArg out (recur_fold _ _ _))
  exact second_pair (f:=fun x => num (f x)) hh

theorem current_count (C : Context X) (repr : A → Bits) (n : Nat) :
    Number (C.extend (prodCode num repr) n) (fun p => p.2.1) :=
  first_pair (g:=fun p => repr p.2.2) (current _ _ _)

theorem current_value (C : Context X) (repr : A → Bits) (n : Nat) :
    Computes (C.extend (prodCode num repr) n) (fun p => repr p.2.2) :=
  second_pair (f:=fun p => num p.2.1) (current _ _ _)

theorem iterate (repr : A → Bits) {z : X → A} {s : X → A → A}
    (hn : Number C f) (hz : Computes C (fun x => repr (z x)))
    (hs : ∀ n, C.size≤n → Computes (C.extend repr n)
      (fun u => repr (s u.1 u.2))) :
    Computes C (fun x => repr (recur (z x) (fun _ => s x) (f x))) := by
  have h := fold (repr:=repr) (init:=z) (step:=fun x a _ => s x a)
    hn hz (fun n h _ => hs n h)
  apply h.eq
  intro x
  apply congrArg repr
  induction f x with
  | zero => rfl
  | succ k ih => rw [show num (k+1)=num k ++ [true] from List.replicate_succ',
      List.foldl_append,ih];rfl

theorem iterate_spec (repr : A → Bits) (h : Number C f)
    (v : X → Nat → A) (s : X → A → A)
    (z : Computes C (fun x => repr (v x 0)))
    (hs : ∀ n, C.size≤n → Computes (C.extend repr n) (fun u => repr (s u.1 u.2)))
    (he : ∀ x k, v x (k+1)=s x (v x k)) :
    Computes C (fun x => repr (v x (f x))) := by
  apply (iterate repr (s:=s) (z:=fun x => v x 0) h z hs).eq
  intro x
  apply congrArg repr
  induction f x with
  | zero => rfl
  | succ k ih => rw [recur,ih,he]

theorem Number.mul (h : Number C f) (k : Number C g) : Number C (fun x => f x*g x) := by
  apply iterate_spec num k (fun x i => f x*i) (fun x v => v+f x)
  · simpa using (numer C 0)
  · intro n _
    exact Number.add (current C num n) (h.lift num n)
  · intro x i; exact Nat.mul_succ _ _

theorem Number.sub (h : Number C f) (k : Number C g) : Number C (fun x => f x-g x) := by
  apply iterate_spec num k (fun x i => f x-i) (fun _ v => v-1)
  · exact h
  · intro n _
    exact Number.pred (current C num n)
  · intro x i;omega

theorem Number.pow (h : Number C f) (k : Number C g) : Number C (fun x => f x^g x) := by
  apply iterate_spec num k (fun x i => f x^i) (fun x v => v*f x)
  · simpa using numer C 1
  · intro n _
    exact Number.mul (current C num n) (h.lift num n)
  · intro x i; exact Nat.pow_succ _ _

theorem Number.lt (h : Number C f) (k : Number C g) :
    Boolean C (fun x => decide (f x<g x)) :=
  (k.sub h).positive.eq (fun _ => by apply congrArg bit; apply Bool.eq_iff_iff.mpr; simp;omega)

theorem Number.le (h : Number C f) (k : Number C g) :
    Boolean C (fun x => decide (f x≤g x)) :=
  (k.lt h).neg.eq (fun _ => by apply congrArg bit; apply Bool.eq_iff_iff.mpr; simp)

theorem Number.equals (h : Number C f) (k : Number C g) :
    Boolean C (fun x => decide (f x=g x)) :=
  ((h.le k).conj (k.le h)).eq (fun x => by
    apply congrArg bit; apply Bool.eq_iff_iff.mpr; simp;omega)

end StopOctal.Effective


