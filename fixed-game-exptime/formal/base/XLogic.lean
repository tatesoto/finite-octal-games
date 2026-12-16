import XRules

/-! A finite causal Boolean/sum circuit on positive integers.
The abstract causality is proved here; actual octal placement is a separate obligation. -/
namespace FixedOctal.Circuit

inductive Gate (N i : Nat) where
  | singleton
  | threshold
  | nor (pre : List (Fin i))
  | sum (left right : Fin N)

structure Design (N : Nat) where
  gate (i : Fin N) : Gate N i.val

def inc {N : Nat} (i : Fin N) (j : Fin i.val) : Fin N :=
  ⟨j.val,Nat.lt_trans j.isLt i.isLt⟩

abbrev Signals (N : Nat) := Nat → Fin N → Prop

def law {N : Nat} (C : Design N) (w : Nat) (P : Signals N) (t : Nat) (i : Fin N) : Prop :=
  0<t ∧ match C.gate i with
  | .singleton => t=1
  | .threshold => w≤t
  | .nor js => ∀ j∈js, ¬P t (inc i j)
  | .sum a b => ∃ x y : Fin t, t=x.val+y.val ∧ P x.val a ∧ P y.val b

def run {N : Nat} (C : Design N) (w : Nat) (t : Nat) (i : Fin N) : Prop :=
  0<t ∧ match C.gate i with
  | .singleton => t=1
  | .threshold => w≤t
  | .nor js => ∀ j∈js, ¬run C w t (inc i j)
  | .sum a b => ∃ x y : Fin t, t=x.val+y.val ∧ run C w x.val a ∧ run C w y.val b
termination_by (t,i.val)
decreasing_by
  · exact Prod.Lex.right _ j.isLt
  · exact Prod.Lex.left _ _ x.isLt
  · exact Prod.Lex.left _ _ y.isLt

theorem exact_run {N : Nat} (C : Design N) (w t : Nat) (i : Fin N) :
    run C w t i ↔ law C w (run C w) t i := by
  conv => lhs;rw [run]
  rfl

def Solves {N : Nat} (C : Design N) (w : Nat) (P : Signals N) :=
  ∀ t i, P t i ↔ law C w P t i

theorem unique {N : Nat} {C : Design N} {w : Nat} {P Q : Signals N}
    (p : Solves C w P) (q : Solves C w Q) :
    ∀ t i, P t i ↔ Q t i := by
  intro t
  induction t using Nat.strongRecOn with
  | ind t hi =>
    intro i
    induction h : i.val using Nat.strongRecOn generalizing i with
    | ind k hj =>
      rw [p t i,q t i]
      unfold law
      cases e : C.gate i with
      | singleton => rfl
      | threshold => rfl
      | nor js =>
        have v (j : Fin i.val) : P t (inc i j) ↔ Q t (inc i j) :=
          hj j.val (by rw [←h];exact j.isLt) (inc i j) rfl
        simp [v]
      | sum a b =>
        have x (u : Fin t) : P u.val a ↔ Q u.val a := hi u.val u.isLt a
        have y (u : Fin t) : P u.val b ↔ Q u.val b := hi u.val u.isLt b
        simp [x,y]

theorem realizes {N : Nat} (C : Design N) (w : Nat) :
    ∃ P : Signals N, Solves C w P ∧ ∀ Q, Solves C w Q → Q=P := by
  refine ⟨run C w,exact_run C w,fun P h => ?_⟩
  funext t i
  exact propext (unique h (exact_run C w) t i)

abbrev Support := Nat → Prop
def Positive (P : Support) := ∀ t,P t → 0<t
def sum (A B : Support) (t : Nat) := ∃ x y,A x ∧ B y ∧ t=x+y
def threshold (w : Nat) (t : Nat) := 0<t ∧ w≤t
def unit (t : Nat) := t=1
def scaled (a : Nat) (P : Support) (k : Nat) := ∃ t,P t ∧ a+k=a*t

theorem sum_delay {X Y : Support} (hx : Positive X) (hy : Positive Y)
    {a k : Nat} (_ha : 0<a) :
    scaled a (sum X Y) k ↔ ∃ i j,scaled a X i ∧ scaled a Y j ∧ k=i+j+a := by
  constructor
  · rintro ⟨t,⟨x,y,px,py,rfl⟩,h⟩
    have a₁ := Nat.mul_le_mul_left a (show 1≤x from hx _ px)
    have a₂ := Nat.mul_le_mul_left a (show 1≤y from hy _ py)
    rw [Nat.mul_one] at a₁ a₂
    rw [Nat.mul_add] at h
    exact ⟨a*x-a,a*y-a,⟨x,px,by omega⟩,⟨y,py,by omega⟩,by omega⟩
  · rintro ⟨i,j,⟨x,px,z⟩,⟨y,py,t⟩,rfl⟩
    refine ⟨x+y,⟨x,y,px,py,rfl⟩,?_⟩
    rw [Nat.mul_add]
    omega

theorem threshold_single {w t : Nat} (h : 0<w) :
    (threshold w t ∧ ¬sum (threshold w) unit t) ↔ t=w := by
  constructor
  · rintro ⟨⟨_,r⟩,e⟩
    by_cases p : t=w
    · exact p
    · exact False.elim (e ⟨t-1,1,⟨by omega,by omega⟩,rfl,by omega⟩)
  · rintro rfl
    refine ⟨⟨h,Nat.le_refl _⟩,?_⟩
    rintro ⟨x,y,⟨_,h⟩,rfl,u⟩
    omega

theorem disabled {A : Support} (n : Nat) : ¬(A n ∧ False) := by simp

end FixedOctal.Circuit

