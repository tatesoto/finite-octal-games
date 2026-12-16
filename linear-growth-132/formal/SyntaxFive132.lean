import Five132
/-! Explicit object syntax. Terms use only variables, 0, 1 and addition.
The positive formulas use only equality, a same-game three-heap losing atom,
conjunction and existential quantification. Variables are typed by their
context. Extending by Option binds the new variable none. -/
namespace Linear132.Arithmetic
set_option maxHeartbeats 5000000
set_option maxRecDepth 30000

inductive Term (α : Type) where
  | zero
  | one
  | var (i : α)
  | plus (x y : Term α)

variable {α β : Type}

def push (e : α → Nat) (v : Nat) : Option α → Nat
  | none => v
  | some i => e i

namespace Term

def eval (e : α → Nat) : Term α → Nat
  | .zero => 0
  | .one => 1
  | .var i => e i
  | .plus a b => eval e a+eval e b

def up : Term α → Term (Option α)
  | .zero => .zero
  | .one => .one
  | .var i => .var (some i)
  | .plus a b => .plus a.up b.up

def v : Term (Option α) := .var none

def num : Nat → Term α
  | 0 => .zero
  | n+1 => .plus (num n) .one

theorem access (e : α → Nat) (v : Nat) (x : Term α) :
    eval (push e v) x.up=eval e x := by
  induction x with
  | plus a b ha hb => simp only [up,eval,ha,hb]
  | _ => rfl

theorem here (e : α → Nat) (a : Nat) : eval (push e a) v=a := rfl

theorem number (e : α → Nat) (n : Nat) : eval e (num n)=n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [num,eval,ih]; rfl

instance : Add (Term α) := ⟨Term.plus⟩
instance : OfNat (Term α) 0 := ⟨Term.zero⟩
instance : OfNat (Term α) 1 := ⟨Term.one⟩

theorem plus_eval (e : α → Nat) (x y : Term α) : eval e (x+y)=eval e x+eval e y := rfl

end Term

inductive Form : Type → Type 1 where
  | eq {α : Type} (x y : Term α) : Form α
  | atom {α : Type} (k a b c : Term α) : Form α
  | both {α : Type} (f g : Form α) : Form α
  | ex {α : Type} (body : Form (Option α)) : Form α

namespace Form
open Term

def holds : {α : Type} → Form α → (α → Nat) → Prop
  | _,.eq x y,e => eval e x=eval e y
  | _,.atom k a b c,e => T (eval e k) (eval e a) (eval e b) (eval e c)
  | _,.both f g,e => holds f e ∧ holds g e
  | _,.ex f,e => ∃u, holds f (push e u)

def le (x y : Term α) : Form α :=
  .ex (.eq (x.up+v) y.up)

theorem le_ok (x y : Term α) (e : α → Nat) : (le x y).holds e ↔ eval e x≤eval e y := by
  simp only [le,holds,plus_eval,access,here]
  constructor
  · rintro ⟨u,v⟩; omega
  · intro h; exact ⟨eval e y-eval e x,by omega⟩

def div (k a : Term α) : Form α :=
  .ex (.both (.eq (v+1) (a.up+a.up)) (.atom k.up v (v+1) 0))

theorem div_ok (k a : Term α) (e : α → Nat) :
    (div k a).holds e ↔ Div (eval e k) (eval e a) := by
  simp only [div,holds,plus_eval,access,here]
  rfl

def pow (a : Term α) : Form α :=
  .ex (.both (.eq a.up (v+(1+1))) (.atom 1 v (v+1) (v+v+(1+1))))

theorem pow_ok (a : Term α) (e : α → Nat) :
    (pow a).holds e ↔ Pow (eval e a) := by
  simp only [pow,holds,plus_eval,access,here]
  rfl



def cap (b q : Term α) : Form α :=
  .ex (.ex (
    let k := (v (α:=α)).up
    let a := v (α:=Option α)
    .both (.eq b.up.up (k+1)) <|
    .both (pow q.up.up) <|
    .both (.eq q.up.up (a+k+k+k+1)) (.atom k a (a+k) (a+a+k+k))))

theorem cap_ok (b q : Term α) (e : α → Nat) :
    (cap b q).holds e ↔ Cap (eval e b) (eval e q) := by
  simp only [cap,holds,pow_ok,plus_eval,access,here]
  rfl

def twice (x : Term α) := x+x
def four (x : Term α) := twice (twice x)

theorem twice_ok (x : Term α) (e : α → Nat) : eval e (twice x)=2*eval e x := by
  rw [twice,plus_eval]; omega

theorem four_ok (x : Term α) (e : α → Nat) : eval e (four x)=4*eval e x := by
  rw [four,twice_ok,twice_ok]; omega

def order (x y u w : Term α) : Form α :=
  .both (le x u) <|
  .both (le y u) <|
  .both (.eq (u+w) (x+y)) (.atom u x y (u+u))

theorem order_ok (x y u w : Term α) (e : α → Nat) :
    (order x y u w).holds e ↔ Order (eval e x) (eval e y) (eval e u) (eval e w) := by
  simp only [order,holds,le_ok,plus_eval]
  rfl

def ordered (x y z : Term α) : Form α :=
  .ex <| .ex <|
    let b := (v (α:=α)).up
    let q := v (α:=Option α)
    let u := x.up.up
    let w := y.up.up
    let Z := z.up.up
    .both (cap b q) <|
    .both (le b u) <|
    .both (le u (twice b)) <|
    .both (le Z (four q)) <|
    .both (div (four u) (four Z)) (div (four u+1) (four Z+w))

theorem ordered_ok (x y z : Term α) (e : α → Nat) :
    (ordered x y z).holds e ↔ Ordered (eval e x) (eval e y) (eval e z) := by
  simp only [ordered,holds,cap_ok,le_ok,div_ok,plus_eval,twice_ok,four_ok,access,here]
  rfl

def chosen (x y z : Term α) : Form α :=
  .ex <| .ex <|
    let i := (v (α:=α)).up
    let j := v (α:=Option α)
    .both (order x.up.up y.up.up i j) (ordered i j z.up.up)

theorem chosen_ok (x y z : Term α) (e : α → Nat) :
    (chosen x y z).holds e ↔ Chosen (eval e x) (eval e y) (eval e z) := by
  simp only [chosen,holds,order_ok,ordered_ok,access,here]
  rfl

def mul (x y z : Term α) : Form α :=
  chosen (twice x+1) (twice y+(1+1)) (four z+four x+twice y+(1+1))

theorem mul_ok (x y z : Term α) (e : α → Nat) :
    (mul x y z).holds e ↔ eval e z=eval e x*eval e y := by
  rw [mul,chosen_ok,←five_iff]
  simp only [plus_eval,twice_ok,four_ok]
  rfl

end Form
end Linear132.Arithmetic
