import SyntaxFive132
/-! A structural translation of finite systems of polynomial equations over N.
The mathematical consequence outside Lean uses the negative solution of H10.
No number-theoretic undecidability theorem is assumed or used below. -/
namespace Linear132.Arithmetic
set_option maxHeartbeats 5000000
set_option maxRecDepth 30000

inductive Poly (α : Type) where
  | num (n : Nat)
  | var (i : α)
  | plus (a b : Poly α)
  | times (a b : Poly α)

variable {α β : Type}

def Form.atoms : {α : Type} → Form α → Nat
  | _, .eq _ _ => 0
  | _, .atom _ _ _ _ => 1
  | _, .both f g => f.atoms+g.atoms
  | _, .ex f => f.atoms

theorem Form.ordered_atoms (x y z : Term α) : (Form.ordered x y z).atoms=4 := rfl

theorem Form.mul_atoms (x y z : Term α) : (Form.mul x y z).atoms=5 := rfl

namespace Poly
open Form

def value (e : α → Nat) : Poly α → Nat
  | .num n => n
  | .var i => e i
  | .plus a b => value e a+value e b
  | .times a b => value e a*value e b

def mults : Poly α → Nat
  | .num _ => 0
  | .var _ => 0
  | .plus a b => a.mults+b.mults
  | .times a b => a.mults+b.mults+1

def graph : Poly α → {β : Type} → (α → Term β) → Term β → Form β
  | .num n,_,_,x => .eq x (Term.num n)
  | .var i,_,r,x => .eq x (r i)
  | .plus a b,β,r,x =>
    let s := fun i => (r i).up.up
    let u := (Term.v (α:=β)).up
    let v := Term.v (α:=Option β)
    .ex (.ex (.both (a.graph s u) (.both (b.graph s v) (.eq x.up.up (u+v)))))
  | .times a b,β,r,x =>
    let s := fun i => (r i).up.up
    let u := (Term.v (α:=β)).up
    let v := Term.v (α:=Option β)
    .ex (.ex (.both (a.graph s u) (.both (b.graph s v) (Form.mul u v x.up.up))))

theorem graph_ok (f : Poly α) (r : α → Term β) (x : Term β) (e : β → Nat) :
    (f.graph r x).holds e ↔ Term.eval e x=value (fun i => Term.eval e (r i)) f := by
  induction f generalizing β with
  | num n => rw [graph,holds,Term.number,value]
  | var i => rfl
  | plus a b ha hb =>
    simp only [graph,holds,ha,hb,Term.plus_eval,Term.access,Term.here,value]
    constructor
    · rintro ⟨u,v,rfl,rfl,w⟩; exact w
    · intro w; exact ⟨_,_,rfl,rfl,w⟩
  | times a b ha hb =>
    simp only [graph,holds,ha,hb,mul_ok,Term.access,Term.here,value]
    constructor
    · rintro ⟨u,v,rfl,rfl,w⟩; exact w
    · intro w; exact ⟨_,_,rfl,rfl,w⟩

theorem graph_atoms (f : Poly α) (r : α → Term β) (x : Term β) :
    (f.graph r x).atoms=5*f.mults := by
  induction f generalizing β with
  | num n => rfl
  | var i => rfl
  | plus a b ha hb =>
    simp only [graph,Form.atoms,ha,hb,mults]; omega
  | times a b ha hb =>
    simp only [graph,Form.atoms,ha,hb,mul_atoms,mults]; omega

def equation (f g : Poly α) : Form α :=
  let r := fun i => (Term.var i).up
  .ex (.both (f.graph r Term.v) (g.graph r Term.v))

theorem equation_ok (f g : Poly α) (e : α → Nat) :
    (equation f g).holds e ↔ value e f=value e g := by
  simp only [equation,holds,graph_ok,Term.access,Term.here,Term.eval]
  constructor
  · rintro ⟨v,h1,h2⟩; exact h1.symm.trans h2
  · intro h; exact ⟨_,rfl,h⟩

theorem equation_atoms (f g : Poly α) :
    (equation f g).atoms=5*(f.mults+g.mults) := by
  simp only [equation,Form.atoms,graph_atoms]; omega

def translate : List (Poly α × Poly α) → Form α
  | [] => .eq 0 0
  | (f,g)::rest => .both (equation f g) (translate rest)

theorem translate_ok (S : List (Poly α × Poly α)) (e : α → Nat) :
    (translate S).holds e ↔ ∀q∈S, value e q.1=value e q.2 := by
  induction S with
  | nil => simp [translate,holds]
  | cons q rest ih =>
    obtain ⟨f,g⟩ := q
    simp only [translate,holds,equation_ok,ih,List.forall_mem_cons]

theorem translate_atoms (S : List (Poly α × Poly α)) :
    (translate S).atoms=5*(S.map (fun q => q.1.mults+q.2.mults)).sum := by
  induction S with
  | nil => rfl
  | cons q rest ih =>
    obtain ⟨f,g⟩ := q
    simp only [translate,Form.atoms,equation_atoms,ih,List.map_cons,List.sum_cons]
    omega

theorem polynomial_reduction {n : Nat} (S : List (Poly (Fin n) × Poly (Fin n))) :
    (∃ e : Fin n → Nat, ∀q∈S, value e q.1=value e q.2) ↔
    ∃ e : Fin n → Nat, (translate S).holds e := by
  constructor
  · rintro ⟨e,v⟩; exact ⟨e,(translate_ok S e).mpr v⟩
  · rintro ⟨e,v⟩; exact ⟨e,(translate_ok S e).mp v⟩

end Poly
end Linear132.Arithmetic
