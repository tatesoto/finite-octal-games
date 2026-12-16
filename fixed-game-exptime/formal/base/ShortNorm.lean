import ShortJoin
import ShortLayout

/-! Connecting the actual table expressions to the norm bounds
    for both levels of residue separation. -/
namespace Octal.Binary.Short

theorem Norm.pull {ι τ : Type} {N : Nat} {L : Form ι} (h : Norm N L) (s : ι → τ) :
    Norm N (fun v => L (fun i => v (s i))) := by
  refine ⟨fun x y => h.add (fun i => x (s i)) (fun i => y (s i)),
    fun c x => h.mul c (fun i => x (s i)),?_⟩
  intro f B p low
  exact h.bound (fun i => f (s i)) B p (fun i => low (s i))

namespace Board

inductive Atom (P A : Type) where
  | fixed (s : Symbol)
  | prim (i : P) (y : Bool)
  | aux (i : A) (y : Bool)
deriving DecidableEq, Repr

variable {P A : Type}

def combine (v : Val) (p : P → Bool → Int) (a : A → Bool → Int) : Atom P A → Int
  | .fixed s => v s
  | .prim i b => p i b
  | .aux j b => a j b

def evalAt (v : Atom P A → Int) (m : Mark P A) : Int :=
  value (fun s => v (.fixed s)) (fun i b => v (.prim i b)) (fun j b => v (.aux j b)) m

theorem evalAt_combine (v : Val) (p : P → Bool → Int) (a : A → Bool → Int)
    (m : Mark P A) : evalAt (combine v p a) m = value v p a m := rfl

def Op.raw (q : Op) (x y : Mark P A) (v : Atom P A → Int) : Int :=
  q.run (evalAt v x) (evalAt v y) (v (.fixed .d))

theorem Op.raw_combine (q : Op) (x y : Mark P A) (v : Val)
    (p : P → Bool → Int) (a : A → Bool → Int) :
    q.raw x y (combine v p a) = q.form x y v p a := rfl

def roleCost : Role → Nat
  | .fixed _ => 1
  | _ => 0

def laneCost (k : Kind) (r : Role) : Nat :=
  match k with
  | .X | .Y => roleCost r
  | _ => roleCost r + 1 + 1

def cost : Shape → Nat
  | .L _ | .padM | .Z => 3
  | .padL _ | .E _ | .O _ => 5
  | .lane k r => laneCost k r
  | .sum b i => laneCost .T (firstInput i) + laneCost .T .aux + 1 + (if b then 2 else 0)
  | _ => 1

private theorem laneNorm (k : Kind) (r : Role) :
    Norm (laneCost k r) (laneBase k r) := by
  have x : Norm (roleCost r) (laneBase .X r) := by
    cases r with
    | fixed t => exact Norm.atom (Symbol.X t)
    | _ => exact Norm.null
  have y : Norm (roleCost r) (laneBase .Y r) := by
    cases r with
    | fixed t => exact Norm.atom (Symbol.Y t)
    | _ => exact Norm.null
  cases k with
  | X => exact x
  | Y => exact y
  | T => exact (x.plus (Norm.atom (Symbol.f .D))).plus (Norm.atom Symbol.d)
  | U => exact (y.plus (Norm.atom (Symbol.f .D))).plus (Norm.atom Symbol.d)
  | padY => exact (y.minus (Norm.atom Symbol.Q)).minus (Norm.atom Symbol.d)

private theorem coreNorm (t : Shape) : Norm (cost t) (core t) := by
  have nm := Norm.atom (Symbol.M)
  have nq := Norm.atom (Symbol.Q)
  have d := Norm.atom (Symbol.d)
  cases t with
  | Q | N => exact nq
  | M => exact nm
  | b f => exact Norm.atom (Symbol.f f)
  | J => exact Norm.atom Symbol.J
  | I => exact Norm.atom Symbol.I
  | ra => exact Norm.atom Symbol.ra
  | rb => exact Norm.atom Symbol.rb
  | rc => exact Norm.atom Symbol.rc
  | L f => exact ((Norm.atom (Symbol.f f)).minus nm).minus d
  | padM => exact (nm.minus nq).minus d
  | padL f => exact ((((Norm.atom (Symbol.f f)).minus nm).minus d).minus nq).minus d
  | lane k r => exact laneNorm k r
  | sum b i =>
    have first := ((laneNorm .T (firstInput i)).plus (laneNorm .T .aux)).plus d
    cases b with
    | false => exact first.plus Norm.null
    | true => exact first.plus ((Norm.atom Symbol.ra).plus d)
  | Z => exact ((Norm.atom (Symbol.X .final)).plus (Norm.atom (Symbol.f .A))).plus d
  | E j => exact ((laneNorm .T (.fixed (.reserve j))).plus (Norm.atom (Symbol.f .D))).plus d
  | O j => exact ((laneNorm .U (.fixed (.reserve j))).plus (Norm.atom (Symbol.f .A))).plus d

private theorem cap (t : Shape) :
    cost t + (pSlot t).isSome.toNat + (aSlot t).isSome.toNat ≤ 9 := by
  have h : (shapes.all fun s => decide
      (cost s + (pSlot s).isSome.toNat + (aSlot s).isSome.toNat ≤ 9)) = true := by decide
  exact of_decide_eq_true (List.all_eq_true.mp h t (all_shapes t))

private theorem slotNorm {I B : Type} (p : Option (I × Bool)) (g : I → Bool → B) :
    Norm ((p.map Prod.snd).isSome.toNat)
      (fun f : B → Int => score p (fun i b => f (g i b))) := by
  cases p with
  | none => exact Norm.null
  | some a => exact Norm.atom (g a.1 a.2)

theorem markNorm (m : Mark P A) (h : legal m) : Norm 9 (fun v => evalAt v m) := by
  have p := slotNorm m.primary (@Atom.prim P A)
  have a := slotNorm m.auxiliary (@Atom.aux P A)
  rw [h.1] at p
  rw [h.2] at a
  exact ((((coreNorm m.tag).pull (@Atom.fixed P A)).plus p).plus a).inc (cap m.tag)

theorem requestNorm (q : Op) {x y : Mark P A} (hx : legal x) (hy : legal y) :
    Norm 19 (q.raw x y) := by
  have p := markNorm x hx
  have a := markNorm y hy
  have d := Norm.atom (Atom.fixed (P:=P) (A:=A) .d)
  cases q with
  | base => exact p.inc (by decide)
  | pair => exact (p.plus a).plus d
  | partner => exact (p.minus a).minus d

def Claim.raw (c : Claim P A) := c.q.raw c.x c.y
theorem Claim.norm (c : Claim P A) : Norm 19 c.raw := requestNorm c.q c.hx c.hy

end Board
end Octal.Binary.Short
