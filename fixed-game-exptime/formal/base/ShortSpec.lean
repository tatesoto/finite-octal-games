import SmallBoard

/-! Data of the fixed-game physical interface. Each colour is a valuation
on the independent primitive symbols. None of the tests need injectivity of
a chosen valuation: an equality of forms survives *every* valuation. -/
namespace Octal.Binary.Short.Board

variable {P A : Type}

/-- The anonymous indices in each role are identified. Static indices
    include the master, last primary, and both reserves. -/
structure Tint where
  fixed : Val
  prim : Bool → Int
  aux : Bool → Int

def blend (g : Bool → Int) (s : Option Bool) : Int :=
  match s with
  | none => 0
  | some b => g b

def paint (c : Tint) (t : Shape) : Int :=
  core t c.fixed + blend c.prim (pSlot t) + blend c.aux (aSlot t)

private theorem score_const {X : Type} (f : Bool → Int) (s : Option (X × Bool)) :
    score s (fun _ => f) = blend f (s.map Prod.snd) := by
  cases s <;> rfl

theorem paint_value (c : Tint) (x : Mark P A) (h : legal x) :
    value c.fixed (fun _ => c.prim) (fun _ => c.aux) x = paint c x.tag := by
  unfold value paint
  rw [score_const, score_const, h.1, h.2]

def piData : Val
  | .d | .M | .f _ | .Y _ => 1
  | _ => 0

def halfPi : Bool → Int | false => 0 | true => 1

def par : Tint := ⟨piData,halfPi,halfPi⟩

def uData : Val
  | .d => 15000
  | .Q => 17120
  | .M => 5217
  | .f .A => 7554
  | .f .D => 9674
  | .f .P => 2228
  | .f .H => 7120
  | .f .G | .J => 7337
  | .I => 5109
  | .ra => 0
  | .rb => 16902
  | .rc => 19891
  | .X (.reserve _) => 2663
  | .Y (.reserve _) => 2880
  | .X _ => 2880
  | .Y _ => 2663

def halfU : Bool → Int | false => 2880 | true => 2663

def phase : Tint := ⟨uData,halfU,halfU⟩

/-- The nominal times with the earliest possible index in each role
    (n₀=11 for the final index and the reserves). -/
def tData : Val
  | .d => 10
  | .Q => 500
  | .M => 1010
  | .f .A | .f .P => 2037
  | .f _ => 2023
  | .J | .I => 1500
  | .ra | .rb | .rc => 2500
  | .X .master => 8000
  | .Y .master => 4000
  | .X .final => 113000
  | .Y .final => 110000
  | .X (.reserve b) => 150000 + 2*(b.toNat : Int) - 4066
  | .Y (.reserve b) => 150000 + 2*(b.toNat : Int) - 4079

def regularT (i : Int) : Bool → Int
  | false => 23000+10000*i
  | true => 20000+10000*i

def start : Tint := ⟨tData,regularT 0,regularT 2⟩

/-- A numerical probe. The ordinals here are only for a convenient
    valuation, not the actual primitive positions in a large layout. -/
def keyNo : Key → Nat
  | .master => 0
  | .final => 1
  | .reserve false => 2
  | .reserve true => 3

def symNo : Symbol → Nat
  | .d => 1
  | .Q => 2
  | .M => 3
  | .f .A => 4
  | .f .D => 5
  | .f .P => 6
  | .f .H => 7
  | .f .G => 8
  | .J => 9
  | .I => 10
  | .ra => 11
  | .rb => 12
  | .rc => 13
  | .X k => 14 + keyNo k
  | .Y k => 20 + keyNo k

def power (s : Nat) : Int := ((128^s : Nat) : Int)

def probe : Tint :=
  ⟨fun s => power (symNo s),fun y => power (18+6*y.toNat),
    fun y => power (19+6*y.toNat)⟩

inductive Op where | base | pair | partner
deriving Repr, DecidableEq

def Op.run (q : Op) (x y d : Int) : Int :=
  match q with
  | .base => x
  | .pair => x+y+d
  | .partner => x-y-d

def Op.point (q : Op) (c : Tint) (x y : Shape) : Int :=
  q.run (paint c x) (paint c y) (c.fixed .d)

def Op.form (q : Op) (x y : Mark P A) (v : Val)
    (p : P → Bool → Int) (a : A → Bool → Int) : Int :=
  q.run (value v p a x) (value v p a y) (v .d)

theorem Op.point_eq {x y : Mark P A} (hx : legal x) (hy : legal y) (q : Op) (c : Tint) :
    q.form x y c.fixed (fun _ => c.prim) (fun _ => c.aux) = q.point c x.tag y.tag := by
  simp only [Op.form,Op.point,paint_value c x hx,paint_value c y hy]

/-- Projection onto candidate labels; these test *both* possible
    labels in every variable rail before any gates are chosen. -/
def principal : Role → Bool
  | .prim | .fixed .master | .fixed .final => true
  | _ => false

def reserved : Role → Bool
  | .fixed (.reserve _) => true
  | _ => false

def master : Role → Bool
  | .fixed .master => true
  | _ => false

def labels : Shape → List Nat
  | .Q | .M => [5]
  | .b .A => [11]
  | .b .D => [9]
  | .b .P | .ra | .rb => [12]
  | .rc => [13]
  | .b .H | .b .G | .J | .I => [8]
  | .lane .X _ | .lane .Y _ => [8,11]
  | .lane .U _ => [8]
  | .lane .T r => if principal r then [8] else [11]
  | .sum false _ => [14]
  | .sum true _ => [8]
  | .E b | .O b => [16+b.toNat]
  | _ => [4]

def single : Shape → Bool
  | .Q | .N | .M | .b _ | .J | .I | .ra | .rb | .rc | .L _ | .padM | .padL _ => true
  | _ => false

def dormant : Shape → Bool
  | .E _ | .O _ => true
  | _ => false

def eta : Shape → Nat
  | .N => 2
  | _ => 0

def towerAdjustment : Shape → Int
  | .N => 200
  | _ => 0

def tooLate (x y : Shape) : Bool :=
  single x && decide (paint start x + towerAdjustment y < paint start y + 10)

def wire : Shape → Shape → Bool
  | .lane .U s, .lane .X t => (master s && master t) ||
      (!master s && !reserved s && !master t)
  | .lane .T s, .lane .Y t => principal s && !master t
  | .sum true _, .lane .Y t => !master t
  | .E false,.O true | .O false,.E true => true
  | _,_ => false

/-- Named high-value donors in the order of the labels that must be
    supplied.  Empty rows need no witness or use the direct tower move. -/
def donors : Shape → List Shape
  | .b .A => [.N,.L .D,.padL .A,.Q,.b .D,.b .H,.J]
  | .b .D => [.N,.L .A,.padL .D,.Q,.J]
  | .b .P => [.N,.L .H,.padL .P,.Q,.J,.b .H,.b .D,.b .G]
  | .J | .I => [.L .A,.N,.Q,.padM]
  | .b .H => [.N,.L .A,.padL .H,.Q]
  | .b .G => [.N,.L .A,.padL .G,.Q]
  | .M => [.padL .A]
  | .lane .X _ => [.L .A,.N,.Q,.padM,.b .A,.b .H]
  | .lane .T t => if principal t then [.L .A,.N,.Q,.padM]
      else [.L .A,.N,.Q,.padM,.b .H,.b .A,.lane .X (.fixed .master)]
  | .lane .Y _ => [.M,.L .A,.padM,.L .D,.b .H,.b .A]
  | .lane .U _ => [.M,.Q,.N,.L .P]
  | .ra | .rb => [.Q,.M,.L .A,.N,.b .G,.b .D,.b .H,.b .A]
  | .rc => [.Q,.M,.L .A,.N,.b .G,.b .D,.b .H,.b .A,.b .P]
  | .E _ => [.L .A,.N,.Q,.padL .D,.b .H,.J,.lane .U (.fixed .master),
      .b .A,.b .P,.rb,.rc,.ra]
  | .O _ => [.M,.Q,.N,.L .P,.b .D,.b .H,.J,.lane .X (.fixed .master),
      .rb,.rc,.ra,.b .P]
  | .sum false _ => [.M,.Q,.N,.L .P,.b .D,.b .H,.b .A,.lane .X (.fixed .master),.ra,.rc]
  | .sum true _ => [.L .A,.N,.Q,.padM]
  | _ => []

def demandHigh (x : Shape) : List Nat :=
  match x with
  | .Q => []
  | .lane .X _ | .lane .Y _ => [4,5,6,7,9,10]
  | .E _ | .O _ => List.range' 4 12
  | _ => List.range' 4 ((labels x).headD 0 - 4)

def donorValue : Shape → Nat
  | .lane .X (.fixed .master) => 11
  | t => (labels t).headD 0

def witness (x : Shape) := (donors x).zip (demandHigh x)

def ready : Shape → Bool
  | .lane .X (.fixed .master) | .lane .U (.fixed .master) => true
  | t => single t

def readyCheck (x : Shape) : Bool :=
  (donors x).length == (demandHigh x).length &&
  (witness x).all fun (y,s) => ready y &&
    decide (paint start x > paint start y + 10) &&
    (donorValue y) / 4 == s / 4

theorem ready_ok (x : Shape) : readyCheck x = true := by
  have h : shapes.all readyCheck = true := by decide +kernel
  exact List.all_eq_true.mp h x (all_shapes x)

end Octal.Binary.Short.Board
