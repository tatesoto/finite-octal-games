import MovingAddr
import MovingCatalogue
/-! Formal marks from Appendix A. All expressions have at most 15
signed atomic summands *after* cancelling the displayed d−d terms.
N is the tower type; its formal root is Q, not the physical Q−3R. -/
namespace Moving.Addr
open Moving.Catalogue

inductive Edge where
  | D | H | G | V | C₀
deriving DecidableEq, Repr

inductive Branch where
  | origin | gate (i : Nat)
deriving DecidableEq, Repr

inductive Mark where
  | E0 (x : Edge) | O | W | Q | N | M | J | I
  | X (i : Nat) | Y (i : Nat) | L (x : Edge)
  | pM | pL (x : Edge) | pJ | pI | pX (i : Nat)
  | phase (x : Branch) | phase2 (x : Branch) | pPhase2 (x : Branch)
  | pW | WW | A | E | P | U (i : Nat) | T (i : Nat) | UV | RR | Z
  | K (i j : Nat) | B (i j : Nat) | S (j : Bool) | R (j : Bool)
deriving DecidableEq, Repr

inductive Atom where
  | E0 (x : Edge) | O | W | split | Q | M | J | I | X (i : Nat) | Y (i : Nat)
deriving DecidableEq, Repr

def ell (n : Nat) := 2*n+11
def chosen (n : Nat) (j : Bool) := if j then n-1 else n-3

def Branch.valid (n : Nat) : Branch → Prop
  | .origin => True
  | .gate i => i<n ∧ i≠1

def Mark.valid (n : Nat) : Mark → Prop
  | .X i | .pX i => i<n
  | .Y i | .U i | .T i => i<n ∧ i≠1
  | .phase x | .phase2 x | .pPhase2 x => x.valid n
  | .K i j | .B i j => Primary n i ∧ Auxiliary n j
  | _ => True

/-- Positions in this file are zero-based. -/
def Atom.position (n : Nat) : Atom → Nat
  | .E0 .C₀ => 0
  | .O => 1
  | .W => 2
  | .E0 .V => 3
  | .split => 4
  | .Q => 5
  | .M => 6
  | .E0 .D => 7
  | .E0 .H => 8
  | .E0 .G => 9
  | .J => 10
  | .I => 11
  | .X i => 12+i
  | .Y i => 12+n+(i-1)

def picker (n i : Nat) (s t : Int) :=
  if i=n-3 then 10000*((n:Int)+5)-s else
  if i=n-1 then 10000*((n:Int)+5)+2-s else t

def Atom.time (n : Nat) : Atom → Int
  | .E0 .C₀ => 2500
  | .O | .W => 10000
  | .E0 .V => 3000
  | .split => 10
  | .Q => 500
  | .M => 1100
  | .E0 .D | .E0 .H | .E0 .G => 2500
  | .J => 2000
  | .I => 2100
  | .X i => if i=1 then 5000 else picker n i 5020 (24000+10000*(i:Int))
  | .Y i => picker n i 8029 (20000+10000*(i:Int))

def Atom.phase (n : Nat) : Atom → Int
  | .E0 .C₀ => 3600
  | .O => 2400
  | .W => 1830
  | .E0 .V => 2710
  | .split => 15000
  | .Q => 16670
  | .M => 5150
  | .E0 .D => 9674
  | .E0 .H => 6650
  | .E0 .G => 7560
  | .J => 7220
  | .I => 5109
  | .X i => if i=n-3 ∨ i=n-1 then 2860 else 3100
  | .Y i => if i=n-3 ∨ i=n-1 then 2960 else 2663

def Atom.parity : Atom → Int
  | .E0 _ | .O | .split | .M | .Y _ => 1
  | _ => 0

def Atom.addr (n : Nat) (x : Atom) : Int :=
  let k := ell n
  let a := x.position n+1
  x.time n * (C k/100) + C k/100^(a+5) + x.phase n*(R k/10000) + 2*100^a + x.parity

def split (n : Nat) : Int := Atom.addr n .split

inductive Term where
  | point (x : Atom) | plus (u v : Term) | minus (u v : Term)
deriving DecidableEq, Repr

instance : Add Term := ⟨Term.plus⟩
instance : Sub Term := ⟨Term.minus⟩

def Term.eval (f : Atom → Int) : Term → Int
  | .point x => f x
  | .plus u v => u.eval f + v.eval f
  | .minus u v => u.eval f - v.eval f

def Term.size : Term → Nat
  | .point _ => 1
  | .plus u v | .minus u v => u.size+v.size

def Branch.atom : Branch → Atom
  | .origin => .O
  | .gate i => .Y i



def precursor (x : Branch) : Term := Term.point x.atom - Term.point .Q - Term.point .split
def third (x : Term) : Term := x - Term.point (.E0 .D) + Term.point .M
def onD (x : Atom) : Term := Term.point x + Term.point (.E0 .D) + Term.point .split
def tap (i : Nat) : Term := onD (.X i)
def gain : Term := Term.point .W + Term.point (.E0 .H) - Term.point .M
def raiseT : Term := gain + Term.point (.E0 .V) - Term.point .M
def P1 : Term := raiseT + Term.point .O + Term.point .split
def Kij (i j : Nat) : Term := tap i + tap j + Term.point .split

def Mark.recipe (n : Nat) : Mark → Term
  | .E0 x => Term.point (.E0 x)
  | .O => Term.point .O
  | .W => Term.point .W
  | .Q | .N => Term.point .Q
  | .M => Term.point .M
  | .J => Term.point .J
  | .I => Term.point .I
  | .X i => Term.point (.X i)
  | .Y i => Term.point (.Y i)
  | .L b => Term.point (.E0 b) - Term.point .M - Term.point .split
  | .pM => Term.point .M - Term.point .Q - Term.point .split
  | .pL b => Term.point (.E0 b) - Term.point .M - Term.point .split - Term.point .Q - Term.point .split
  | .pJ => third (Term.point .J)
  | .pI => third (Term.point .I)
  | .pX i => third (Term.point (.X i))
  | .phase x => precursor x
  | .phase2 x => third (precursor x)
  | .pPhase2 x => third (third (precursor x))
  | .pW => Term.point .W - Term.point (.E0 .V) + Term.point .M
  | .WW => gain
  | .A => raiseT
  | .E => Term.point .W + Term.point (.E0 .G) - Term.point .M
  | .P => P1
  | .U i => onD (.Y i)
  | .T i => tap i
  | .UV => onD (.E0 .V)
  | .RR => onD (.E0 .C₀)
  | .Z => Term.point (.Y 0) + Term.point .J + Term.point .split
  | .K i j => Kij i j
  | .B i j => Kij i j + P1 + Term.point .split
  | .S j => tap (chosen n j) + Term.point (.E0 .D) + Term.point .split
  | .R j => onD (.Y (chosen n j)) + onD (.E0 .V) + Term.point .split

def Mark.addr (n : Nat) (x : Mark) : Int := (x.recipe n).eval (Atom.addr n)
def Mark.time (n : Nat) (x : Mark) : Int := (x.recipe n).eval (Atom.time n)
def Mark.lowPhase (n : Nat) (x : Mark) : Int := (x.recipe n).eval (Atom.phase n)
def Mark.parity (n : Nat) (x : Mark) : Int := (x.recipe n).eval Atom.parity % 2

theorem Mark.small (n : Nat) (x : Mark) : (x.recipe n).size ≤ 15 := by
  cases x <;> exact of_decide_eq_true rfl

end Moving.Addr
