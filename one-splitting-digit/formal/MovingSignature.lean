import MovingMarkBounds

/-! Exact separation of all marks without depending on a finite table.
One additive signature recovers the shape, a second the total of gate
indices, and a third its even part. The signed signature is not the
physical phase: it is just a witness to formal inequality. -/
namespace Moving.Addr
open Moving.Catalogue
variable {n i j : Nat} {x y : Term} {v w : Mark}

def tag : Atom → Int
  | .E0 .C₀ => -42
  | .O => -20
  | .W => 35
  | .E0 .V => 12
  | .split => -2
  | .Q => 30
  | .M => -2
  | .E0 .D => 15
  | .E0 .H => -51
  | .E0 .G => 32
  | .J => -11
  | .I => 24
  | .X _ => -32
  | .Y _ => -18

def num : Atom → Int
  | .X i | .Y i => i
  | _ => 0

def evenNum : Atom → Int
  | .X i => if i%2=0 then i else 0
  | _ => 0

def readTag (n a b : Nat) : Nat → Mark
  | 1 => .pPhase2 .origin
  | 3 => .pPhase2 (.gate a)
  | 8 => .pL .H
  | 17 => .pL .C₀
  | 18 => .phase2 .origin
  | 19 => .B (a-b) b
  | 20 => .phase2 (.gate a)
  | 32 => .E0 .H
  | 34 => .pX a
  | 35 => .phase .origin
  | 36 => .L .H
  | 37 => .phase (.gate a)
  | 41 => .E0 .C₀
  | 43 => .K (a-b) b
  | 45 => .L .C₀
  | 51 => .X a
  | 52 => .Z
  | 53 => .pM
  | 54 => .RR
  | 55 => .pJ
  | 61 => .P
  | 63 => .O
  | 64 => .T a
  | 65 => .Y a
  | 69 => .WW
  | 71 => .pL .V
  | 72 => .J
  | 74 => .pL .D
  | 77 => .S (decide (a=n-1))
  | 78 => .U a
  | 81 => .M
  | 83 => .A
  | 90 => .pI
  | 91 => .pL .G
  | 95 => .E0 .V
  | 98 => .E0 .D
  | 99 => .L .V
  | 101 => .R (decide (a=n-1))
  | 102 => .L .D
  | 104 => .pW
  | 107 => .I
  | 108 => .UV
  | 113 => .Q
  | 115 => .E0 .G
  | 118 => .W
  | 119 => .L .G
  | 152 => .E
  | _ => .Q

def recover (n : Nat) (f : (Atom → Int) → Int) :=
  readTag n (f num).toNat (f evenNum).toNat (83+f tag).toNat

def regular : Mark → Mark
  | .N => .Q
  | z => z

theorem recover_mark (hn : 15≤n) (z : Mark) (hz : z.valid n) :
    recover n (fun f => (z.recipe n).eval f) = regular z := by
  cases z <;> try rfl
  case E0 e => cases e <;> rfl
  case pL e => cases e <;> rfl
  case L e => cases e <;> rfl
  case phase b => cases b <;> rfl
  case phase2 b => cases b <;> rfl
  case pPhase2 b => cases b <;> rfl
  case S z =>
    change Mark.S (decide (chosen n z=n-1))=.S z
    cases z <;> simp [chosen,show n-3≠n-1 by omega]
  case R z =>
    change Mark.R (decide (chosen n z=n-1))=.R z
    cases z <;> simp [chosen,show n-3≠n-1 by omega]
  case K i j =>
    change Primary n i ∧ Auxiliary n j at hz
    unfold Primary Auxiliary at hz
    have h : evenNum (.X i)=0 := by simp only [evenNum];split <;> omega
    have g : evenNum (.X j)=j := by simp only [evenNum];split <;> omega
    simp only [recover,Mark.recipe,Kij,tap,onD,Term.eval,Term.add_val,h,g]
    simp [num,evenNum]
    change Mark.K (((i:Int)+j).toNat-j) j=.K i j
    congr 1;omega
  case B i j =>
    change Primary n i ∧ Auxiliary n j at hz
    unfold Primary Auxiliary at hz
    have h : evenNum (.X i)=0 := by simp only [evenNum];split <;> omega
    have g : evenNum (.X j)=j := by simp only [evenNum];split <;> omega
    simp only [recover,Mark.recipe,Kij,tap,onD,Term.eval,Term.add_val,h,g]
    rw [show P1.eval num=0 from rfl,show P1.eval evenNum=0 from rfl]
    simp [num,evenNum]
    change Mark.B (((i:Int)+j).toNat-j) j=.B i j
    congr 1;omega

theorem regular_eq (z : Mark) (hn : z≠.N) : regular z=z := by
  cases z <;> first | rfl | contradiction

theorem Term.same_eval (hn : 15≤n) (hx : x.valid n) (hy : y.valid n)
    (he : coords n x = coords n y) (f : Atom → Int) : x.eval f = y.eval f := by
  rw [←Term.dot_eval hn hx,←Term.dot_eval hn hy,he]

theorem Mark.inject (hn : 15≤n) (v w : Mark) (hv : v.valid n) (hw : w.valid n)
    (h : coords n (v.recipe n) = coords n (w.recipe n)) : regular v=regular w := by
  have he := funext (Term.same_eval hn (v.good hn hv) (w.good hn hw) h)
  rw [←recover_mark hn v hv,←recover_mark hn w hw,he]

theorem Term.column (hn : 15≤n) (hx : x.valid n) (hy : y.valid n)
    (xs : x.size≤31) (ys : y.size≤31) :
    x.eval (Atom.addr n) % R (ell n)=y.eval (Atom.addr n) % R (ell n) ↔
    coords n x=coords n y := by
  obtain ⟨a,b⟩ := Term.coords_bound hn hx
  obtain ⟨c,d⟩ := Term.coords_bound hn hy
  have h := (board n).small_columns (v:=coords n x) (w:=coords n y)
      (by omega) (by omega) (a.trans c.symm)
  rwa [a,Term.value_eq hn hx,Term.value_eq hn hy] at h

theorem Mark.column (hn : 15≤n) (v w : Mark) (hv : v.valid n) (hw : w.valid n)
    (vn : v≠.N) (wn : w≠.N) :
    v.addr n % Moving.Addr.R (ell n) = w.addr n % Moving.Addr.R (ell n) ↔ v=w := by
  constructor
  · intro he
    have h := Term.column hn (v.good hn hv) (w.good hn hw)
      (Nat.le_trans (v.small n) (by decide)) (Nat.le_trans (w.small n) (by decide))
    have hh := Mark.inject hn v w hv hw (h.mp he)
    rwa [regular_eq v vn,regular_eq w wn] at hh
  · rintro rfl;rfl

theorem Mark.distinct (hn : 15≤n) (v w : Mark) (hv : v.valid n) (hw : w.valid n)
    (vn : v≠.N) (wn : w≠.N) (hvw : v≠w) (j : Int) :
    100*Moving.Addr.R (ell n)<v.addr n-w.addr n-j*C (ell n) ∨
    v.addr n-w.addr n-j*C (ell n)< -(100*Moving.Addr.R (ell n)) := by
  have hx := v.good hn hv
  have hy := w.good hn hw
  have hh : coords n (v.recipe n) ≠ coords n (w.recipe n) := by
    intro he
    have t := Mark.inject hn v w hv hw he
    rw [regular_eq v vn,regular_eq w wn] at t
    exact hvw t
  obtain ⟨a,b⟩ := Term.coords_bound hn hx
  obtain ⟨c,d⟩ := Term.coords_bound hn hy
  have xs := v.small n
  have ys := w.small n
  have h := (board n).separation (v:=coords n (v.recipe n)) (w:=coords n (w.recipe n))
      (by omega) (by omega) (a.trans c.symm) hh j
  rw [a,Term.value_eq hn hx,Term.value_eq hn hy] at h
  exact h


end Moving.Addr
