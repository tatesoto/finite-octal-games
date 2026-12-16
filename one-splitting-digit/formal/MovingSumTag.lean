import MovingWireUnique

/-! Ordered high-high contacts. Weights on the 12 primitives and on
the two index kinds give 46 shapes. With the split assigned weight
zero the weights of the children simply add. The reciprocal bitset
certifies all possible summands for each target, including repeats. -/
namespace Moving.Addr.SumTag
open Moving.Catalogue
variable {n : Nat} {x y z : Mark}

def weight : Atom → Int
  | .E0 .C₀ => 188
  | .O => 361
  | .W => 389
  | .E0 .V => 518
  | .split => 0
  | .Q => 15
  | .M => 148
  | .E0 .D => 194
  | .E0 .H => 393
  | .E0 .G => 500
  | .J => 320
  | .I => 311
  | .X _ => 262
  | .Y _ => 645

def code (n : Nat) (z : Mark) := evalMark n z weight
def key (n : Nat) (z : Mark) := (code n z).toNat

def direct : Nat := 0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000020000000000001000000000000000000800000000000000000000000200000010000000000000004200440000000000100000000000400004000100000000001000000000000000220400402090402000100801000000402404020004001000004100000000010002000000000000000000000410082088000
def reverse : Nat := 0x44104020800000000000000000000100020000000002080000200080010080900800000200402000100824100800811000000000000000200000000002000080000800000000002000000000008801080000000000000020000001000000000000000000000000400000000000000000200000000000010000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001

def Shape (z : Mark) : Nat → Prop
  | 15 => z=.Q ∨ z=.N
  | 19 => z=.pW
  | 25 => z=.pL .C₀
  | 31 => z=.pL .D
  | 40 => z=.L .C₀
  | 46 => z=.L .D
  | 133 => z=.pM
  | 148 => z=.M
  | 188 => z=.E0 .C₀
  | 194 => z=.E0 .D
  | 216 => ∃ i, z=.pX i
  | 230 => z=.pL .H
  | 245 => z=.L .H
  | 254 => z=.pPhase2 .origin
  | 262 => ∃ i, z=.X i
  | 265 => z=.pI
  | 274 => z=.pJ
  | 300 => z=.phase2 .origin
  | 311 => z=.I
  | 320 => z=.J
  | 337 => z=.pL .G
  | 346 => z=.phase .origin
  | 352 => z=.L .G
  | 355 => z=.pL .V
  | 361 => z=.O
  | 370 => z=.L .V
  | 382 => z=.RR
  | 389 => z=.W
  | 393 => z=.E0 .H
  | 456 => ∃ i, z=.T i
  | 500 => z=.E0 .G
  | 518 => z=.E0 .V
  | 538 => ∃ i, z=.pPhase2 (.gate i)
  | 584 => ∃ i, z=.phase2 (.gate i)
  | 630 => ∃ i, z=.phase (.gate i)
  | 634 => z=.WW
  | 645 => ∃ i, z=.Y i
  | 650 => ∃ j, z=.S j
  | 712 => z=.UV
  | 741 => z=.E
  | 839 => ∃ i, z=.U i
  | 912 => ∃ i j, z=.K i j
  | 965 => z=.Z
  | 1004 => z=.A
  | 1365 => z=.P
  | 1551 => ∃ j, z=.R j
  | 2277 => ∃ i j, z=.B i j
  | _ => False

def Legal (k : Int) := 0≤k ∧ k≤2277 ∧
    direct.testBit k.toNat=true ∧ reverse.testBit (2277-k.toNat)=true

instance (k : Int) : Decidable (Legal k) := by unfold Legal;infer_instance

theorem certified {k : Int} (e : code n z=k) (a : Legal k) (b : Shape z k.toNat) :
    Legal (code n z) ∧ Shape z (key n z) := by
  unfold key; rw [e];exact ⟨a,b⟩

set_option maxHeartbeats 800000 in
theorem member (n : Nat) (v : Mark) : Legal (code n v) ∧ Shape v (key n v) := by
  cases v
  case N => exact certified (k:=15) rfl (by decide +kernel) (.inr rfl)
  case O => exact certified (k:=361) rfl (by decide +kernel) rfl
  case W => exact certified (k:=389) rfl (by decide +kernel) rfl
  case Q => exact certified (k:=15) rfl (by decide +kernel) (.inl rfl)
  case M => exact certified (k:=148) rfl (by decide +kernel) rfl
  case J => exact certified (k:=320) rfl (by decide +kernel) rfl
  case I => exact certified (k:=311) rfl (by decide +kernel) rfl
  case X i => exact certified (k:=262) rfl (by decide +kernel) ⟨i,rfl⟩
  case Y i => exact certified (k:=645) rfl (by decide +kernel) ⟨i,rfl⟩
  case pM => exact certified (k:=133) rfl (by decide +kernel) rfl
  case pJ => exact certified (k:=274) rfl (by decide +kernel) rfl
  case pI => exact certified (k:=265) rfl (by decide +kernel) rfl
  case pX i => exact certified (k:=216) rfl (by decide +kernel) ⟨i,rfl⟩
  case pW => exact certified (k:=19) rfl (by decide +kernel) rfl
  case WW => exact certified (k:=634) rfl (by decide +kernel) rfl
  case A => exact certified (k:=1004) rfl (by decide +kernel) rfl
  case E => exact certified (k:=741) rfl (by decide +kernel) rfl
  case P => exact certified (k:=1365) rfl (by decide +kernel) rfl
  case U i => exact certified (k:=839) rfl (by decide +kernel) ⟨i,rfl⟩
  case T i => exact certified (k:=456) rfl (by decide +kernel) ⟨i,rfl⟩
  case UV => exact certified (k:=712) rfl (by decide +kernel) rfl
  case RR => exact certified (k:=382) rfl (by decide +kernel) rfl
  case Z => exact certified (k:=965) rfl (by decide +kernel) rfl
  case K i j => exact certified (k:=912) rfl (by decide +kernel) ⟨i,j,rfl⟩
  case B i j => exact certified (k:=2277) rfl (by decide +kernel) ⟨i,j,rfl⟩
  case S z => exact certified (k:=650) rfl (by decide +kernel) ⟨z,rfl⟩
  case R z => exact certified (k:=1551) rfl (by decide +kernel) ⟨z,rfl⟩
  case E0 b =>
    cases b with
    | C₀ => exact certified (k:=188) rfl (by decide +kernel) rfl
    | V => exact certified (k:=518) rfl (by decide +kernel) rfl
    | D => exact certified (k:=194) rfl (by decide +kernel) rfl
    | H => exact certified (k:=393) rfl (by decide +kernel) rfl
    | G => exact certified (k:=500) rfl (by decide +kernel) rfl
  case L b =>
    cases b with
    | C₀ => exact certified (k:=40) rfl (by decide +kernel) rfl
    | V => exact certified (k:=370) rfl (by decide +kernel) rfl
    | D => exact certified (k:=46) rfl (by decide +kernel) rfl
    | H => exact certified (k:=245) rfl (by decide +kernel) rfl
    | G => exact certified (k:=352) rfl (by decide +kernel) rfl
  case pL b =>
    cases b with
    | C₀ => exact certified (k:=25) rfl (by decide +kernel) rfl
    | V => exact certified (k:=355) rfl (by decide +kernel) rfl
    | D => exact certified (k:=31) rfl (by decide +kernel) rfl
    | H => exact certified (k:=230) rfl (by decide +kernel) rfl
    | G => exact certified (k:=337) rfl (by decide +kernel) rfl
  case phase b =>
    cases b with
    | origin => exact certified (k:=346) rfl (by decide +kernel) rfl
    | gate i => exact certified (k:=630) rfl (by decide +kernel) ⟨i,rfl⟩
  case phase2 b =>
    cases b with
    | origin => exact certified (k:=300) rfl (by decide +kernel) rfl
    | gate i => exact certified (k:=584) rfl (by decide +kernel) ⟨i,rfl⟩
  case pPhase2 b =>
    cases b with
    | origin => exact certified (k:=254) rfl (by decide +kernel) rfl
    | gate i => exact certified (k:=538) rfl (by decide +kernel) ⟨i,rfl⟩

/-- Bit t survives if t≤k−t, and both t and k−t are shapes. -/
def candidates (k : Nat) :=
  (direct &&& (reverse >>> (2277-k))) &&& (2^(k/2+1)-1)

structure Data (n : Nat) (x y z : Mark) : Prop where
  sum : key n x + key n y = key n z
  le : key n x ≤ key n y

theorem Data.bits (d : Data n x y z) {k : Nat} (e : key n z=k) :
    (candidates k).testBit (key n x)=true := by
  have ax : direct.testBit (key n x)=true := (member n x).1.2.2.1
  have ay : reverse.testBit (2277-key n y)=true := (member n y).1.2.2.2
  have abz : key n z≤2277 := by
    have := (member n z).1.2.1; unfold key;omega
  have sum := d.sum; have le := d.le
  have t : 2277-k+key n x=2277-key n y := by omega
  have p : key n x<k/2+1 := by omega
  rw [candidates,Nat.testBit_and,Nat.testBit_and,Nat.testBit_shiftRight,
      Nat.testBit_two_pow_sub_one,t,ay,ax,decide_eq_true p]
  rfl

theorem Data.none (d : Data n x y z) {k : Nat}
    (e : key n z=k) (c : candidates k=0) : False := by
  have b := d.bits e
  rw [c,Nat.zero_testBit] at b;contradiction

theorem Data.one (d : Data n x y z) {k t : Nat}
    (e : key n z=k) (c : candidates k=2^t) :
    Shape x t ∧ Shape y (k-t) := by
  have b := d.bits e
  rw [c,Nat.testBit_two_pow] at b
  have u := of_decide_eq_true b
  have s := d.sum
  have w : key n y=k-t := by omega
  rw [←w,u];exact ⟨(member _ _).2,(member _ _).2⟩

theorem Data.two (d : Data n x y z) {k t u : Nat}
    (e : key n z=k) (c : candidates k=(2^t ||| 2^u)) :
    (Shape x t ∧ Shape y (k-t)) ∨ (Shape x u ∧ Shape y (k-u)) := by
  have b := d.bits e
  rw [c,Nat.testBit_or,Nat.testBit_two_pow,Nat.testBit_two_pow] at b
  simp only [Bool.or_eq_true,decide_eq_true_eq] at b
  have s := d.sum
  rcases b with b|b
  · left
    have w : key n y=k-t := by omega
    rw [←w,b];exact ⟨(member _ _).2,(member _ _).2⟩
  · right
    have w : key n y=k-u := by omega
    rw [←w,b];exact ⟨(member _ _).2,(member _ _).2⟩

def Coarse (x y : Mark) : Mark → Prop
  | .O => (Shape x 15 ∧ Shape y 346)
  | .W => (Shape x 19 ∧ Shape y 370)
  | .M => (Shape x 15 ∧ Shape y 133)
  | .J => (Shape x 46 ∧ Shape y 274)
  | .I => (Shape x 46 ∧ Shape y 265)
  | .X _ => (Shape x 46 ∧ Shape y 216)
  | .Y _ => (Shape x 15 ∧ Shape y 630)
  | .WW => (Shape x 245 ∧ Shape y 389)
  | .A => (Shape x 370 ∧ Shape y 634)
  | .E => (Shape x 352 ∧ Shape y 389)
  | .P => (Shape x 361 ∧ Shape y 1004)
  | .U _ => (Shape x 194 ∧ Shape y 645)
  | .T _ => (Shape x 194 ∧ Shape y 262)
  | .UV => (Shape x 194 ∧ Shape y 518)
  | .RR => (Shape x 188 ∧ Shape y 194)
  | .Z => (Shape x 320 ∧ Shape y 645)
  | .K _ _ => (Shape x 262 ∧ Shape y 650) ∨ (Shape x 456 ∧ Shape y 456)
  | .B _ _ => (Shape x 912 ∧ Shape y 1365)
  | .S _ => (Shape x 194 ∧ Shape y 456)
  | .R _ => (Shape x 712 ∧ Shape y 839)
  | .E0 .C₀ => (Shape x 40 ∧ Shape y 148)
  | .L .C₀ => (Shape x 15 ∧ Shape y 25)
  | .E0 .V => (Shape x 148 ∧ Shape y 370)
  | .L .V => (Shape x 15 ∧ Shape y 355)
  | .E0 .D => (Shape x 46 ∧ Shape y 148)
  | .L .D => (Shape x 15 ∧ Shape y 31)
  | .E0 .H => (Shape x 148 ∧ Shape y 245)
  | .L .H => (Shape x 15 ∧ Shape y 230)
  | .E0 .G => (Shape x 148 ∧ Shape y 352)
  | .L .G => (Shape x 15 ∧ Shape y 337)
  | .phase .origin => (Shape x 46 ∧ Shape y 300)
  | .phase2 .origin => (Shape x 46 ∧ Shape y 254)
  | .phase (.gate _) => (Shape x 46 ∧ Shape y 584)
  | .phase2 (.gate _) => (Shape x 46 ∧ Shape y 538)
  | _ => False

set_option maxHeartbeats 900000 in
theorem Data.coarse (d : Data n x y z) : Coarse x y z := by
  cases z
  case N => exact d.none (k:=15) rfl (by decide +kernel)
  case O => exact d.one (k:=361) (t:=15) rfl (by decide +kernel)
  case W => exact d.one (k:=389) (t:=19) rfl (by decide +kernel)
  case Q => exact d.none (k:=15) rfl (by decide +kernel)
  case M => exact d.one (k:=148) (t:=15) rfl (by decide +kernel)
  case J => exact d.one (k:=320) (t:=46) rfl (by decide +kernel)
  case I => exact d.one (k:=311) (t:=46) rfl (by decide +kernel)
  case X i => exact d.one (k:=262) (t:=46) rfl (by decide +kernel)
  case Y i => exact d.one (k:=645) (t:=15) rfl (by decide +kernel)
  case pM => exact d.none (k:=133) rfl (by decide +kernel)
  case pJ => exact d.none (k:=274) rfl (by decide +kernel)
  case pI => exact d.none (k:=265) rfl (by decide +kernel)
  case pX i => exact d.none (k:=216) rfl (by decide +kernel)
  case pW => exact d.none (k:=19) rfl (by decide +kernel)
  case WW => exact d.one (k:=634) (t:=245) rfl (by decide +kernel)
  case A => exact d.one (k:=1004) (t:=370) rfl (by decide +kernel)
  case E => exact d.one (k:=741) (t:=352) rfl (by decide +kernel)
  case P => exact d.one (k:=1365) (t:=361) rfl (by decide +kernel)
  case U i => exact d.one (k:=839) (t:=194) rfl (by decide +kernel)
  case T i => exact d.one (k:=456) (t:=194) rfl (by decide +kernel)
  case UV => exact d.one (k:=712) (t:=194) rfl (by decide +kernel)
  case RR => exact d.one (k:=382) (t:=188) rfl (by decide +kernel)
  case Z => exact d.one (k:=965) (t:=320) rfl (by decide +kernel)
  case K i j => exact d.two (k:=912) (t:=262) (u:=456) rfl (by decide +kernel)
  case B i j => exact d.one (k:=2277) (t:=912) rfl (by decide +kernel)
  case S z => exact d.one (k:=650) (t:=194) rfl (by decide +kernel)
  case R z => exact d.one (k:=1551) (t:=712) rfl (by decide +kernel)
  case E0 b =>
    cases b with
    | C₀ => exact d.one (k:=188) (t:=40) rfl (by decide +kernel)
    | V => exact d.one (k:=518) (t:=148) rfl (by decide +kernel)
    | D => exact d.one (k:=194) (t:=46) rfl (by decide +kernel)
    | H => exact d.one (k:=393) (t:=148) rfl (by decide +kernel)
    | G => exact d.one (k:=500) (t:=148) rfl (by decide +kernel)
  case L b =>
    cases b with
    | C₀ => exact d.one (k:=40) (t:=15) rfl (by decide +kernel)
    | V => exact d.one (k:=370) (t:=15) rfl (by decide +kernel)
    | D => exact d.one (k:=46) (t:=15) rfl (by decide +kernel)
    | H => exact d.one (k:=245) (t:=15) rfl (by decide +kernel)
    | G => exact d.one (k:=352) (t:=15) rfl (by decide +kernel)
  case pL b =>
    cases b with
    | C₀ => exact d.none (k:=25) rfl (by decide +kernel)
    | V => exact d.none (k:=355) rfl (by decide +kernel)
    | D => exact d.none (k:=31) rfl (by decide +kernel)
    | H => exact d.none (k:=230) rfl (by decide +kernel)
    | G => exact d.none (k:=337) rfl (by decide +kernel)
  case phase b =>
    cases b with
    | origin => exact d.one (k:=346) (t:=46) rfl (by decide +kernel)
    | gate i => exact d.one (k:=630) (t:=46) rfl (by decide +kernel)
  case phase2 b =>
    cases b with
    | origin => exact d.one (k:=300) (t:=46) rfl (by decide +kernel)
    | gate i => exact d.one (k:=584) (t:=46) rfl (by decide +kernel)
  case pPhase2 b =>
    cases b with
    | origin => exact d.none (k:=254) rfl (by decide +kernel)
    | gate i => exact d.none (k:=538) rfl (by decide +kernel)


end Moving.Addr.SumTag
