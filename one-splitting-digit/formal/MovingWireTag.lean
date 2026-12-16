import MovingSignature

/-! Coarse directed-contact test. There are 46 shapes, since Q and N
share an address and the two copies of a terminal kind share a shape.
All operations here are small exact integers. -/
namespace Moving.Addr
open Moving.Catalogue
variable {n i j : Nat} {x y : Term} {v w : Mark}

def fingerprint : Atom → Int
  | .E0 .C₀ => -147
  | .O => 96
  | .W => 1218
  | .E0 .V => 395
  | .split => 49
  | .Q => -388
  | .M => 219
  | .E0 .D => 204
  | .E0 .H => -597
  | .E0 .G => -737
  | .J => 1072
  | .I => 1048
  | .X _ => -81
  | .Y _ => -1089

def stamp (n : Nat) (v : Mark) := (v.recipe n).eval fingerprint

def mask : Nat := 0x80000000000004000000000000000000100020100020800000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000002000000000000000008000080000000000000000000000c0008001004000008140000000000000000000000000000100080000000001000200000002000000000010000080200000000000000020000000000000000000000028021000000000000004040000000000000000000000000000000000000000000000000000000000020000004000000000000000000000000000800000000000000001000000000000000008000000000000200050008000000000000000000002000000100000000000000000000000000000000001000000000000000000001

theorem bit_ok {j k : Int} (e : j=k)
    (h : -1089≤k ∧ mask.testBit (1089+k).toNat=true) :
    -1089≤j ∧ mask.testBit (1089+j).toNat=true := e.symm ▸ h

/-- There is one bit for each coarse label, at offset 1089. -/
theorem stamp_mem (n : Nat) (v : Mark) : -1089≤stamp n v ∧ mask.testBit (1089+stamp n v).toNat=true := by
  cases v
  case N => exact bit_ok (k:=-388) rfl (by decide +kernel)
  case O => exact bit_ok (k:=96) rfl (by decide +kernel)
  case W => exact bit_ok (k:=1218) rfl (by decide +kernel)
  case Q => exact bit_ok (k:=-388) rfl (by decide +kernel)
  case M => exact bit_ok (k:=219) rfl (by decide +kernel)
  case J => exact bit_ok (k:=1072) rfl (by decide +kernel)
  case I => exact bit_ok (k:=1048) rfl (by decide +kernel)
  case X i => exact bit_ok (k:=-81) rfl (by decide +kernel)
  case Y i => exact bit_ok (k:=-1089) rfl (by decide +kernel)
  case pM => exact bit_ok (k:=558) rfl (by decide +kernel)
  case pJ => exact bit_ok (k:=1087) rfl (by decide +kernel)
  case pI => exact bit_ok (k:=1063) rfl (by decide +kernel)
  case pX i => exact bit_ok (k:=-66) rfl (by decide +kernel)
  case pW => exact bit_ok (k:=1042) rfl (by decide +kernel)
  case WW => exact bit_ok (k:=402) rfl (by decide +kernel)
  case A => exact bit_ok (k:=578) rfl (by decide +kernel)
  case E => exact bit_ok (k:=262) rfl (by decide +kernel)
  case P => exact bit_ok (k:=723) rfl (by decide +kernel)
  case U i => exact bit_ok (k:=-836) rfl (by decide +kernel)
  case T i => exact bit_ok (k:=172) rfl (by decide +kernel)
  case UV => exact bit_ok (k:=648) rfl (by decide +kernel)
  case RR => exact bit_ok (k:=106) rfl (by decide +kernel)
  case Z => exact bit_ok (k:=32) rfl (by decide +kernel)
  case K i j => exact bit_ok (k:=393) rfl (by decide +kernel)
  case B i j => exact bit_ok (k:=1165) rfl (by decide +kernel)
  case S z => exact bit_ok (k:=425) rfl (by decide +kernel)
  case R z => exact bit_ok (k:=-139) rfl (by decide +kernel)
  case E0 b =>
    cases b with
    | C₀ => exact bit_ok (k:=-147) rfl (by decide +kernel)
    | V => exact bit_ok (k:=395) rfl (by decide +kernel)
    | D => exact bit_ok (k:=204) rfl (by decide +kernel)
    | H => exact bit_ok (k:=-597) rfl (by decide +kernel)
    | G => exact bit_ok (k:=-737) rfl (by decide +kernel)
  case L b =>
    cases b with
    | C₀ => exact bit_ok (k:=-415) rfl (by decide +kernel)
    | V => exact bit_ok (k:=127) rfl (by decide +kernel)
    | D => exact bit_ok (k:=-64) rfl (by decide +kernel)
    | H => exact bit_ok (k:=-865) rfl (by decide +kernel)
    | G => exact bit_ok (k:=-1005) rfl (by decide +kernel)
  case pL b =>
    cases b with
    | C₀ => exact bit_ok (k:=-76) rfl (by decide +kernel)
    | V => exact bit_ok (k:=466) rfl (by decide +kernel)
    | D => exact bit_ok (k:=275) rfl (by decide +kernel)
    | H => exact bit_ok (k:=-526) rfl (by decide +kernel)
    | G => exact bit_ok (k:=-666) rfl (by decide +kernel)
  case phase b =>
    cases b with
    | origin => exact bit_ok (k:=435) rfl (by decide +kernel)
    | gate i => exact bit_ok (k:=-750) rfl (by decide +kernel)
  case phase2 b =>
    cases b with
    | origin => exact bit_ok (k:=450) rfl (by decide +kernel)
    | gate i => exact bit_ok (k:=-735) rfl (by decide +kernel)
  case pPhase2 b =>
    cases b with
    | origin => exact bit_ok (k:=465) rfl (by decide +kernel)
    | gate i => exact bit_ok (k:=-720) rfl (by decide +kernel)

theorem sift (k : Nat) (n : Nat) (v w : Mark) (h : stamp n w-stamp n v=k) :
    (mask &&& (mask >>> k)).testBit (1089+stamp n v).toNat=true := by
  obtain ⟨a,b⟩ := stamp_mem n v
  have e : k+(1089+stamp n v).toNat=(1089+stamp n w).toNat := by omega
  rw [Nat.testBit_and,Nat.testBit_shiftRight,e,b,(stamp_mem n w).2]
  rfl

def View (z : Mark) (k : Int) : Prop :=
  if k= -1089 then ∃ i, z=.Y i else
  if k= -81 then ∃ i, z=.X i else
  if k= -836 then ∃ i, z=.U i else
  if k=172 then ∃ i, z=.T i else
  if k=1165 then ∃ i j, z=.B i j else
  if k=425 then ∃ j, z=.S j else
  if k= -139 then ∃ j, z=.R j else True

theorem view (n : Nat) (z : Mark) : View z (stamp n z) := by
  cases z <;> first
    | exact True.intro
    | exact ⟨_,rfl⟩
    | exact ⟨_,_,rfl⟩
    | rename_i b;cases b <;> exact True.intro

theorem from_tag {k : Int} (h : stamp n v=k) : View v k := h ▸ view n v

theorem double_filter (k : Nat) (e : mask &&& (mask >>> k) = 2^0 ||| 2^253)
    (h : stamp n w-stamp n v=k) : stamp n v= -1089 ∨ stamp n v= -836 := by
  have z := sift k n v w h
  rw [e,Nat.testBit_or,Nat.testBit_two_pow,Nat.testBit_two_pow] at z
  simp only [Bool.or_eq_true,decide_eq_true_eq] at z
  have := (stamp_mem n v).1
  omega

theorem single_filter (k t : Nat) (e : mask &&& (mask >>> k) = 2^t)
    (h : stamp n w-stamp n v=k) : stamp n v=(t:Int)-1089 := by
  have z := sift k n v w h
  rw [e,Nat.testBit_two_pow] at z
  have := (stamp_mem n v).1
  have zz := of_decide_eq_true z
  omega

theorem split_filter (n : Nat) (v w : Mark) : stamp n v-stamp n w≠49 := by
  intro h
  have z := sift 49 n w v h
  rw [show mask &&& (mask >>> 49)=0 by decide +kernel,Nat.zero_testBit] at z
  contradiction

theorem stamp_seed (h : stamp n v-stamp n w= -1008) :
    (∃ i j, v=.Y i ∧ w=.X j) ∨ (∃ i j, v=.U i ∧ w=.T j) := by
  rcases double_filter (n:=n) (v:=v) (w:=w) 1008 (by decide +kernel) (by omega) with a|a
  · have b : stamp n w= -81 := by omega
    obtain ⟨i,e⟩ : ∃ i, v=.Y i := from_tag a
    obtain ⟨j,f⟩ : ∃ j, w=.X j := from_tag b
    exact .inl ⟨i,j,e,f⟩
  · have b : stamp n w=172 := by omega
    obtain ⟨i,e⟩ : ∃ i, v=.U i := from_tag a
    obtain ⟨j,f⟩ : ∃ j, w=.T j := from_tag b
    exact .inr ⟨i,j,e,f⟩

theorem stamp_reveal (h : stamp n v-stamp n w=755) :
    ∃ i j, v=.X i ∧ w=.U j := by
  have a := single_filter (n:=n) (v:=w) (w:=v) 755 253 (by decide +kernel) h
  have b : stamp n v= -81 := by omega
  obtain ⟨i,e⟩ : ∃ i, v=.X i := from_tag b
  obtain ⟨j,f⟩ : ∃ i, w=.U i := from_tag (show stamp n w= -836 by omega)
  exact ⟨i,j,e,f⟩

theorem stamp_simple (h : stamp n v-stamp n w= -1261) :
    (∃ i j, v=.Y i ∧ w=.T j) ∨ (∃ i k, v=.U i ∧ w=.S k) := by
  rcases double_filter (n:=n) (v:=v) (w:=w) 1261 (by decide +kernel) (by omega) with a|a
  · have b : stamp n w=172 := by omega
    obtain ⟨i,e⟩ : ∃ i, v=.Y i := from_tag a
    obtain ⟨j,f⟩ : ∃ j, w=.T j := from_tag b
    exact .inl ⟨i,j,e,f⟩
  · have b : stamp n w=425 := by omega
    obtain ⟨i,e⟩ : ∃ i, v=.U i := from_tag a
    obtain ⟨j,f⟩ : ∃ j, w=.S j := from_tag b
    exact .inr ⟨i,j,e,f⟩

theorem stamp_sum (h : stamp n v-stamp n w= -2254) :
    ∃ i j k, v=.Y i ∧ w=.B j k := by
  have a := single_filter (n:=n) (v:=v) (w:=w) 2254 0 (by decide +kernel) (by omega)
  have b : stamp n w=1165 := by omega
  obtain ⟨i,e⟩ : ∃ i, v=.Y i := from_tag (show stamp n v= -1089 by omega)
  obtain ⟨j,k,f⟩ : ∃ j k, w=.B j k := from_tag b
  exact ⟨i,j,k,e,f⟩

theorem stamp_terminal (h : stamp n v-stamp n w= -564) :
    ∃ i j, v=.R i ∧ w=.S j := by
  have a := single_filter (n:=n) (v:=v) (w:=w) 564 950 (by decide +kernel) (by omega)
  have b : stamp n w=425 := by omega
  obtain ⟨i,e⟩ : ∃ i, v=.R i := from_tag (show stamp n v= -139 by omega)
  obtain ⟨j,f⟩ : ∃ j, w=.S j := from_tag b
  exact ⟨i,j,e,f⟩


end Moving.Addr
