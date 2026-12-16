import MovingFrameNet
import MovingGridInput

/-! An actual fixed finite Boolean table for all eight input bits.
No free logical "read digit" operation and no parameter-dependent delay
occurs in the table. The interpretation is in absolute frame numbers. -/
namespace Moving.Reader
open Moving.Early Moving.Frame Moving.PowFilter

inductive Key where
  | one | two | three | four | candidate | powers | bit
  | pos : Fin 4 → Key
  | bad : Fin 4 → Key
  | lane : Fin 8 → Key
deriving DecidableEq

def keys : List Key :=
  [.one,.two,.three,.four,.candidate,.powers,.bit] ++
    (List.finRange 4).map .pos ++ (List.finRange 4).map .bad ++
    (List.finRange 8).map .lane

theorem covers : Network.Covers keys := by
  intro i
  cases i <;> simp [keys]

theorem length : keys.length=23 := by decide

abbrev Pins := Port Key Bool → Prop

def before (i : Fin 4) : Fin 4 := ⟨prev i.val,Nat.mod_lt _ (by decide)⟩

def offered (y : Pins) (i : Fin 4) := y (.add (.pos (before i)) (.pos (before i)))

def block (y : Pins) (i : Fin 4) := y (.add (.bad (before i)) (.bad (before i))) ∨
  (i.val=1 ∧ y (.add .candidate .one))

def good (y : Pins) (i : Fin 4) :=
  (offered y i ∧ ¬block y i) ∨ (i.val=0 ∧ ¬y (.tap false))

def read (y : Pins) (i : Fin 8) :=
  if i.val=0 then y (.add .bit .three) else
    y (.add (.lane ⟨i.val-1,by omega⟩) .powers)

def table : System.Table Key
  | .one => fun y => ¬y (.tap false)
  | .two => fun y => y (.add .one .one)
  | .three => fun y => y (.add .two .one)
  | .four => fun y => y (.add .two .two)
  | .candidate => fun y => offered y 0
  | .powers => fun y => ∃ i, good y i
  | .bit => fun y => ¬y (.tap true) ∧ ¬y (.prev .bit)
  | .pos i => fun y => good y i
  | .bad i => fun y => offered y i ∧ block y i
  | .lane i => fun y => y (.add .powers .four) ∧ read y i

def value (L : Nat) : Key → Sig
  | .one => fun n => n=51
  | .two => fun n => n=102
  | .three => fun n => n=153
  | .four => fun n => n=204
  | .candidate => T (pure 51) 0
  | .powers => OneBit.powers
  | .bit => OneBit.input (OneBit.phase (256*L))
  | .pos i => pure 51 i.val
  | .bad i => mixed 51 i.val
  | .lane i => OneBit.lane OneBit.powers (OneBit.phase (256*L)) i.val

variable {L n : Nat}

theorem seed {i m : Nat} (h : pure 51 i m) : 51≤m := by
  obtain ⟨k,_,rfl⟩ := h
  exact Nat.le_mul_of_pos_right _ (Nat.two_pow_pos k)

theorem late (i : Key) (h : value L i n) : 51≤n := by
  cases i with
  | one | two | three | four => simp only [value] at h;omega
  | pos i => exact seed h
  | bad i =>
    obtain ⟨j,k,_,_,_,e⟩ := h
    have : 51≤atom 51 j := Nat.le_mul_of_pos_right _ (Nat.two_pow_pos j)
    omega
  | candidate =>
    obtain ⟨u,v,hu,_,he⟩ := h
    have := seed hu
    omega
  | powers =>
    obtain ⟨j,rfl⟩ := h
    exact Nat.le_mul_of_pos_right _ (Nat.two_pow_pos j)
  | bit => obtain ⟨i,_,he⟩ := h;omega
  | lane i => obtain ⟨j,_,he⟩ := OneBit.lane_support _ _ h;omega

def pins (L n : Nat) := localArg L (value L) n

theorem trimmed (L : Nat) (i : Key) : Tail 51 (value L i)=value L i :=
  funext fun _ => propext ⟨And.right,fun h => ⟨late i h,h⟩⟩

theorem add (i j : Key) : pins L n (.add i j) ↔ both (value L i) (value L j) n := by
  rw [pins,localArg,trimmed,trimmed]

theorem shift (X : Sig) (m n : Nat) : both X (fun k => k=m) n ↔ wire m X n := by
  exact ⟨fun ⟨i,_,hi,hj,he⟩ => ⟨i,hi,hj ▸ he⟩,
    fun ⟨i,hi,he⟩ => ⟨i,m,hi,rfl,he⟩⟩

theorem singleton (a b n : Nat) :
    both (fun k => k=a) (fun k => k=b) n ↔ n=a+b := by
  rw [shift]
  exact ⟨fun ⟨i,hi,he⟩ => hi ▸ he,fun he => ⟨a,rfl,he⟩⟩

theorem pair (i : Fin 4) : offered (pins L n) i ↔ T (pure 51) i.val n :=
  add _ _

theorem mixed_iff (i : Fin 4) :
    block (pins L n) i ↔ reject 51 (pure 51) (mixed 51) i.val n := by
  rw [block,add,add,value,value,shift]
  exact Iff.rfl

theorem positive (hn : 51≤n) (i : Fin 4) :
    good (pins L n) i ↔ pure 51 i.val n := by
  rw [good,pair,mixed_iff,(partition (by decide : 0<51) i.isLt n).1,high]
  have e : (¬pins L n (.tap false)) ↔ n=51 := by
    change (¬51<n) ↔ _
    omega
  rw [e]

theorem gathered (hn : 51≤n) : (∃ i, good (pins L n) i) ↔ OneBit.powers n := by
  rw [←power_support (exists_filter (by decide : 0<51) n) (Nat.le_refl n)]
  exact ⟨fun ⟨i,h⟩ => ⟨i.val,i.isLt,(positive hn i).mp h⟩,
    fun ⟨i,hi,h⟩ => ⟨⟨i,hi⟩,(positive hn _).mpr h⟩⟩

end Moving.Reader
