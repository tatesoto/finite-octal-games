import ShortRun

/-! A uniform realization of prescribed primary and auxiliary signals.
Neither rail numbering nor Boolean values depend on the unknown game. -/
namespace FixedOctal.Board
open Octal.Binary.Short Octal.Binary.Short.Board Octal.Binary.Short.Board.Literal

variable {w : Nat}

private noncomputable def indicator (p : Prop) : Bool := by
  classical
  exact decide p

private theorem is_true (p : Prop) : indicator p=true ↔ p := by
  classical
  simp [indicator]

private theorem is_false (p : Prop) : indicator p=false ↔ ¬p := by
  classical
  simp [indicator]

def cross (X : Port w → Nat → Prop) (i : Port w) (j : A w) (n : Nat) :=
  ∃ h l : Nat,h+l=n ∧ X i h ∧ X (.aux j) l

namespace Rails

def readLane (a : Site w) (r : Role) : Port w :=
  match r with
  | .fixed k => .key k
  | .prim => .prim ((a.primary.map Prod.fst).getD ⟨0,by omega⟩)
  | .aux => .aux ((a.auxiliary.map Prod.fst).getD ⟨0,by omega⟩)

def readSum (a : Site w) (p : Option Bool) : Port w :=
  match p with
  | some false => .key .master
  | some true => .key .final
  | none => .prim ((a.primary.map Prod.fst).getD ⟨0,by omega⟩)

def readAux (a : Site w) : A w := (a.auxiliary.map Prod.fst).getD ⟨0,by omega⟩

theorem read_lane (s : Port w) (k : Kind) :
    readLane (lane w k s) (mode w s)=s := by cases s <;> rfl

variable (X Y : Port w → Nat → Prop)

def readBit (a : Site w) (n : Nat) : Prop :=
  match a.tag with
  | .lane .X r => X (readLane a r) n
  | .lane .Y r => Y (readLane a r) n
  | _ => False

def readOn (a : Site w) (n : Nat) : Prop :=
  match a.tag with
  | .lane .T r => X (readLane a r) n
  | .lane .U r => Y (readLane a r) n
  | .sum _ p => cross X (readSum a p) (readAux a) n
  | .Z => X (.key .final) n
  | _ => False

noncomputable def signals : Signals w where
  bit a n := indicator (readBit X Y a n)
  on a n := indicator (readOn X Y a n)

theorem bx (s : Port w) (n : Nat) :
    (signals X Y).bit (lane w .X s) n=true ↔ X s n := by
  simp [signals,readBit,lane_tag,read_lane,is_true]

theorem byOff (s : Port w) (n : Nat) :
    (signals X Y).bit (lane w .Y s) n=false ↔ ¬Y s n := by
  simp [signals,readBit,lane_tag,read_lane,is_false]

theorem onT (s : Port w) (n : Nat) :
    (signals X Y).on (lane w .T s) n=true ↔ X s n := by
  simp [signals,readOn,lane_tag,read_lane,is_true]

theorem onU (s : Port w) (n : Nat) :
    (signals X Y).on (lane w .U s) n=true ↔ Y s n := by
  simp [signals,readOn,lane_tag,read_lane,is_true]

theorem onZ (n : Nat) : (signals X Y).on (outputSite w) n=true ↔ X (.key .final) n :=
  is_true _

theorem onSum (b : Bool) (i : Port w) (j : A w) (n : Nat) (p : isPrimary w i=true) :
    (signals X Y).on (sumSite w b i j) n=true ↔ cross X i j n := by
  change indicator _=true ↔ _
  rw [is_true]
  cases i with
  | key k => cases k <;> first | rfl | contradiction
  | prim u => rfl
  | aux u => contradiction

theorem onB (i : Port w) (j : A w) (n : Nat) (p : isPrimary w i=true) :
    (signals X Y).on (joinSite w i j) n=true ↔ cross X i j n :=
  onSum X Y true i j n p

theorem run (master : ∀ n,X (.key .master) n)
    (offT : ∀ j n,¬X (.key (.reserve j)) n)
    (offU : ∀ j n,¬Y (.key (.reserve j)) n)
    (seed : ∃ j : A w,X (.aux j) 0) :
    Run (signals X Y) where
  master n := (onT X Y _ _).mpr (master n)
  u t n _ := by simp [signals,readOn,readBit,lane_tag,read_lane]
  t i n _ := by simp [signals,readOn,readBit,lane_tag,read_lane]
  reserveU j n := Bool.eq_false_iff.mpr fun e => offU _ _ ((onU X Y _ _).mp e)
  reserveT j n := Bool.eq_false_iff.mpr fun e => offT _ _ ((onT X Y _ _).mp e)
  k i j n h := by simp only [onSum X Y false i j n h,onT,cross]
  b i j n h := Bool.eq_iff_iff.mpr ((onB X Y i j n h).trans (onSum X Y false i j n h).symm)
  z n := Bool.eq_iff_iff.mpr ((onZ X Y n).trans (bx X Y _ _).symm)
  seed := by obtain ⟨j,h⟩ := seed;exact ⟨j,(onT X Y _ _).mpr h⟩

end Rails
end FixedOctal.Board

