import One17Rules

/-! Indexed high-site coordinates. All offsets have been translated by C,
so negative offsets in the paper are handled without integer subtraction.
The apparent collision between Xf and terminal slot zero is impossible:
both sites have index zero and their offsets differ by exactly C. -/
namespace StopOctal.One17

inductive Track where
  | run | first | terminal
deriving DecidableEq

inductive Site where
  | clock | head | y | yf | yfr | ytr | yft | ytt | out
  | row (t : Track) (i : Fin 17)
deriving DecidableEq

namespace Site
open Track

def band (t : Track) : List Site := (List.finRange 17).map (row t)
def list : List Site :=
  [.clock,.head,.y,.yf,.yfr,.ytr,.yft,.ytt,.out] ++
  band .run ++ band .first ++ band .terminal

theorem listed (c : Site) : c∈list := by
  cases c with
  | row t i => cases t <;> simp [list,band]
  | _ => decide

def low : Site → Nat
  | .clock | .row .run _ => 1
  | .y | .yfr | .ytr | .out => 2
  | _ => 0

def valid (s : Site) (k : Nat) := s.low≤k ∧ (s.low=0 → k=0)

def offset : Site → Nat
  | .clock => X
  | .head => C+Xf
  | .row .run i => R+i.val*D
  | .row .first i => C+Rf+i.val*D
  | .row .terminal i => C+T+i.val*D
  | .y => C-587955
  | .yf => C+264017
  | .yfr => C-161969
  | .ytr => C+1115971
  | .yft => C+1541957
  | .ytt => C+2819897
  | .out => C+O

def At (s : Site) (k n : Nat) := s.valid k ∧ n+C=s.offset + k*C

def pos (s : Site) (k : Nat) := s.offset + k*C - C

def possible : Site → List Nat
  | .row .run i => choices i.val
  | .row _ i => [i.val]
  | .ytr => [10,12]
  | .head | .clock | .out => [0]
  | _ => [13]

def which (s : Site) (i : Nat) : Prop :=
  ∃ t j, s=.row t j ∧ j.val=i

def isSlot (s : Site) (i : Nat) : Bool :=
  match s with
  | .row _ j => j.val==i
  | _ => false

theorem isSlot_iff (s : Site) (i : Nat) : s.isSlot i=true ↔ s.which i := by
  constructor
  · cases s <;> simp only [isSlot,beq_iff_eq] <;> intro h <;> try contradiction
    exact ⟨_,_,rfl,h⟩
  · rintro ⟨_,_,rfl,rfl⟩
    simp [isSlot]

def good (s : Site) :=
  (s.offset<4200000) && (C+32768<s.offset + s.low*C) &&
  ((s.offset%C==O)==decide (s=.out)) &&
  s.possible.all fun a =>
    highs.contains (s.offset%C,a) &&
    (slot 13 (s.offset%C,a)==(s.isSlot 13 && a==13)) &&
    (slot 16 (s.offset%C,a)==(s.isSlot 16 && a==16)) &&
    (((s.offset%C,a)==(Rf+10*D,10))==decide (s=.row .first 10 ∧ a=10)) &&
    (((s.offset%C,a)==(1115971,10))==decide (s=.ytr ∧ a=10))

set_option maxRecDepth 8192
set_option maxHeartbeats 2500000

theorem verified : list.all good=true := by decide +kernel
theorem separation : list.all (fun s => list.all (fun r =>
    decide (s.offset%C=r.offset%C →
      s=r ∨ (s.low=0 ∧ r.low=0 ∧ s.offset≠r.offset))))=true := by decide +kernel

variable {s r : Site} {k j n a : Nat}

theorem facts (s : Site) :
    s.offset<4200000 ∧ C+32768<s.offset+s.low*C ∧ (s.offset%C=O ↔ s=.out) := by
  have hh := List.all_eq_true.mp verified _ (listed s)
  simp only [good,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at hh
  refine ⟨hh.1.1.1,hh.1.1.2,?_⟩
  rw [←beq_iff_eq,hh.1.2,decide_eq_true_eq]

theorem At.res (h : s.At k n) : n%C=s.offset%C := by
  have he := h.2
  unfold C at *;omega

theorem At.unique (h : s.At k n) (h' : r.At j n) : s=r ∧ k=j := by
  have hh := of_decide_eq_true (List.all_eq_true.mp
    (List.all_eq_true.mp separation _ (listed s)) _ (listed r))
  rcases hh (h.res.symm.trans h'.res) with rfl|⟨h0,h1,h2⟩
  · exact ⟨rfl,Nat.eq_of_mul_eq_mul_right (by decide : 0<C)
      (Nat.add_left_cancel (h.2.symm.trans h'.2))⟩
  · have hk := h.1.2 h0
    have hj := h'.1.2 h1
    have hn := h.2.symm.trans h'.2
    rw [hk,hj] at hn
    exact False.elim (h2 (Nat.add_right_cancel hn))

theorem valid.lower (h : s.valid k) : C+32768<s.offset+k*C :=
  Nat.lt_of_lt_of_le s.facts.2.1 (Nat.add_le_add_left (Nat.mul_le_mul_right C h.1) _)

theorem valid.at_pos (h : s.valid k) : s.At k (s.pos k) :=
  ⟨h,Nat.sub_add_cancel (Nat.le_of_lt (Nat.lt_trans (Nat.lt_add_of_pos_right (by decide)) h.lower))⟩

theorem At.late (h : s.At k n) : 32768<n := by
  have := h.1.lower
  have := h.2
  omega

theorem At.eq_pos (h : s.At k n) : n=s.pos k :=
  Nat.add_right_cancel (h.2.trans h.1.at_pos.2.symm)

theorem At.flags (h : s.At k n) (ha : a∈s.possible) :
    High n a ∧
    (slot 13 (n%C,a)=true ↔ s.which 13 ∧ a=13) ∧
    (slot 16 (n%C,a)=true ↔ s.which 16 ∧ a=16) ∧
    ((n%C,a)=(Rf+10*D,10) ↔ s=.row .first 10 ∧ a=10) ∧
    ((n%C,a)=(1115971,10) ↔ s=.ytr ∧ a=10) := by
  have hh := List.all_eq_true.mp verified _ (listed s)
  simp only [good,Bool.and_eq_true] at hh
  have hd := List.all_eq_true.mp hh.2 a ha
  simp only [Bool.and_eq_true,beq_iff_eq,List.contains_iff_mem] at hd
  unfold High
  rw [h.res]
  refine ⟨hd.1.1.1.1,?_,?_,?_,?_⟩
  · rw [hd.1.1.1.2,Bool.and_eq_true,isSlot_iff,beq_iff_eq]
  · rw [hd.1.1.2,Bool.and_eq_true,isSlot_iff,beq_iff_eq]
  · rw [←beq_iff_eq,hd.1.2,decide_eq_true_eq]
  · rw [←beq_iff_eq,hd.2,decide_eq_true_eq]

end Site
end StopOctal.One17
