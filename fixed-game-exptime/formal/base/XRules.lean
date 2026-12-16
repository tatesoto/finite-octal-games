import NormalPlay

/-! Ordinary finite rules, including the two independently deletable digits. -/
namespace FixedOctal
open StopOctal

def digit (x y z : Bool) := x.toNat+2*y.toNat+4*z.toNat

theorem digit_low (x y z : Bool) : digit x y z<8 := by
  cases x <;> cases y <;> cases z <;> decide

theorem digit_zero (x y z : Bool) : (digit x y z).testBit 0=x := by
  cases x <;> cases y <;> cases z <;> decide

theorem digit_one (x y z : Bool) : (digit x y z).testBit 1=y := by
  cases x <;> cases y <;> cases z <;> decide

theorem digit_two (x y z : Bool) : (digit x y z).testBit 2=z := by
  cases x <;> cases y <;> cases z <;> decide

structure Edits where
  split : Nat
  terminal : Nat
  whole : Nat → Bool
  unary : Nat → Bool
  split_pos : 0<split
  split_lt : split<terminal
  whole_zero : whole split=false
  unary_zero : unary split=false
  whole_end : whole terminal=false
  unary_end : unary terminal=false

namespace Edits
variable (e : Edits)

def rules (w s : Bool) : Rules :=
  ⟨e.terminal,fun d => digit (e.whole d) (e.unary d || (w && decide (d=e.terminal)))
    (s && decide (d=e.split))⟩

theorem whole_iff (w s : Bool) (d : Nat) :
    allow (e.rules w s) 0 d ↔ 0<d ∧ d≤e.terminal ∧ e.whole d=true := by
  simp only [allow,rules,digit_zero]

theorem unary_iff (w s : Bool) (d : Nat) :
    allow (e.rules w s) 1 d ↔ 0<d ∧ d≤e.terminal ∧ (e.unary d=true ∨ w=true ∧ d=e.terminal) := by
  simp only [allow,rules,digit_one,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq]

theorem split_iff (w s : Bool) (d : Nat) :
    allow (e.rules w s) 2 d ↔ s=true ∧ d=e.split := by
  simp only [allow,rules,digit_two,Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · exact fun h => h.2.2
  · rintro ⟨hs,rfl⟩
    exact ⟨e.split_pos,Nat.le_of_lt e.split_lt,hs,rfl⟩

theorem split_digit (w : Bool) : (e.rules w true).digit e.split=4 := by
  simp [rules,e.whole_zero,e.unary_zero,Nat.ne_of_lt e.split_lt,digit]

theorem terminal_digit (s : Bool) : (e.rules true s).digit e.terminal=2 := by
  simp [rules,e.whole_end,e.unary_end,Nat.ne_of_gt e.split_lt,digit]

theorem erased_split (w : Bool) : (e.rules w false).digit e.split=0 := by
  simp [rules,e.whole_zero,e.unary_zero,Nat.ne_of_lt e.split_lt,digit]

theorem erased_terminal (s : Bool) : (e.rules false s).digit e.terminal=0 := by
  simp [rules,e.whole_end,e.unary_end,Nat.ne_of_gt e.split_lt,digit]

theorem edits_elsewhere {d : Nat} (p : d≠e.split) (w : d≠e.terminal) (x y : Bool) :
    (e.rules x y).digit d=(e.rules true true).digit d := by
  simp [rules,p,w]

/-- All marks are inspected by actual mex, not by a model with an arbitrary prehistory. -/
structure Sheet (R : Rules) where
  label : Nat → Nat
  misses : ∀ n, ¬MoveValue R label n (label n)
  fills : ∀ n z, z<label n → MoveValue R label n z

theorem Sheet.correct {R : Rules} (p : Sheet R) : p.label=game R :=
  funext (game_unique R p.label (fun n => ⟨p.misses n,p.fills n⟩))

theorem Sheet.loss {R : Rules} (p : Sheet R) (n : Nat) :
    NormalPlay.losing R [n] ↔ p.label n=0 := by
  rw [NormalPlay.single,p.correct]

theorem equal_halves (w : Bool) {u : Nat} (h : 0<u) :
    NormalPlay.Replacement (e.rules w true) (u+u+e.split) [u,u] :=
  .split ((e.split_iff w true _).mpr ⟨rfl,rfl⟩) h h

end Edits
end FixedOctal

