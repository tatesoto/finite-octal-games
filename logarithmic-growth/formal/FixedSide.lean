import FixedFollower

/-! An arbitrary finite normal-play impartial summand, described by
finite option lists and a strictly decreasing natural-valued rank.
Its Grundy value is defined from the moves, not an input assumption. -/
open StopOctal StopOctal.NormalPlay
namespace FixedFollower

structure Side (α : Type) where
  next : α → List α
  rank : α → Nat
  drops : ∀ x y, y∈next x → rank y<rank x

namespace Side
variable {α : Type} (P : Side α) (R : Rules)

def nim (x : α) : Nat :=
  mex ((P.next x).attach.map fun y => nim y.val)
termination_by P.rank x
decreasing_by exact P.drops x _ y.property

theorem nim_eq (x : α) :
    P.nim x=mex ((P.next x).map P.nim) := by
  rw [nim]
  congr 1
  exact List.attach_map_val (f:=P.nim)

theorem spec (x : α) :
    IsMex (fun z => ∃ y, y∈P.next x ∧ P.nim y=z) (P.nim x) := by
  rw [P.nim_eq]
  exact (mex_correct _).convert (fun _ => List.mem_map)

def lost (x : α) (L : List Nat) : Prop :=
  (∀ y, (h : y∈P.next x) → ¬lost y L) ∧
  ∀ M, (h : Legal R L M) → ¬lost x M
termination_by P.rank x+L.sum
decreasing_by
  · exact Nat.add_lt_add_right (P.drops _ _ h) _
  · exact Nat.add_lt_add_left h.smaller _

theorem equal (x : α) (L : List Nat) :
    P.lost R x L ↔ value R L=P.nim x := by
  rw [lost]
  constructor
  · rintro ⟨l,r⟩
    rcases Nat.lt_trichotomy (value R L) (P.nim x) with d|d|d
    · obtain ⟨y,hy,he⟩ := (P.spec x).2 _ d
      exact False.elim (l y hy ((equal y L).mpr he.symm))
    · exact d
    · obtain ⟨M,hm,he⟩ := smaller_option R L (P.nim x) d
      exact False.elim (r M hm ((equal x M).mpr he))
  · intro e
    constructor
    · intro y hy w
      exact (P.spec x).1 ⟨y,hy,((equal y L).mp w).symm.trans e⟩
    · intro M hm w
      exact hm.changed (((equal x M).mp w).trans e.symm)
termination_by P.rank x+L.sum
decreasing_by
  all_goals first | exact Nat.add_lt_add_right (P.drops _ _ hy) _ | exact Nat.add_lt_add_left hm.smaller _

theorem one (x : α) (n : Nat) : P.lost R x [n] ↔ game R n=P.nim x := by
  rw [P.equal];simp [value]

theorem family286 {S : Nat} (hr : S%40=0) (x : α) :
    ¬EP (fun n => P.lost (Shift286.rules S) x [n]) ↔ P.nim x=0 ∨ P.nim x=1 := by
  simp only [one]
  exact Shift286.indicator_nonperiodic hr _

theorem family466 {S : Nat} (hr : S%64=0) (x : α) :
    ¬EP (fun n => P.lost (Shift466.rules S) x [n]) ↔ P.nim x=2 ∨ P.nim x=3 := by
  simp only [one]
  exact Shift466.indicator_nonperiodic hr _

#print axioms spec
#print axioms equal
#print axioms family286
#print axioms family466
end Side
end FixedFollower
