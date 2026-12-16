import MovingProgression
import MovingSchedules

/-! The only universality assumption here is a compiler from the
specified, effective two-channel plans. The visible realization hypothesis
for every index is separate. No claim is made that either has been
constructed for the new movable-split code. -/
namespace Moving
open StopOctal WordCode Binary Effective

/-- An enumeration of event-producing programs must include every Plan
with the stated input pairing. No uniform inverse or time bound is needed. -/
def Universal (E : Nat → Stats) :=
  ∀ P : Plan, ∃ a, ∀ w, E (code a (rankBits w))=P.stats w

/-- The two physical interfaces (applied at each index), the split-free
bound and the equivalent terminal digits. -/
structure Physical (L : Line) (E : Nat → Stats) : Prop where
  prefix_bound : (∀ n, game (parse L.U) n≤5) ∧ ∃ n, game (parse L.U) n=5
  same : ∀ i (b : Fin 8), 4≤b.val → game (parse (L.word i b))=L.G i
  outputs : ∀ i, ∃ V, Compiled L.a (L.s i) V (L.G i) L.reference ∧
    Programmed L.a (L.s i) V (E i)

def Implements (L : Line) :=
  ∀ P : Plan, ∃ a, ∀ w, Events L.a (L.s (code a (rankBits w)))
    (L.G (code a (rankBits w))) L.reference (P.stats w)

variable {L : Line} {E : Nat → Stats}
  {A B D : Bits → Prop}

theorem Physical.events (h : Physical L E) (i : Nat) :
    Events L.a (L.s i) (L.G i) L.reference (E i) := by
  obtain ⟨_,b,q⟩ := h.outputs i
  exact bridge b q

theorem Physical.implements (h : Physical L E) (u : Universal E) : Implements L := by
  intro P
  obtain ⟨a,ha⟩ := u P
  exact ⟨a,fun w => (ha w) ▸ h.events (code a (rankBits w))⟩

theorem Implements.prescribe (h : Implements L) (had : Admissible A B D) :
    ∃ a, Represents (L.family (code a)) A B D := by
  obtain ⟨P,hP⟩ := schedule had
  obtain ⟨a,ha⟩ := h P
  exact ⟨a,fun w => (ha w).sg.trans (hP w).1,
    fun w => (ha w).height.bounded.trans (hP w).2.1,
    fun w => (ha w).outcome.trans (hP w).2.2⟩

def Subprogression (L : Line) (r : Nat → Nat) :=
  Affine r ∧ ∀ x, ∃ e, r x=L.pos e

def physicalFamily (L : Line) (r : Nat → Nat) : Family :=
  fun w => slot L.U (r (rankBits w)) 4

/-- Theorem 1, conditional on the plan-to-game interface.
The forward (upper bound) implication uses only computable families. -/
theorem classify (h : Implements L) :
    (∃ r, Subprogression L r ∧ Represents (physicalFamily L r) A B D) ↔
    Admissible A B D := by
  constructor
  · rintro ⟨r,⟨hr,_⟩,he⟩
    exact necessary (slot_ready L.U hr 4) he
  · intro had
    obtain ⟨a,ha⟩ := h.prescribe had
    exact ⟨fun x => L.pos (code a x),⟨(L.physical a).1,fun x => ⟨code a x,rfl⟩⟩,ha⟩

theorem classification (h : Physical L E) (u : Universal E) :
    ((∃ r, Subprogression L r ∧ Represents (physicalFamily L r) A B D) ↔
     Admissible A B D) ∧
    ((∀ n, game (parse L.U) n≤5) ∧ ∃ n, game (parse L.U) n=5) ∧
    ∀ i (b : Fin 8), 4≤b.val →
      game (parse (L.word i b))=L.G i ∧
      ∀ d, allow (parse (L.word i b)) 2 d ↔ d=L.pos i :=
  ⟨classify (h.implements u),h.prefix_bound,fun i b hb => ⟨h.same i b hb,L.split i hb⟩⟩

end Moving
