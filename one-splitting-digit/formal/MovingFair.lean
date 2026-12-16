import MovingCursor
import MovingPulse

/-! Direct joint reduction.  For each Σ₂ predicate the stream merely
checks its next pair (j,t) and rejects j on a failed check, resetting
to (j+1,0). For the Σ₁ predicate there is one test per round.
No exact-profile classification or stagewise witness search is used. -/
namespace Moving.Serial
open StopOctal Binary Effective

variable {A B D : Bits → Prop} {L : Line}

def Matches (P : Pulse) (A B D : Bits → Prop) :=
  ∀ w, ((P.stats w).halt ↔ A w) ∧ ((P.stats w).u.finite ↔ B w) ∧
    ((P.stats w).v.finite ↔ D w)

theorem fair (e : Admissible A B D) (d : Calendar) :
    ∃ P : Pulse, Matches P A B D := by
  obtain ⟨s,hs,ha⟩ := checked_one.mp e.first
  obtain ⟨p,hp,hb⟩ := checked_two.mp e.second
  obtain ⟨q,hq,hd⟩ := checked_two.mp e.third
  let W : Worker := ⟨Cursor.reject p,Cursor.reject q,s,
    Cursor.total hp,Cursor.total hq,hs⟩
  refine ⟨W.run d,fun w => ?_⟩
  obtain ⟨h,hl,hr⟩ := W.correct d w
  refine ⟨h.trans (ha w).symm,?_,?_⟩
  · rw [hl,Worker.count]
    exact ⟨fun z => z.elim (fun y => (e.inclusion w ((ha w).mpr y)).1)
       (fun y => (hb w).mpr ((Cursor.finite p w).mp y)),
       fun y => .inr ((Cursor.finite p w).mpr ((hb w).mp y))⟩
  · rw [hr,Worker.count]
    exact ⟨fun z => z.elim (fun y => (e.inclusion w ((ha w).mpr y)).2)
       (fun y => (hd w).mpr ((Cursor.finite q w).mp y)),
       fun y => .inr ((Cursor.finite q w).mpr ((hd w).mp y))⟩

theorem fair_table (e : Admissible A B D) (d : Calendar) :
    ∃ (P : Pulse) (M : Binary.Program), Pulse.realizes M P ∧ Matches P A B D := by
  obtain ⟨P,h⟩ := fair e d
  obtain ⟨M,u⟩ := P.table
  exact ⟨P,M,u,h⟩

/-- A sufficient *physical* contract for the predicate classification.
It only speaks about one clean-tape table computing the successive
symbols of a legal serial stream. Neither exact counts, known periods,
guard size, compiler effectivity nor a scheduling theorem is assumed. -/
def SupportsTests (L : Line) :=
  ∀ (P : Pulse) (M : Binary.Program), Pulse.realizes M P →
  ∃ a, ∀ w, let g := L.G (code a (rankBits w))
            (EP g ↔ (P.stats w).halt) ∧ (Bounded g ↔ (P.stats w).u.finite) ∧
              (EP (Loss g) ↔ (P.stats w).v.finite)

theorem fair_classification (h : SupportsTests L) :
    (∃ r, Subprogression L r ∧ Represents (physicalFamily L r) A B D) ↔
    Admissible A B D := by
  constructor
  · rintro ⟨r,⟨hr,_⟩,he⟩
    exact necessary (slot_ready L.U hr 4) he
  · intro e
    obtain ⟨P,M,hm,q⟩ := fair_table e unitClock
    obtain ⟨a,ha⟩ := h P M hm
    exact ⟨fun x => L.pos (code a x),⟨(L.physical a).1,fun x => ⟨code a x,rfl⟩⟩,
      fun w => (ha w).1.trans (q w).1, fun w => (ha w).2.1.trans (q w).2.1,
      fun w => (ha w).2.2.trans (q w).2.2⟩

end Moving.Serial
