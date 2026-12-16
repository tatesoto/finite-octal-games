import MovingTicket
import MovingLarge

/-! One common total, clean-tape transition table for the source side
of the entire numerical classification. Only its *physical simulation*
by the proposed universal line remains a hypothesis. -/
namespace Moving.Registry
open StopOctal Binary Effective Serial
open StopOctal.Second.Universal (unrank)

def enumeration (P : Plan) := fun e => P.stats (unrank e)
def outcomes (P : Pulse) := fun e => P.stats (unrank e)

theorem universal_plan : ∃ Q : Plan, Universal (enumeration Q) := by
  obtain ⟨p,hp,hq⟩ := master
  refine ⟨registry p hp,fun P => ?_⟩
  obtain ⟨a,ha⟩ := hq P
  exact ⟨a,fun w => equal hp ha w⟩

theorem one_table :
    ∃ (Q : Pulse) (M : Binary.Program), Pulse.realizes M Q ∧ Universal (outcomes Q) := by
  obtain ⟨P,hP⟩ := universal_plan
  have e : ∃ R, ExactPlan R P.halt (fun w => (P.stats w).u) (fun w => (P.stats w).v) :=
    ⟨P,fun _ => Iff.rfl,fun _ => rfl,fun _ => rfl⟩
  obtain ⟨Q,M,hM,he⟩ := quantitative.mpr (exact_plan.mp e)
  have eq : outcomes Q=enumeration P := by
    funext i
    exact same_stats (he _).1 (he _).2.1 (he _).2.2
  exact ⟨Q,M,hM,eq.symm ▸ hP⟩

def Classifies (L : Line) :=
  (∀ A B D, (∃ r, Subprogression L r ∧ Represents (physicalFamily L r) A B D) ↔
      Admissible A B D) ∧
  (∀ A u v, (∃ f, Affine f ∧ L.Exact f A u v) ↔ Prescribable A u v) ∧
  ∃ a, Degrees.allComplete (L.family (code a)) ∧
    Degrees.OftenLate (SG (L.family (code a))) ∧
    Degrees.OftenLate (fun w => Loss (SG (L.family (code a)) w))

theorem sufficient {P : Pulse} {L : Line} (h : Universal (outcomes P))
    (g : Physical L (outcomes P)) : Classifies L :=
  ⟨fun _ _ _ => fair_classification (interchangeable.mpr (g.implements h)).tests,
    fun _ _ _ => Line.exact_classification g h,Degrees.complete_progression g h⟩

/-- The machine is fixed before the line L is chosen. No premise asks
for a program coding scheme or a scheduler that realizes all profiles. -/
theorem one_source :
    ∃ (Q : Pulse) (M : Binary.Program), Pulse.realizes M Q ∧ Universal (outcomes Q) ∧
      ∀ L, Physical L (outcomes Q) → Classifies L := by
  obtain ⟨P,M,hM,h⟩ := one_table
  exact ⟨P,M,hM,h,fun _ => sufficient h⟩

end Moving.Registry
