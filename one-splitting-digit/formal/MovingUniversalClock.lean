import MovingDilate

/-! One physical interface for a single named source, including
time-sensitive statements. No effective enumeration of total machines
or hypothesis of universal scheduling is used. -/
namespace Moving.Lookup
open StopOctal Binary Serial Registry
open StopOctal.Second.Universal (unrank)

def Preserves (Q : Pulse) :=
  ∀ P : Pulse, ∃ a, ∀ w, ∃ f, Sim P w Q (Registry.source a w) f

theorem table :
    ∃ (Q : Pulse) (M : Binary.Program), Pulse.realizes M Q ∧ Preserves Q := by
  obtain ⟨p,hp,h⟩ := all_names
  obtain ⟨M,hm⟩ := (universal p hp).table
  refine ⟨universal p hp,M,hm,fun P => ?_⟩
  obtain ⟨a,ha⟩ := h P
  exact ⟨a,expands hp ha⟩

variable {Q : Pulse} {L : Line}

theorem Preserves.universal (h : Preserves Q) : Universal (outcomes Q) := by
  intro R
  have e : ∃ R', ExactPlan R' R.halt (fun w => (R.stats w).u) (fun w => (R.stats w).v) :=
    ⟨R,fun _ => Iff.rfl,fun _ => rfl,fun _ => rfl⟩
  obtain ⟨P,_,_,he⟩ := quantitative.mpr (exact_plan.mp e)
  obtain ⟨a,ha⟩ := h P
  refine ⟨a,fun w => ?_⟩
  obtain ⟨_,hf⟩ := ha w
  exact hf.equal.trans (same_stats (he w).1 (he w).2.1 (he w).2.2)

/-- This is an explicit remaining interface, NOT an existence assertion.
Here e is a single natural-number input for the universal source. -/
def OnePhysical (L : Line) (Q : Pulse) :=
  Physical L (outcomes Q) ∧ ∀ e,
    Timed Q (unrank e) L.a.floor (L.G e)
      (diff L.reference (Loss (L.G e)) (L.a.T (L.s e)))

theorem Preserves.timed (h : Preserves Q) (g : OnePhysical L Q) : TimedSupports L := by
  intro P _ _
  obtain ⟨a,ha⟩ := h P
  refine ⟨a,fun w => ?_⟩
  obtain ⟨_,hf⟩ := ha w
  let i := code a (Effective.rankBits w)
  have eq : outcomes Q i=P.stats w := hf.equal
  exact ⟨eq ▸ g.1.events i,hf.timed (g.2 i)⟩

/-- All reductions, including arbitrary slow computable rates, use
the *same* table. A compiler must only preserve its event stream, not
establish universality itself. -/
theorem one_timed_source :
    ∃ (Q : Pulse) (M : Binary.Program), Pulse.realizes M Q ∧ Preserves Q ∧
      Universal (outcomes Q) ∧
      ∀ L, OnePhysical L Q → Classifies L ∧ TimedSupports L := by
  obtain ⟨Q,M,hM,h⟩ := table
  exact ⟨Q,M,hM,h,h.universal,fun _ g =>
    ⟨sufficient h.universal g.1,h.timed g⟩⟩

end Moving.Lookup

namespace Moving

/-- Equivalence of the two printed forms of the physical height law.
Only one record is needed. -/
theorem Compiled.reduced {a : Parameters} {s : Nat} {V : Signals} {g : Nat → Nat}
    {p : Nat → Prop} (b : Compiled a s V g p) (h : ∃ n, V.recs n) :
    Height 13 g (packing s V.recs) := by
  obtain ⟨n,hn⟩ := h
  have hs : (packing s V.recs).has 1 :=
    ⟨fun _ => n,fun _ _ => hn,fun _ _ e e' => False.elim (by omega)⟩
  intro k
  rw [b.height]
  exact ⟨fun e => e.elim (fun h' => ⟨1,hs,by omega⟩) id, .inr⟩

end Moving
