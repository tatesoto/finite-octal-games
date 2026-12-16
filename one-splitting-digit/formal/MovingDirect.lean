import MovingWait

/-! The direct fair-rejection program and the one-payment program give
complete normal forms already for ordinary clean-tape transducers.
The game step is still conditional. The original numerical interface
and the serial one have exactly the same strength. -/
namespace Moving.Serial
open StopOctal Binary Effective

variable {A B D : Bits → Prop} {u v : Profile} {L : Line}

theorem finite_ce {p : Test} (hp : Checks p) :
    Transducer.SigmaTwo (fun w => (size (fun i => p w i=true)).finite) := by
  apply checked_two.mpr
  refine ⟨fun w k t => !(decide (k≤t) && p w t),fun hw hk ht =>
    ((hk.le ht).conj (hp hw ht)).neg,fun w => ?_⟩
  rw [packing_finite]
  apply exists_congr
  intro k
  apply forall_congr'
  intro i
  simp
  exact ⟨fun h => (Nat.lt_or_ge i k).imp_right h,fun h he => h.resolve_left (Nat.not_lt.mpr he)⟩

theorem pulse_profile (P : Pulse) (e : Matches P A B D) :
    Admissible A B D := by
  have h1 : (fun w => (P.stats w).u.finite)=B := funext fun w => propext (e w).2.1
  have h2 : (fun w => (P.stats w).v.finite)=D := funext fun w => propext (e w).2.2
  refine ⟨checked_one.mpr ⟨P.H,P.hh,fun w => (e w).1.symm⟩,
    h1 ▸ (show Transducer.SigmaTwo (fun w => (P.stats w).u.finite) from finite_ce P.hr),
    h2 ▸ (show Transducer.SigmaTwo (fun w => (P.stats w).v.finite) from finite_ce P.hd),?_⟩
  intro w h
  have z := (P.stats w).stopped ((e w).1.mpr h)
  exact ⟨(e w).2.1.mp z.1,(e w).2.2.mp z.2⟩

theorem ordinary :
    (∃ (P : Pulse) (M : Binary.Program), Pulse.realizes M P ∧ Matches P A B D) ↔
    Admissible A B D :=
  ⟨fun ⟨P,_,_,e⟩ => pulse_profile P e,fun h => fair_table h unitClock⟩

theorem pulse_exact (P : Pulse) (e : ExactPulse P A u v) :
    Prescribable A u v := by
  have hj : Joint A u v := by
    refine ⟨P.H,fun w => hits (P.R w),fun w => hits (P.D w),P.hh,
      Hits.ready P.hr,Hits.ready P.hd,fun w => (e w).1.symm,fun w t ht => ?_⟩
    rw [←(e w).2.1,←(e w).2.2]
    constructor
    · apply Hits.final
      intro i hi hl
      rcases Nat.eq_or_lt_of_le hi with rfl|h
      · exact (P.unique w _).2.1 hl ht
      · exact Bool.noConfusion (hl.symm.trans (P.last w t i ht h).1)
    · apply Hits.final
      intro i hi hl
      rcases Nat.eq_or_lt_of_le hi with rfl|h
      · exact (P.unique w _).2.2 hl ht
      · exact Bool.noConfusion (hl.symm.trans (P.last w t i ht h).2.1)
  obtain ⟨ha,hb,hc⟩ := synchronized.mp hj
  exact ⟨ha,⟨tally P.R P.hr,fun w => (tally_total P.hr w).trans (e w).2.1⟩,
    ⟨tally P.D P.hd,fun w => (tally_total P.hd w).trans (e w).2.2⟩,hb,hc⟩

theorem quantitative :
    (∃ (P : Pulse) (M : Binary.Program), Pulse.realizes M P ∧ ExactPulse P A u v) ↔
    Prescribable A u v :=
  ⟨fun ⟨P,_,_,e⟩ => pulse_exact P e,fun h => waiting_table h unitClock⟩

theorem same_stats {p q : Stats} (a : p.halt ↔ q.halt) (b : p.u=q.u) (c : p.v=q.v) :
    p=q := by
  cases p; cases q
  simp only at a b c
  congr 1
  exact propext a

/-- Neither the timestamp nor the order of different payments is
observable through the old numerical contract. No loss of scope. -/
theorem interchangeable : Supports L ↔ Implements L := by
  constructor
  · intro hs P
    have hp : ∃ Q, ExactPlan Q P.halt (fun w => (P.stats w).u) (fun w => (P.stats w).v) :=
      ⟨P,fun _ => Iff.rfl,fun _ => rfl,fun _ => rfl⟩
    obtain ⟨Q,M,hM,h⟩ := quantitative.mpr (exact_plan.mp hp)
    obtain ⟨a,ha⟩ := hs Q M hM
    refine ⟨a,fun w => ?_⟩
    have eq : Q.stats w=P.stats w := same_stats (h w).1 (h w).2.1 (h w).2.2
    rw [←eq]
    exact ha w
  · intro hs P _ _
    have hp : ExactPulse P (fun w => (P.stats w).halt)
        (fun w => (P.stats w).u) (fun w => (P.stats w).v) := fun _ => ⟨Iff.rfl,rfl,rfl⟩
    obtain ⟨Q,ha,hu,hv⟩ := exact_plan.mpr (pulse_exact P hp)
    obtain ⟨a,h⟩ := hs Q
    refine ⟨a,fun w => ?_⟩
    have eq : Q.stats w=P.stats w := same_stats (ha w) (hu w) (hv w)
    rw [←eq]
    exact h w

end Moving.Serial
