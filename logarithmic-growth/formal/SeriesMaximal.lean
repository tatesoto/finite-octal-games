import SeriesWords
import MarkedDense

namespace StopOctal.One17
open Binary WordCode Raw Effective Second Second.Universal
open StopOctal.Marked (FullStride DistinctWindows)

variable {u : OctalWord} {P M : Nat} {A L D K : Bits → Prop}

def HardOne (L D : Bits → Prop) :=
  ∀ A : Bits → Prop, Transducer.SigmaTwo A → InjectsInto A L D

theorem inj_comp (ha : InjectsInto A L K) (hb : InjectsInto L D (fun _ => True)) :
    InjectsInto A D (fun _ => True) := by
  obtain ⟨f,hf,hi,he⟩ := ha
  obtain ⟨g,hg,hj,hb⟩ := hb
  exact ⟨_,hg.comp hf,fun {_ _} h => hi (hj h),
    fun w => ⟨trivial,(he w).2.trans (hb _).2⟩⟩

theorem raw_injections : HardOne Outcome (fun _ => True) := by
  obtain ⟨H,F,N,M,I,s,U⟩ := universal
  intro A h
  obtain ⟨f,hf,hi,he⟩ := literal_hard s U (raw_samples s) h
  exact ⟨f,hf,hi,fun w => ⟨trivial,(he w).2⟩⟩

theorem packed_dense : ∃ A, Transducer.TwoComplete A ∧ HardOne A (fun _ => True) ∧
    FullStride (fun n => A (unrank n)) 1 := by
  obtain ⟨yes,hy⟩ := Marked.Dense.has_yes raw_complete.2.2.1
  obtain ⟨no,hn⟩ := Marked.Dense.has_yes raw_complete.2.2.2.1
  refine ⟨_,Marked.Dense.complete raw_complete yes no,?_,Marked.Dense.full hy hn⟩
  intro L hL
  apply inj_comp (raw_injections L hL)
  refine ⟨_,Marked.Dense.encode_ready,?_,
    fun w => ⟨trivial,Marked.Dense.forward _ yes no w⟩⟩
  intro u v h
  have he := congrArg (Marked.Dense.decodeWord yes no) h
  rwa [Marked.Dense.inverse,Marked.Dense.inverse] at he

theorem cover (ha : Transducer.SigmaTwo A) :
    ∃ u M, Controlled u M ∧ A=traceBits u (M*C) := by
  obtain ⟨u,M,hc,h⟩ := (spectrum A).mp ha
  refine ⟨u,M,hc,?_⟩
  funext w;apply propext
  unfold traceBits trace
  rw [h]
  exact ⟨fun ha n hn => by rw [←tickIndex_inj hn,unrank_rank];exact ha,
    fun ha => by simpa only [unrank_rank] using ha _ rfl⟩

theorem trace_injective (u : OctalWord) (hp : 0<P) {x y : Bits}
    (h : emit (rulerWord u P (tickIndex (rankBits x))) =
         emit (rulerWord u P (tickIndex (rankBits y)))) : x=y := by
  have hl := congrArg List.length (emit_injective h)
  simp only [rulerWord,List.length_append,List.length_replicate,List.length_singleton] at hl
  exact rankBits_inj (tickIndex_inj (Nat.eq_of_mul_eq_mul_right hp (by omega)))

theorem traced (u : OctalWord) (P : Nat) :
    Transducer.ReducesTo (traceBits u P) (restricted u P) := by
  refine ⟨_,trace_ready u P,fun w => ?_⟩
  rw [restricted,on_raw]
  exact (and_iff_right (show cylinder u P _ from ⟨_,rfl⟩)).symm

theorem trace_transfers (hp : 0<P) (ht : Transducer.TwoComplete (traceBits u P))
    (hh : HardOne (traceBits u P) (fun _ => True)) :
    Transducer.TwoComplete (restricted u P) ∧ HardOne (restricted u P) (cylinder u P) := by
  have hr := (Transducer.sigma_two _).mpr (restricted_upper u hp)
  refine ⟨Marked.Dense.transport ht (traced u P) ((ht.2.2.2.2 _).mp hr),?_⟩
  intro A hA
  obtain ⟨f,hf,hi,he⟩ := hh A hA
  refine ⟨_,(trace_ready u P).comp hf,fun {_ _} h => hi (trace_injective u hp h),
    fun w => ⟨⟨_,rfl⟩,(he w).2.trans ?_⟩⟩
  rw [restricted,on_raw]
  exact (and_iff_right (show cylinder u P _ from ⟨_,rfl⟩)).symm

/-- Two very different statistics for the SAME regular family.
The full truth word, indexed by number of padding blocks, has only L+1
possible length-L factors after L. On the fixed exponentially spaced
indices tickIndex, every binary word of length L occurs arbitrarily
late. Both the regular raw language and its sampled-index version are
second-level complete, even under injective reductions. -/
theorem maximal : ∃ u M, Controlled u M ∧
    Transducer.TwoComplete (restricted u (M*C)) ∧ HardOne (restricted u (M*C)) (cylinder u (M*C)) ∧
    Transducer.TwoComplete (traceBits u (M*C)) ∧ HardOne (traceBits u (M*C)) (fun _ => True) ∧
    SparseTail (letters u (M*C)) ∧ FullStride (trace u (M*C)) 1 ∧
    ∀ L B, DistinctWindows (trace u (M*C)) L B (2^L) := by
  obtain ⟨A,hA,ha,hf⟩ := packed_dense
  obtain ⟨u,M,hc,rfl⟩ := cover hA.1
  have hh : FullStride (trace u (M*C)) 1 := by
    simpa only [traceBits,rank_unrank] using hf
  obtain ⟨ht,hl⟩ := trace_transfers (Nat.mul_pos hc.2.1 (by decide : 0<C)) hA ha
  exact ⟨u,M,hc,ht,hl,hA,ha,sparse_tail hc hh,hh,fun L B => by
    simpa only [Nat.div_one] using hh.windows L B⟩

end StopOctal.One17
