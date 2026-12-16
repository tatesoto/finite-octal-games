import MovingUpper

/-! Independent source languages for the tagged completeness corollary.
An interpreter is built with the earlier bounded tape simulator and
ordinary semidecision. No oracle, separation axiom or result about other
octal families is invoked. -/
namespace Moving.Degrees
open StopOctal Binary Effective
open StopOctal.Transducer (SigmaOne SigmaTwo ReducesTo OneComplete TwoComplete)
open StopOctal.Second (arg naming)

variable {A B D : Bits → Prop}

theorem pull_one (h : ReducesTo A B) (hb : SigmaOne B) : SigmaOne A := by
  obtain ⟨p,hp,he⟩ := checked_one.mp hb
  obtain ⟨f,hf,e⟩ := h
  exact checked_one.mpr ⟨fun w => p (f w),fun hw ht => hp (hf.apply hw) ht,
    fun w => (e w).trans (he _)⟩

theorem pull_two (h : ReducesTo A B) (hb : SigmaTwo B) : SigmaTwo A := by
  obtain ⟨p,hp,he⟩ := checked_two.mp hb
  obtain ⟨f,hf,e⟩ := h
  exact checked_two.mpr ⟨fun w => p (f w),fun hw hi hj => hp (hf.apply hw) hi hj,
    fun w => (e w).trans (he _)⟩

theorem neg (h : ReducesTo A B) : ReducesTo (fun w => ¬A w) (fun w => ¬B w) := by
  obtain ⟨f,hf,e⟩ := h
  exact ⟨f,hf,fun x => not_congr (e x)⟩

theorem chain (h : ReducesTo A B) (k : ReducesTo B D) : ReducesTo A D := by
  obtain ⟨f,hf,e⟩ := h
  obtain ⟨g,hg,r⟩ := k
  exact ⟨fun x => g (f x),hg.comp hf,fun x => (e x).trans (r _)⟩

theorem hard_one (h : OneComplete A) (hAB : ReducesTo A B) (hb : SigmaOne B) :
    OneComplete B :=
  Transducer.complete_one _ (fun X => ⟨fun he => chain ((h.2.2 X).mp he) hAB,
    fun e => pull_one e hb⟩) (fun hn => h.2.1 (pull_one (neg hAB) hn))

theorem hard_two (h : TwoComplete A) (hAB : ReducesTo A B) (hb : SigmaTwo B) :
    TwoComplete B :=
  Transducer.complete_two _ (fun X => ⟨fun he => chain ((h.2.2.2.2 X).mp he) hAB,
    fun e => pull_two e hb⟩) (fun hn => h.2.1 (pull_two (neg hAB) hn))

def name (z : Binary.Program × Bits) := pair (Source.name z.1) z.2

theorem interpreter :
    ∃ U : Binary.Program, ∀ (T : Binary.Program) w,
      Accepts U (pair (Source.name T) w) ↔ Accepts T w := by
  let run (z : Binary.Program × Bits) (n : Nat) :=
    Second.reports (Source.loadedOne z.1 z.2) (2*z.2.length+(n+1))
  have hh : Computes (stageCtx name) (fun y => pair (Source.name y.1.1) y.1.2) :=
    (input_value name).lift num 1
  have tab : Source.Data (stageCtx name) (fun y => y.1.1) :=
    Second.Universal.table (first_pair hh)
  have hw := second_pair hh
  have hn : Number (stageCtx name) Prod.snd := current _ _ _
  have ht : Boolean (stageCtx name) (fun y => run y.1 y.2) :=
    Second.Dynamic.report_ready (Source.observed tab hw)
      (((numer _ 2).mul (Source.length_bits hw)).add hn.inc)
  obtain ⟨U,hU⟩ := search name run ht
  refine ⟨U,fun T w => (hU (T,w)).trans ?_⟩
  rw [Accepts,ZipTape.halts]
  apply exists_congr
  intro n
  dsimp only [run,Second.reports,Source.loadedOne]
  rw [←input_length T w,Partial.report_at,Second.Dynamic.run_test]

theorem interpreter2 :
    ∃ U : Binary.Program, ∀ (T : Binary.Program) w k,
      Accepts U (arg (pair (Source.name T) w) k) ↔ Accepts T (arg w k) := by
  obtain ⟨U,hU⟩ := interpreter
  let nm (x : (Binary.Program × Bits) × Nat) := arg (name x.1) x.2
  have h : Computes (inputCtx nm)
      (fun x => pair (pair (Source.name x.1.1) x.1.2) (num x.2)) := input_value nm
  obtain ⟨D,hD⟩ := ZipTape.preimage nm
    ((first_pair (first_pair h)).pair ((second_pair (first_pair h)).pair (second_pair h))) U
  exact ⟨D,fun T w k => (hD ((T,w),k)).trans (hU T (arg w k))⟩

theorem complete_source_one : ∃ A, OneComplete A := by
  obtain ⟨U,hU⟩ := interpreter
  have hu : SigmaOne (Accepts U) := (Transducer.sigma_one _).mpr ⟨U,fun _ => Iff.rfl⟩
  refine ⟨Accepts U,Transducer.complete_one _ (fun B => ⟨?_,fun h => pull_one h hu⟩) ?_⟩
  · intro h
    obtain ⟨T,hT⟩ := (Transducer.sigma_one _).mp h
    exact ⟨fun w => pair (Source.name T) w,
      Transducer.of_effective ((constant _ _).pair (input_value id)),
      fun w => (hT w).symm.trans (hU T w).symm⟩
  · intro n
    obtain ⟨D,hD⟩ := (Transducer.sigma_one _).mp n
    obtain ⟨T,hT⟩ := ZipTape.preimage id ((input_value id).pair (input_value id)) D
    let w := Source.name T
    have h : Accepts U (pair w w) ↔ ¬Accepts U (pair w w) :=
      (hU T w).trans ((hT w).trans (hD _))
    exact (fun f => f (h.mpr f)) (fun x => h.mp x x)

theorem complete_source_two : ∃ B, TwoComplete B := by
  obtain ⟨U,hU⟩ := interpreter2
  let L := fun b => ∃ k, ¬Accepts U (arg b k)
  have hu : SigmaTwo L := (Transducer.sigma_two _).mpr ⟨U,fun _ => Iff.rfl⟩
  refine ⟨L,Transducer.complete_two _ (fun B => ⟨?_,fun h => pull_two h hu⟩) ?_⟩
  · intro h
    obtain ⟨T,hT⟩ := (Transducer.sigma_two _).mp h
    exact ⟨fun w => pair (Source.name T) w,
      Transducer.of_effective ((constant _ _).pair (input_value id)),
      fun w => (hT w).trans (exists_congr (fun k => not_congr (hU T w k).symm))⟩
  · intro n
    obtain ⟨D,hD⟩ := (Transducer.sigma_two _).mp n
    have hh : Computes (inputCtx naming) (fun p => pair p.1 (num p.2)) := input_value naming
    have hw := first_pair hh
    obtain ⟨T,hT⟩ := ZipTape.preimage naming ((hw.pair hw).pair (second_pair hh)) D
    let w := Source.name T
    have h : L (pair w w) ↔ ¬L (pair w w) := (exists_congr fun k =>
      not_congr ((hU T w k).trans (hT (w,k)))).trans (hD (pair w w)).symm
    exact (fun f => f (h.mpr f)) (fun x => h.mp x x)

end Moving.Degrees
