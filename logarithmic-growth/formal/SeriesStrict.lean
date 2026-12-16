import SeriesLanguage

namespace StopOctal.One17
open Binary WordCode Raw Effective Second

/-- A language can be arbitrary *outside* the coded subfamily. -/
def Samples (H : Nat → Rules) (L : Bits → Prop) :=
  ∀ e, 0<e → (L (emit (digits (coded H e))) ↔ EventuallyPeriodic (Loss (coded H e)))

def InjectsInto (A L D : Bits → Prop) :=
  ∃ f : Bits → Bits, Transducer.Computes f ∧
    (∀ {u v}, f u=f v → u=v) ∧ ∀ w, D (f w) ∧ (A w ↔ L (f w))

variable {H : Nat → Rules} {F : Nat → Nat} {N M I : Nat} {L : Bits → Prop}

theorem raw_samples (s : Series H F N M I) : Samples H Outcome := by
  intro e he
  rw [on_raw,WinningProblem,s.port.parse_eq s.clean he]

theorem restricted_samples (s : Series H F N M I) :
    Samples H (restricted (shoulder F N M I) (M*C)) :=
  fun _ he => s.on_member (mark_large he)

theorem literal_hard (s : Series H F N M I) (U : Universal H) (hs : Samples H L)
    {A : Bits → Prop} (h : Transducer.SigmaTwo A) :
    InjectsInto A L (cylinder (shoulder F N M I) (M*C)) := by
  obtain ⟨T,hT⟩ := (Transducer.sigma_two _).mp h
  refine ⟨fun w => emit (Marked.literal (coded H) T w),
    (Transducer.equivalence _).mpr (s.port.single_name T),
    fun {_ _} => s.port.injective T,fun w => ?_⟩
  have he := Marked.port_pos T w
  exact ⟨s.admissible (mark_large he),
    (hT w).trans ((U T w).symm.trans (hs _ he).symm)⟩

/-- Direct diagonal argument. A proposed second-level test of the
complement is evaluated on its own finite transition table as data,
via the effective map w ↦ e = rank(pair(w,w))+1. -/
theorem diagonal (s : Series H F N M I) (U : Universal H) (hs : Samples H L) :
    ¬SigmaTwo (fun b => ¬L b) := by
  rintro ⟨D,hD⟩
  have h : Computes (inputCtx naming) (fun p => pair p.1 (num p.2)) := input_value naming
  have hw := first_pair h
  have hv := s.port.emit_at (hw.pair hw).rank.inc (fun _ => Nat.succ_pos _)
  obtain ⟨T,hT⟩ := ZipTape.preimage naming (hv.pair (second_pair h)) D
  let w := Source.name T
  let b := emit (Marked.literal (coded H) T w)
  have he (k : Nat) : Accepts T (arg w k) ↔ Accepts D (arg b k) := hT (w,k)
  have ha : L b ↔ ∃ k, ¬Accepts T (arg w k) :=
    (hs _ (Marked.port_pos T w)).trans (U T w)
  simp only [he] at ha
  have hn : L b ↔ ¬L b := ha.trans (hD b).symm
  have h0 : ¬L b := fun h => hn.mp h h
  exact h0 (hn.mpr h0)

theorem robust (s : Series H F N M I) (U : Universal H) (hs : Samples H L)
    (hL : SigmaTwo L) : Transducer.TwoComplete L := by
  apply Transducer.complete_two
  · intro A
    constructor
    · intro h
      obtain ⟨f,hf,_,hA⟩ := literal_hard s U hs h
      exact ⟨f,hf,fun w => (hA w).2⟩
    · exact fun h => (Transducer.sigma_two _).mpr (preimage hL h)
  · exact fun h => diagonal s U hs ((Transducer.sigma_two _).mp h)

theorem raw_complete : Transducer.TwoComplete Outcome := by
  obtain ⟨H,F,N,M,I,s,U⟩ := universal
  exact robust s U (raw_samples s) upper

/-- No promise. The input language literally consists of raw triples
encoding a member of u·(0^P)*·2 with an eventually periodic losing word.
All nonmembers of this regular syntax are rejected. -/
theorem regular_complete : ∃ (u : OctalWord) (M : Nat),
    (∃ j, M=2^j) ∧ 0<M ∧
    (∀ t, Facts (parse (rulerWord u (M*C) t)) M) ∧
    Transducer.TwoComplete (restricted u (M*C)) ∧
    ∀ A, Transducer.SigmaTwo A ↔ InjectsInto A (restricted u (M*C)) (cylinder u (M*C)) := by
  obtain ⟨H,F,N,M,I,s,U⟩ := universal
  have hp : 0<M := by have := s.half;omega
  have hu := restricted_upper (shoulder F N M I) (Nat.mul_pos hp (by decide : 0<C))
  have hs := restricted_samples s
  refine ⟨shoulder F N M I,M,s.power,hp,?_,robust s U hs hu,fun A => ⟨literal_hard s U hs,?_⟩⟩
  · intro t
    rw [s.actual]
    exact s.facts _ (by omega)
  · rintro ⟨f,hf,_,ha⟩
    exact (Transducer.sigma_two _).mpr (preimage hu ⟨f,hf,fun w => (ha w).2⟩)

end StopOctal.One17
