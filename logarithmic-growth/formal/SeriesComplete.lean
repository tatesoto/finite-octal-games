import SeriesMachine
import OutcomeUpper

namespace StopOctal.One17
open Binary WordCode Raw Effective Second
variable {H : Nat → Rules} {F : Nat → Nat} {N M I : Nat}

def WinningProblem (o : OctalWord) := EventuallyPeriodic (Loss (parse o))

def Outcome (b : Bits) := ∃ o : OctalWord, emit o=b ∧ WinningProblem o

theorem on_raw (o : OctalWord) : Outcome (emit o) ↔ WinningProblem o := by
  constructor
  · rintro ⟨v,hv,h⟩; exact emit_injective hv ▸ h
  · exact fun h => ⟨o,rfl,h⟩

theorem outcome_eq : Outcome=language := by
  funext b
  apply propext
  apply exists_congr
  intro o
  apply and_congr_right
  intro _
  unfold WinningProblem WordLossEP Loss
  rw [one_heap]

theorem upper : SigmaTwo Outcome := outcome_eq.symm ▸ Second.upper

theorem Series.parses (s : Series H F N M I) (T : Binary.Program) (w : Bits) :
    parse (Marked.literal (coded H) T w)=coded H (Marked.portNo T w) :=
  s.port.parse_eq s.clean (Marked.port_pos T w)

theorem on_literal (s : Series H F N M I) (U : Universal H)
    (T : Binary.Program) (w : Bits) :
    WinningProblem (Marked.literal (coded H) T w) ↔ ∃ k, ¬Accepts T (arg w k) := by
  unfold WinningProblem
  rw [s.parses T w];exact U T w

def ByPort (H : Nat → Rules) (A : Bits → Prop) :=
  ∃ T : Binary.Program,
    (∀ {X : Type} {C : Context X} {u : X → Bits}, Computes C u →
      Computes C (fun x => emit (Marked.literal (coded H) T (u x)))) ∧
    (∀ {u v : Bits}, emit (Marked.literal (coded H) T u)=emit (Marked.literal (coded H) T v) → u=v) ∧
    ∀ w, A w ↔ WinningProblem (Marked.literal (coded H) T w)

/-- The same fixed family of finite games realizes every second-level predicate. -/
theorem complete : ∃ H F N M I, Series H F N M I ∧
    ∀ A : Bits → Prop, SigmaTwo A ↔ ByPort H A := by
  obtain ⟨H,F,N,M,I,s,U⟩ := universal
  refine ⟨H,F,N,M,I,s,fun A => ⟨?_,?_⟩⟩
  · rintro ⟨T,hT⟩
    exact ⟨T,s.port.reflects T hT (on_literal s U T)⟩
  · rintro ⟨T,_,_,hT⟩
    exact ⟨T,fun w => (hT w).trans (on_literal s U T w)⟩

end StopOctal.One17
