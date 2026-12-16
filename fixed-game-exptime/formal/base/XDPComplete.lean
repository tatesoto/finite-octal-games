import XTapeReduction
import XDPE

/-! Upper and lower bounds in the same concrete machine model.
Only the physical port / signal side of the reduction remains as input. -/
set_option autoImplicit false
namespace FixedOctal.OneHead.Physical
open StopOctal Steps Listed FixedOctal Bits Standard

/-- A single-tape EXP decider and injective one-head logspace reductions. -/
def EXPComplete (L : Word → Prop) : Prop :=
  (∃ f, Standard.EXP f ∧ ∀ w, f w=true ↔ L w) ∧ Hard L

/-- The decider actually meets the narrower single-exponential bound. -/
def SharpComplete (L : Word → Prop) : Prop :=
  (∃ f, Standard.E f ∧ ∀ w, f w=true ↔ L w) ∧ Hard L

theorem SharpComplete.toEXP {L : Word → Prop} (h : SharpComplete L) :
    EXPComplete L := by
  obtain ⟨⟨f,m,s⟩,d⟩ := h
  exact ⟨⟨f,m.toEXP,s⟩,d⟩

variable {ed : Edits} {c Z J : Nat} {S : Nat → Prop}
    (P : Port ed Z J S) (hc : 0<c) (hj : 65*J<FixedOctal.Block.Q c)
    (hz : Z<FixedOctal.Block.Q c)
    (b : Nat) (hS : Port.Selects c S (fun w => Mass.lang strict b w=true))
include P hc hj hz b hS

theorem sharp_pair :
    SharpComplete (Wins (ed.rules true true)) ∧ SharpComplete (Loses (ed.rules true true)) :=
  let d := hard_pair P hc hj hz b hS
  ⟨⟨DP.wins_E _,d.1⟩,⟨DP.loses_E _,d.2⟩⟩

theorem complete_pair :
    EXPComplete (Wins (ed.rules true true)) ∧ EXPComplete (Loses (ed.rules true true)) :=
  let d := sharp_pair P hc hj hz b hS
  ⟨d.1.toEXP,d.2.toEXP⟩

theorem exact_reduction {f : Word → Bool} (h : Standard.EXP f) :
    ∃ F : Word → Word, LogReduction F ∧ (∀ x y,F x=F y → x=y) ∧
      ∀ w, Bits.Valid (F w) ∧
       game (ed.rules true true) (value (F w)) = (if f w then 4 else 0) := by
  rcases h with ⟨C,d,D,hD⟩
  let F := fun w => FixedOctal.Block.encode c Z J (completeInput D C d w)
  have p : Stream.Prints 0
      (Stream.octalReduction (Binary.encode (accepting D)) d C c Z J) F :=
    Stream.octalReduction_print _ _ _ _ _ _
  refine ⟨F,of_prints p,?_,?_⟩
  · intro x y hxy
    exact reduce_word_inj (FixedOctal.Block.encode_inj hc P.scale_pos hj hxy)
  · intro u
    refine ⟨FixedOctal.Block.canonical_encode P.scale_pos _,?_⟩
    have r := P.probe hc hj hz hS (completeInput D C d u)
    apply Eq.trans r
    simp [completeInput_law f D hD b u]

end FixedOctal.OneHead.Physical
