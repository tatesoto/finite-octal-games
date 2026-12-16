import XOneTime
import XConcreteSource

set_option autoImplicit false

/-! The one-head transducer applied to the physical-interface reduction.
Only the physical port, its radix inequalities and its selection law
are hypotheses. In particular there is no machine-equivalence axiom or
unspecified notion of logspace computation. -/
namespace FixedOctal.OneHead
open StopOctal FixedOctal Bits Standard

theorem reduce_word_inj {name x y : Word} {a b : Nat}
    (h : Mass.reduce name x a = Mass.reduce name y b) : x = y := by
  simp only [Mass.reduce,List.cons.injEq,true_and] at h
  rw [List.append_assoc,List.append_assoc] at h
  have e := List.append_inj_right h rfl
  have d := congrArg Mass.extract e
  rw [Mass.extract_record,Mass.extract_record,Option.some.injEq,Prod.mk.injEq] at d
  exact d.1

def Hard (L : Word → Prop) : Prop :=
  ∀ f, Standard.EXP f → ∃ F : Word → Word,
    PolyLogSpace F ∧ (∀ x y,F x=F y → x=y) ∧
    (∀ w, Bits.Valid (F w) ∧ (L (F w) ↔ f w=true))

variable {ed : Edits} {c Z J : Nat} {S : Nat → Prop}
    (P : Port ed Z J S) (hc : 0<c) (hj : 65*J<FixedOctal.Block.Q c)
    (hz : Z<FixedOctal.Block.Q c)
    (b : Nat) (hS : Port.Selects c S (fun w => Mass.lang strict b w=true))
include P hc hj hz b hS

theorem reduce_game {f : Word → Bool} (h : Standard.EXP f) :
    ∃ F : Word → Word, LogSpace F ∧ PolyLogSpace F ∧ (∀ x y, F x=F y → x=y) ∧
      ∀ w, Bits.Valid (F w) ∧
        (FixedOctal.Wins (ed.rules true true) (F w) ↔ f w=true) ∧
        (FixedOctal.Loses (ed.rules true true) (F w) ↔ f w=false) := by
  rcases h with ⟨C,d,D,hD⟩
  let F := fun w => FixedOctal.Block.encode c Z J (completeInput D C d w)
  have p : Stream.Prints 0
      (Stream.octalReduction (Binary.encode (accepting D)) d C c Z J) F :=
    Stream.octalReduction_print _ _ _ _ _ _
  refine ⟨F,of_prints p,poly_of_prints p,?_,?_⟩
  · intro x y hxy
    exact reduce_word_inj (FixedOctal.Block.encode_inj hc P.scale_pos hj hxy)
  · intro w
    refine ⟨FixedOctal.Block.canonical_encode P.scale_pos _,?_⟩
    have r := P.reduction hc hj hz hS (completeInput D C d w)
    rw [completeInput_law f D hD b w] at r
    simpa only [F,Bool.not_eq_true] using r

theorem hard_pair :
    Hard (FixedOctal.Wins (ed.rules true true)) ∧
    Hard (FixedOctal.Loses (ed.rules true true)) := by
  constructor
  · intro f hf
    obtain ⟨F,_,p,i,r⟩ := reduce_game P hc hj hz b hS hf
    exact ⟨F,p,i,fun w => ⟨(r w).1,(r w).2.1⟩⟩
  · intro f hf
    obtain ⟨F,_,p,i,r⟩ := reduce_game P hc hj hz b hS hf.compl
    exact ⟨F,p,i,fun w => ⟨(r w).1,by simpa using (r w).2.2⟩⟩

end FixedOctal.OneHead
