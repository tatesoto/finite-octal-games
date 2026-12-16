import TransducerHierarchy

/-! Uniform subroutine closure is equivalent to ordinary clean tape
transduction. A semidecidable language and its complement each lie
in the second level, without appealing to a hierarchy assumption. -/
namespace StopOctal.Transducer
open Binary Steps Listed Assembler

open Effective

def Uniform (f : Bits → Bits) :=
  ∀ {X : Type} {C : Context X} {u : X → Bits}, Effective.Computes C u →
    Effective.Computes C (fun x => f (u x))

theorem uniform_iff (f : Bits → Bits) : Computes f ↔ Uniform f :=
  ⟨fun h _ _ _ hu => h.apply hu,fun h => of_effective (h (input_value id))⟩

theorem uniform_reduction (A B : Bits → Prop) :
    ReducesTo A B ↔ ∃ f : Bits → Bits, Uniform f ∧ ∀ w, A w ↔ B (f w) :=
  exists_congr fun f => and_congr_left' (uniform_iff f)

theorem promotes {A : Bits → Prop} (h : SigmaOne A) :
    SigmaTwo A ∧ SigmaTwo (fun w => ¬A w) := by
  obtain ⟨p,hp,h⟩ := h
  have hf := fields (input_value (id : Bits → Bits))
  let j := fun w => pair (base (base w)) (num (stageNo w))
  have hj : Effective.Computes (inputCtx id) j := (fields hf.1).1.pair hf.2
  constructor
  · refine ⟨fun w => p (base w),of_effective (Computes.apply hp hf.1),fun w => ?_⟩
    have e (u : Bits) (n : Nat) : base (pair u (num n))=u := (decode_arg u n).1
    simp only [e,forall_const,h]
  · refine ⟨fun w => !p (j w),of_effective (Computes.apply hp.neg hj),fun w => ?_⟩
    have e (k n : Nat) : j (pair (pair w (num k)) (num n))=pair w (num n) := by
      simp only [j,(decode_arg (pair w (num k)) n).1,(decode_arg w k).1,
        (decode_arg (pair w (num k)) n).2]
    simp [e,h]

def OneComplete (L : Bits → Prop) :=
  SigmaOne L ∧ ¬SigmaOne (fun b => ¬L b) ∧
    ∀ A : Bits → Prop, SigmaOne A ↔ ReducesTo A L

def TwoComplete (L : Bits → Prop) :=
  SigmaTwo L ∧ ¬SigmaTwo (fun b => ¬L b) ∧
    ¬SigmaOne L ∧ ¬SigmaOne (fun b => ¬L b) ∧
    ∀ A : Bits → Prop, SigmaTwo A ↔ ReducesTo A L

theorem identity (A : Bits → Prop) : ReducesTo A A :=
  ⟨id,of_effective (input_value id),fun _ => Iff.rfl⟩

theorem complete_one (L : Bits → Prop)
    (all : ∀ A, SigmaOne A ↔ ReducesTo A L)
    (strict : ¬SigmaOne (fun b => ¬L b)) : OneComplete L :=
  ⟨(all L).mpr (identity L),strict,all⟩

theorem complete_two (L : Bits → Prop)
    (all : ∀ A, SigmaTwo A ↔ ReducesTo A L)
    (strict : ¬SigmaTwo (fun b => ¬L b)) : TwoComplete L :=
  ⟨(all L).mpr (identity L),strict,fun h => strict (promotes h).2,
    fun h => strict (promotes h).1,all⟩

end StopOctal.Transducer

