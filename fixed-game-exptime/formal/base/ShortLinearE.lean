import XCompiledMass

set_option autoImplicit false

/-! In addition to polynomially long reductions for all of EXP,
the very same two coded targets are complete for E under injective
logspace maps of exactly affine output length. -/
namespace FixedOctal.Mass
open StopOctal Steps Listed FixedOctal Bits Standard OneHead.Physical

def LinearEComplete (L : Word → Prop) : Prop :=
  (∃ f, E f ∧ ∀ w, f w=true ↔ L w) ∧
   ∀ f : Word → Bool, E f →
    ∃ (F : Word → Word) (a b : Nat), LogReduction F ∧ (∀ x y,F x=F y → x=y) ∧
      0<a ∧ ∀ w, (F w).length=a*w.length+b ∧ Valid (F w) ∧ (L (F w) ↔ f w=true)

theorem e_compl {f : Word → Bool} (h : E f) : E (fun w => !f w) := by
  obtain ⟨a,h⟩ := h
  exact ⟨a,flip_time h⟩

variable {ed : Edits} {c Z J : Nat} {S : Nat → Prop} {U : Simulator}
    (u : Coded U) (P : Port ed Z J S) (hc : 0<c)
    (hj : 65*J<FixedOctal.Block.Q c) (hz : Z<FixedOctal.Block.Q c)
    (b : Nat) (hS : Port.Selects c S (Language U b))
include u P hc hj hz b hS

theorem linear_reduce {f : Word → Bool} (h : Standard.E f) :
    ∃ (F : Word → Word) (a k : Nat), LogReduction F ∧ (∀ x y,F x=F y → x=y) ∧
      0<a ∧ ∀ w, (F w).length=a*w.length+k ∧ Valid (F w) ∧
       game (ed.rules true true) (value (F w)) = (if f w then 4 else 0) := by
  rcases h with ⟨C,D,hD⟩
  let name := Binary.encode (accepting D)
  let F := fun w => FixedOctal.Block.encode c Z J (completeInput D C 1 w)
  have p : Stream.Prints 0 (Stream.octalReduction name 1 C c Z J) F :=
    Stream.octalReduction_print _ _ _ _ _ _
  let K := Block.width c
  refine ⟨F,K*(2+C),(canonical (21*J)).length+K*(4+2*name.length+C+2),of_prints p,?_,?_,?_⟩
  · intro x y hxy
    exact OneHead.reduce_word_inj (FixedOctal.Block.encode_inj hc P.scale_pos hj hxy)
  · exact Nat.mul_pos (Nat.mul_pos (by decide) hc) (by omega)
  · intro w
    refine ⟨?_,FixedOctal.Block.canonical_encode P.scale_pos _,?_⟩
    · dsimp only [F,completeInput,K,name]
      rw [Block.length_encode,reduce_len,Nat.pow_one,Nat.mul_add C,Nat.mul_one]
      rw [show 4+2*(Binary.encode (accepting D)).length+2*w.length+(C*w.length+C)+2=
        (2+C)*w.length+(4+2*(Binary.encode (accepting D)).length+C+2) by
          rw [Nat.add_mul];omega]
      rw [Nat.mul_add,←Nat.mul_assoc];omega
    · apply Eq.trans (P.probe hc hj hz hS (completeInput D C 1 w))
      have e : lang U b (completeInput D C 1 w)=f w := by
        rw [completeInput,reduce_correct,u,Nat.pow_one]
        exact strict_correct D w _ (hD w)
      simp [Language,e]

theorem linear_pair :
    LinearEComplete (Wins (ed.rules true true)) ∧ LinearEComplete (Loses (ed.rules true true)) := by
  refine ⟨⟨DP.wins_E _,?_⟩,⟨DP.loses_E _,?_⟩⟩
  · intro f hf
    obtain ⟨F,a,k,r,i,p,s⟩ := linear_reduce u P hc hj hz b hS hf
    refine ⟨F,a,k,r,i,p,fun w => ⟨(s w).1,(s w).2.1,?_⟩⟩
    rw [Wins,NormalPlay.single,(s w).2.2]
    cases f w <;> simp [(s w).2.1]
  · intro f hf
    obtain ⟨F,a,k,r,i,p,s⟩ := linear_reduce u P hc hj hz b hS (e_compl hf)
    refine ⟨F,a,k,r,i,p,fun w => ⟨(s w).1,(s w).2.1,?_⟩⟩
    rw [Loses,NormalPlay.single,(s w).2.2]
    cases f w <;> simp [(s w).2.1]

#print axioms linear_pair
end FixedOctal.Mass

