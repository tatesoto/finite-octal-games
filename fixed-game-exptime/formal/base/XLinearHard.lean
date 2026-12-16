import XDPGuarded

set_option autoImplicit false
namespace FixedOctal.Mass
open StopOctal Steps Listed FixedOctal Bits Standard OneHead.Physical

def LinearHard (L : Word → Prop) : Prop :=
  ∀ f : Word → Bool, E f → ∃ (F : Word → Word) (A B : Nat),
    LogReduction F ∧ (∀ x y,F x=F y → x=y) ∧
    ∀ w, Bits.Valid (F w) ∧ (L (F w) ↔ f w=true) ∧ (F w).length=A+B*w.length

theorem E_compl {f : Word → Bool} (h : E f) : E (fun w => !f w) := by
  obtain ⟨C,D,hD⟩ := h
  refine ⟨C,⟨D.machine,fun q => !D.label q⟩,fun w => ?_⟩
  obtain ⟨t,ht,c,e,r,b⟩ := hD w
  exact ⟨t,ht,c,e,r,congrArg Bool.not b⟩

section
variable {ed : Edits} {c Z J : Nat} {S : Nat → Prop} {F : Word → Bool} {b : Nat}
  (u : Agrees F b) (P : Port ed Z J S) (hc : 0<c)
  (hj : 65*J<FixedOctal.Block.Q c) (hz : Z<FixedOctal.Block.Q c)
  (hS : Port.Selects c S (fun w => F w=true))
include u P hc hj hz hS

/-- The same uniform clock reduction uses a strictly affine output length
for every source in deterministic linear-exponent time. -/
theorem Agrees.target_linear {f : Word → Bool} (h : E f) :
    ∃ (F : Word → Word) (A B : Nat), LogReduction F ∧ (∀ x y,F x=F y → x=y) ∧
      ∀ w, Bits.Valid (F w) ∧
       game (ed.rules true true) (value (F w)) = (if f w then 4 else 0) ∧
       (F w).length=A+B*w.length := by
  rcases h with ⟨C,D,hD⟩
  let name := Binary.encode (accepting D)
  let F := fun w => FixedOctal.Block.encode c Z J (completeInput D C 1 w)
  let A := (canonical (21*J)).length+FixedOctal.Block.width c*(6+2*name.length+C)
  let B := FixedOctal.Block.width c*(2+C)
  have p : Stream.Prints 0 (Stream.octalReduction name 1 C c Z J) F :=
    Stream.octalReduction_print _ _ _ _ _ _
  refine ⟨F,A,B,of_prints p,?_,?_⟩
  · intro x y hxy
    exact OneHead.reduce_word_inj (FixedOctal.Block.encode_inj hc P.scale_pos hj hxy)
  · intro w
    refine ⟨FixedOctal.Block.canonical_encode P.scale_pos _,?_,?_⟩
    · apply Eq.trans (P.probe hc hj hz hS (completeInput D C 1 w))
      rw [u.correct D (fun w => by simpa using hD w) w]
      cases f w <;> simp
    · unfold F A B completeInput
      rw [FixedOctal.Block.length_encode,reduce_len,Nat.pow_one]
      change (canonical (21*J)).length+
        FixedOctal.Block.width c*(4+2*name.length+2*w.length+C*(w.length+1)+2)=_
      rw [show 4+2*name.length+2*w.length+C*(w.length+1)+2 =
          (6+2*name.length+C)+(2+C)*w.length by
        rw [Nat.mul_add,Nat.mul_one,Nat.add_mul]
        omega]
      rw [Nat.mul_add,Nat.mul_assoc,Nat.add_assoc,Nat.add_assoc]

theorem Agrees.linear_complete :
    (∃ f, E f ∧ ∀ w, f w=true ↔ Wins (ed.rules true true) w) ∧
    LinearHard (Wins (ed.rules true true)) ∧
    (∃ f, E f ∧ ∀ w, f w=true ↔ Loses (ed.rules true true) w) ∧
    LinearHard (Loses (ed.rules true true)) := by
  refine ⟨DP.wins_E _,?_,DP.loses_E _,?_⟩
  · intro f ef
    obtain ⟨F,A,B,p,i,r⟩ := u.target_linear P hc hj hz hS ef
    refine ⟨F,A,B,p,i,fun w => ⟨(r w).1,?_,(r w).2.2⟩⟩
    rw [Wins,NormalPlay.single,(r w).2.1]
    cases f w <;> simp [(r w).1]
  · intro f ef
    obtain ⟨F,A,B,p,i,r⟩ := u.target_linear P hc hj hz hS (E_compl ef)
    refine ⟨F,A,B,p,i,fun w => ⟨(r w).1,?_,(r w).2.2⟩⟩
    rw [Loses,NormalPlay.single,(r w).2.1]
    cases f w <;> simp [(r w).1]

end
#print axioms Agrees.linear_complete

end FixedOctal.Mass

