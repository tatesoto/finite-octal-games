import XDPUniversal

/-! Uniform arithmetic progression for *all* finite single-tape algorithms.
The tested observer may have an arbitrary output type, but can see only
the finite control at halt. In particular take α = Nat and observe the
exact SG value, or take α = Bool and either one-heap outcome bit.
-/
set_option autoImplicit false
namespace FixedOctal.Mass
open StopOctal FixedOctal Bits Standard

def Reports {α : Type} (M : Binary.Program) (label : Fin M.q → α)
    (w : Word) (y : α) (T : Nat) : Prop :=
  ∃ t ≤ T, ∃ v, Partial.run M.control.spec (M.input w) t = some v ∧
    Partial.instruction M.control.spec v = none ∧ label v.state=y

/-- No correctness promise is needed on a proposed algorithm. For a correct
one this failure to give the right answer by the cutoff is a running-time
lower bound. The progression and exponent are outside the solver quantifier. -/
def LengthBound (R : Rules) (b c J : Nat) : Prop :=
  ∀ {α : Type} (observe : Nat → α), observe 0 ≠ observe 4 →
    ∀ (M : Binary.Program) (label : Fin M.q → α), ∃ k, ∀ m, k ≤ m →
      ∃ w, Valid w ∧ w.length=(canonical (21*J)).length+6*c*(m+2) ∧
        (game R (value w) = 0 ∨ game R (value w) = 4) ∧
        ¬Reports M label w (observe (game R (value w))) (2^(b*m-1))

theorem transfer_cost (b m : Nat) (hb : 0<b) (hm : 7≤m) :
    2*m+4+2^(b*m-1) ≤ 2^(b*m) := by
  have e : m≤b*m := by simpa using Nat.mul_le_mul_right m hb
  have g := square_le (m-1) (by omega)
  rw [Nat.sub_add_cancel (by omega)] at g
  have h := Nat.mul_le_mul_right m (show 3≤m by omega)
  have i := Nat.pow_le_pow_right (show 0<2 by decide) (show m-1≤b*m-1 by omega)
  have d : 2^(b*m) = 2^(b*m-1)*2 := by
    rw [←Nat.pow_succ,Nat.succ_eq_add_one,Nat.sub_add_cancel (show 1≤b*m by omega)]
  omega

theorem length_target {ed : Edits} {c Z J : Nat} {S : Nat → Prop} {U : Simulator}
    (u : Coded U) (P : Port ed Z J S) (hc : 0<c)
    (hj : 65*J<Block.Q c) (hz : Z<Block.Q c)
    (b : Nat) (hb : 0<b) (hS : Port.Selects c S (Language U b))
    (wrap : ∀ D : Standard.Decider, ∃ M : Standard.Decider, ∀ w d t,
      Standard.Life D (Block.encode c Z J w) d t → Standard.Life M w d (2*w.length+4+t)) :
    LengthBound (ed.rules true true) b c J := by
  classical
  intro α observe sep D label
  let E : Decider := ⟨D,fun i => decide (label i=observe 4)⟩
  obtain ⟨M,hM⟩ := wrap E
  refine ⟨(record (Binary.encode (accepting M))).length+7,fun m hm => ?_⟩
  obtain ⟨x,l,diag⟩ := all_lengths u b M m (by omega)
  have g := P.probe hc hj hz hS x
  refine ⟨Block.encode c Z J x,Block.canonical_encode P.scale_pos _,?_,?_,?_⟩
  · rw [Block.length_encode,l];rfl
  · rw [g];split <;> simp
  · rintro ⟨t,ht,v,rv,stop,out⟩
    apply diag
    have a : Life E (Block.encode c Z J x) (lang U b x) (2^(b*m-1)) := by
      refine ⟨t,ht,v,rv,stop,?_⟩
      change decide (label v.state=observe 4)=lang U b x
      rw [out,g]
      cases j : lang U b x <;> simp [Language,j,sep]
    exact life_mono (hM x _ _ a) (by rw [l];exact transfer_cost b m hb (by omega))

theorem LengthBound.exact {R : Rules} {b c J : Nat} (h : LengthBound R b c J)
    (M : Binary.Program) (label : Fin M.q → Nat) :
    ∃ k, ∀ m, k≤m → ∃ w, Valid w ∧
    w.length=(canonical (21*J)).length+6*c*(m+2) ∧
    (game R (value w)=0 ∨ game R (value w)=4) ∧
    ¬Reports M label w (game R (value w)) (2^(b*m-1)) := h id (by decide) M label

theorem LengthBound.win {R : Rules} {b c J : Nat} (h : LengthBound R b c J)
    (D : Standard.Decider) :
    ∃ k, ∀ m, k≤m → ∃ w, Valid w ∧
    w.length=(canonical (21*J)).length+6*c*(m+2) ∧
    (game R (value w)=0 ∨ game R (value w)=4) ∧
    ¬Life D w (decide (0<game R (value w))) (2^(b*m-1)) :=
  h (fun z=>decide (0<z)) (by decide) D.machine D.label

theorem LengthBound.lose {R : Rules} {b c J : Nat} (h : LengthBound R b c J)
    (D : Standard.Decider) :
    ∃ k, ∀ m, k≤m → ∃ w, Valid w ∧
    w.length=(canonical (21*J)).length+6*c*(m+2) ∧
    (game R (value w)=0 ∨ game R (value w)=4) ∧
    ¬Life D w (decide (game R (value w)=0)) (2^(b*m-1)) :=
  h (fun z=>decide (z=0)) (by decide) D.machine D.label

#print axioms length_target
#print axioms LengthBound.exact
#print axioms LengthBound.win
#print axioms LengthBound.lose
end FixedOctal.Mass

