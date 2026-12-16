import XClockedPoly
import XUniversalCorrect

set_option autoImplicit false
namespace FixedOctal.Universal
open StopOctal Effective Assembler Bits Cost Decode

def diagonalValid (x : Word) : Bool :=
  if x.headD false && x.tail.headD false then good (recName (unpack0 x)) else true

/-- Literal auxiliary language of the paper: malformed descriptions
are rejected even in the diagonal branch. The simulator itself rejects
malformed descriptions in the positive branch. -/
def checkedMass (b : Nat) (x : Word) := Mass.lang universal b x && diagonalValid x

theorem diagonal_poly :
    PolyB (inputCtx (id : Word → Word)) (fun x => 2^(x.length+1)) diagonalValid := by
  let C := inputCtx (id : Word → Word)
  let s : Word → Nat := fun x => 2^(x.length+1)
  have h : Poly C s id := DP.raw
  have hh : Poly C s unpack0 := by
    apply h.tail.tail.eq
    intro x
    cases x with
    | nil => rfl
    | cons b x => cases x <;> rfl
  exact ((h.head.and h.tail.head).bIf (good_poly (input_local id) (name_poly (input_local id) hh))
    (Poly.flag C s true))

theorem checked_mass_poly (b : Nat) :
    PolyB (inputCtx (id : Word → Word)) (fun x => 2^(x.length+1)) (checkedMass b) :=
  (mass_poly_exp universal universal_poly b).and diagonal_poly

theorem checked_E (b : Nat) : Standard.E (checkedMass b) :=
  Poly.closedE (checked_mass_poly b)

theorem checked_reduce (P : Binary.Program) (b : Nat) (w : Word) (t : Nat) :
    checkedMass b (Mass.reduce (Binary.encode P) w t) =
      Standard.strict (Binary.encode P) w (2^t) := by
  have q : diagonalValid (Mass.reduce (Binary.encode P) w t)=true := rfl
  simp only [checkedMass,q,Bool.and_true,Mass.reduce_correct,universal_coded]

theorem checked_positive_malformed (name : Word) (b : Nat) (w : Word) (t : Nat)
    (hn : good name=false) :
    checkedMass b (Mass.reduce name w t)=false := by
  have q : diagonalValid (Mass.reduce name w t)=true := rfl
  simp only [checkedMass,q,Bool.and_true,Mass.reduce_correct,universal,hn,Bool.false_and]

theorem name_of_record (s t : Word) : recName (Mass.record s++t)=s := by
  have h := Mass.extract_record s t
  rw [extraction] at h
  split at h
  · exact congrArg Prod.fst (Option.some.inj h)
  · contradiction

theorem checked_hard (P : Binary.Program) (b k : Nat) :
    let w := Mass.hard (Binary.encode P) k
    checkedMass b w = !(Standard.strict (Binary.encode P) w (2^(b*w.length))) := by
  intro w
  have q : diagonalValid w=true := by
    change good (recName (Mass.record (Binary.encode P)++List.replicate k false))=true
    rw [name_of_record,good_code]
  simp only [checkedMass,q,Bool.and_true,w,Mass.hard_law,universal_coded]

theorem checked_diagonal_malformed (name : Word) (b : Nat) (suffix : Word) (hn : good name=false) :
    checkedMass b (true::true::(Mass.record name++suffix))=false := by
  have q : diagonalValid (true::true::(Mass.record name++suffix))=false := by
    change good (recName (Mass.record name++suffix))=false
    rw [name_of_record,hn]
  simp only [checkedMass,q,Bool.and_false]

theorem checked_completeInput {f : Word → Bool} {C d : Nat} (D : Standard.Decider)
    (hD : ∀ w,Standard.Life D w (f w) (2^(C*(w.length+1)^d))) (b : Nat) (w : Word) :
    checkedMass b (Standard.completeInput D C d w)=f w := by
  rw [Standard.completeInput,checked_reduce]
  exact Standard.strict_correct D w (f w) (hD w)

theorem checked_selections (b : Nat) :
    ∃ (N : Nat) (C : Circuit.Design N) (i : Fin N),∀ lower,∃ c,lower≤c ∧ 3≤c ∧
      Port.Selects c (fun t => Block.threshold c≤t ∧ Circuit.run C (Block.threshold c) t i)
        (fun x=>checkedMass b x=true) :=
  ClockedPoly.selections (checked_mass_poly b)

end FixedOctal.Universal

