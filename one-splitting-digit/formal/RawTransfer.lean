import Observed
import FiniteWord

/-!
Raw word representation: three bits per digit, most significant first,
in order of increasing removal amount.
-/
namespace StopOctal.Raw
open StopOctal.Binary StopOctal.WordCode StopOctal.Effective

def triple (d : Fin 8) : Bits :=
  [d.val.testBit 2,d.val.testBit 1,d.val.testBit 0]

def emit (w : OctalWord) : Bits := w.flatMap triple

theorem triple_inj (x y : Fin 8) (h : triple x=triple y) : x=y := by
  have e : ∀ i j : Fin 8, triple i=triple j → i=j := by decide +kernel
  exact e x y h

theorem emit_len (w : OctalWord) : (emit w).length=3*w.length := by
  induction w with
  | nil => rfl
  | cons d t ih =>
    rw [emit,List.flatMap_cons,List.length_append,List.length_cons,Nat.mul_succ]
    change 3+(emit t).length=_
    omega

theorem emit_injective {w v : OctalWord} (h : emit w=emit v) : w=v := by
  induction w generalizing v with
  | nil =>
    have e := congrArg List.length h
    rw [emit_len,emit_len,List.length_nil] at e
    exact (List.eq_nil_of_length_eq_zero (by omega)).symm
  | cons d t ih =>
    cases v with
    | nil =>
      have e := congrArg List.length h
      rw [emit_len,emit_len,List.length_nil,List.length_cons] at e
      omega
    | cons j u =>
      change triple d ++ emit t=triple j ++ emit u at h
      obtain ⟨hd,hu⟩ := List.append_inj h rfl
      rw [triple_inj _ _ hd,ih hu]

end StopOctal.Raw
