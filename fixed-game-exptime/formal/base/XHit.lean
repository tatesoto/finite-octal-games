import ShortContacts
import ShortNeed

namespace Octal.Binary.Short.Board

def xorCheck (x y : Shape) : Bool :=
  match target x y with
  | none => true
  | some t => (labels x).all fun a => (labels y).all fun b => !(labels t).contains (a^^^b)

set_option maxHeartbeats 5000000 in
theorem marked_xor_test (x y : Shape) :
    xorCheck x y=true := by
  have u : (shapes.all fun a => shapes.all (xorCheck a))=true := by decide +kernel
  exact List.all_eq_true.mp (List.all_eq_true.mp u x (all_shapes x)) y (all_shapes y)

set_option maxHeartbeats 5000000 in
theorem target_ne_crown (x y t : Shape) (h : target x y=some t) : physical t=t ∧ t ≠ .Q := by
  let ok := fun a b => match target a b with
    | none => true
    | some s => decide (physical s=s ∧ s ≠ Shape.Q)
  have u : (shapes.all fun a => shapes.all (ok a))=true := by decide +kernel
  have q := List.all_eq_true.mp (List.all_eq_true.mp u x (all_shapes x)) y (all_shapes y)
  simpa [ok,h] using q

theorem target_xor {x y z t : Shape} {a b : Nat} (h : target x y=some t)
    (e : physical t=physical z) (p : a∈labels x) (q : b∈labels y) :
    ¬(a^^^b)∈labels z := by
  obtain ⟨ht,hn⟩ := target_ne_crown x y t h
  have hz : physical z=z := by
    cases z <;> first | rfl | (rw [ht] at e; exact False.elim (hn e))
  rw [ht,hz] at e
  subst z
  have u := marked_xor_test x y
  simp only [xorCheck,h] at u
  have t := List.all_eq_true.mp (List.all_eq_true.mp u _ p) _ q
  simpa using t

end Octal.Binary.Short.Board
