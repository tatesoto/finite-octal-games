import XHit

namespace Octal.Binary.Short.Board

def gateColors (x y : Shape) : Bool :=
  match trigger x y with
  | none => true
  | some (z,v) => decide (v=defaultLow z)

set_option maxHeartbeats 5000000 in
theorem gate_color {x y z : Shape} {v : Nat} (h : trigger x y=some (z,v)) : v=defaultLow z := by
  have u : (shapes.all fun a => shapes.all (gateColors a))=true := by decide +kernel
  have k := List.all_eq_true.mp (List.all_eq_true.mp u x (all_shapes x)) y (all_shapes y)
  simpa [gateColors,h] using k

theorem firing_value {x y z : Shape} {v : Nat} (h : target x y=some z)
    (p : v∈sameLow x y) : trigger x y=some (z,v) := by
  have k := clear_ok x y
  have q : (nonFiring x y).isEmpty=true := by
    simp only [clearCheck,h] at k
    simpa only [Option.isNone_some,Bool.or_false] using (Bool.and_eq_true_iff.mp k).2
  have r : (trigger x y).map Prod.snd=some v := by
    by_cases ne : (trigger x y).map Prod.snd≠some v
    · have e : v∈nonFiring x y := by simp [nonFiring,p,ne]
      cases h0 : nonFiring x y with
      | nil => simp [h0] at e
      | cons k l => simp [h0] at q
    · exact Decidable.not_not.mp ne
  cases t : trigger x y with
  | none => simp [t] at r
  | some tx =>
    obtain ⟨a,b⟩ := tx
    simp [target,t] at h
    simp [t] at r
    subst a;subst b
    rfl

end Octal.Binary.Short.Board
