import XMealy
import XFiniteDFA

set_option autoImplicit false
namespace FixedOctal.Stream
open StopOctal Steps Listed FixedOctal Bits FiniteRead

/-- A deterministic finite automaton can choose between two transducers.
The state list and the two branches are constants of the transducer;
only the current finite state is retained across the rewind. -/
noncomputable def gate (D : DFA) : Pass := by
  classical
  exact { Q := D.q
          listing := ⟨D.all,D.cover⟩
          start := D.start
          next := D.step
          send := fun _ _ => none
          yes := fun q => decide (D.yes q) }

theorem gate_out (D : DFA) (q : (gate D).Q) (w : Word) : (gate D).out q w = [] := by
  induction w generalizing q with
  | nil => rfl
  | cons b w ih =>
    rw [Pass.out,ih]
    rfl

theorem gate_yes (D : DFA) (w : Word) :
    (gate D).yes ((gate D).run (gate D).start w)=true ↔ accepts D w := by
  classical
  change decide (accepts D w)=true ↔ accepts D w
  simp

attribute [local instance] Classical.propDecidable

theorem conditional {L : Word → Prop} (r : Regular L)
    {B C : Block 1} {f g : Word → Word}
    (a : Prints 0 B f) (b : Prints 0 C g) :
    ∃ T : Block 1, Prints 0 T (fun x => if L x then f x else g x) := by
  obtain ⟨D,e⟩ := r
  refine ⟨(gate D).machine B C,?_⟩
  have h := (gate D).prints B C a b
  have k : (fun w => (gate D).out (gate D).start w ++
      if (gate D).yes ((gate D).run (gate D).start w) then f w else g w) =
      (fun w => if L w then f w else g w) := by
    funext w
    simp only [gate_out,List.nil_append,gate_yes,e]
  rw [k] at h
  exact h

end FixedOctal.Stream
