import ShortObserve
import ShortFilter

/-! The uniform observation theorem, without a logical-circuit or
tape-correctness hypothesis. -/
namespace FixedOctal.Synthesis.Observation
open StopOctal.Tape

theorem uniform {q a : Nat} (M : Machine q a) (low high neg : Fin a) :
    ∃ (N : Nat) (C : Circuit.Design N) (i : Fin N),∀ c,3≤c →
      Port.Selects c (fun t => Block.threshold c≤t ∧ Circuit.run C (Block.threshold c) t i)
        (seen M low high neg c) := by
  let c : {n : Nat // 3≤n} → Nat := Subtype.val
  have hc : ∀ p,3≤c p := fun p => p.property
  obtain ⟨N,C,i,h⟩ := select M low high neg hc (diag hc) (filt hc)
  exact ⟨N,C,i,fun d hd => h ⟨d,hd⟩⟩

#print axioms uniform

end FixedOctal.Synthesis.Observation

