import ShortRecord

namespace FixedOctal.Block

/-- Valid raw tape, without the mandatory two-block lower bound. -/
def validTape (c r : Nat) : Prop :=
  (∀ j,r.testBit j=true → (∃ k,j=0+k*c) ∨ (∃ k,j=(c-1)+k*c)) ∧
  r.testBit 0=false ∧ r.testBit c=false ∧
  (∀ k, r.testBit (c-1+k*c+c)=true → r.testBit (c-1+k*c)=true)

end FixedOctal.Block

