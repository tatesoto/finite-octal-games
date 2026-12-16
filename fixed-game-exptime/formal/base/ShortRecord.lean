import XThreshold

/-! The integer whose bits initialize the simulated tape. -/
namespace FixedOctal.Block

def encoded (c : Nat) : Bits.Word → Nat
  | [] => 0
  | b::s => (b.toNat+2^(c-1))*(2^c)^s.length+encoded c s

def tape (c : Nat) (x : Bits.Word) := encoded c (x++[false,false])
def observation (c : Nat) (x : Bits.Word) := 2^(c*(x.length+2))

theorem encoded_append (c : Nat) (x y : Bits.Word) :
    encoded c (x++y)=encoded c x*(2^c)^y.length+encoded c y := by
  induction x with
  | nil => simp [encoded]
  | cons b x ih =>
    rw [List.cons_append,encoded,encoded,ih,List.length_append,Nat.pow_add,Nat.add_mul _ (encoded c x)]
    rw [Nat.mul_assoc,Nat.add_assoc]

theorem tape_digits (c : Nat) (x : Bits.Word) :
    tape c x=(encoded c x*2^c+2^(c-1))*2^c+2^(c-1) := by
  rw [tape,encoded_append]
  simp [encoded,Nat.pow_succ,Nat.add_mul,Nat.mul_assoc,Nat.add_assoc]

end FixedOctal.Block
