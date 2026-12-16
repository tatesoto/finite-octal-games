import ShortRecord
import XSmall

/-! The deposited bits at a legitimate observation correspond exactly
to the literal integer used in the binary reduction. -/
namespace FixedOctal.Block
open Pack

theorem Q_base (c:Nat) : Q c=64^c := by rw [Q,Nat.pow_mul]

theorem spread_add_top {x k:Nat} (h:x<2^k) :
    spread (x+2^k)=spread x+64^k := by
  induction k generalizing x with
  | zero =>
    have hx : x=0 := by simp at h;omega
    rw [hx,Nat.zero_add,spread_pow,spread_zero,Int.zero_add]
  | succ k ih =>
    rw [Nat.pow_succ] at h
    rw [Nat.pow_succ,Int.pow_succ,spread_step (x+_),spread_step x,
        bit_first,bit_first,show (x+2^k*2)/2=x/2+2^k by omega,ih (by omega)]
    omega

theorem encoded_bounds {c:Nat} (hc:3≤c) (x:Bits.Word) :
    encoded c x<2^(c*x.length) ∧ spread (encoded c x)=(packed c x:Int) := by
  induction x with
  | nil => simp [packed,encoded,spread_zero]
  | cons b x ih =>
    let k := c*x.length
    let j := c-1+k
    have u : 2^(k+1) ≤ 2^j := Nat.pow_le_pow_right (by decide) (by unfold j;omega)
    rw [Nat.pow_succ] at u
    have t := ih.1
    change encoded c x<2^k at t
    have u' : (b.toNat*2^k+encoded c x)<2^j := by cases b <;> simp <;> omega
    have m : encoded c (b::x)=(b.toNat*2^k+encoded c x)+2^j := by
      rw [encoded,Nat.add_mul,←Nat.pow_mul]
      unfold j k
      rw [Nat.pow_add]
      omega
    have one : spread (b.toNat*2^k+encoded c x)=(b.toNat:Int)*64^k+spread (encoded c x) := by
      cases b
      · simp
      · simp only [Bool.toNat_true,Nat.one_mul,Int.natCast_one,Int.one_mul]
        rw [Nat.add_comm,spread_add_top t]
        omega
    constructor
    · rw [m,List.length_cons,show c*(x.length+1)=j+1 by unfold j k;rw [Nat.mul_succ];omega,
        Nat.pow_succ]
      omega
    · rw [m,spread_add_top u',one,ih.2,packed,Q_base,radix,←Nat.pow_mul,Int.natCast_add,
          Int.natCast_mul,Int.natCast_add,Int.natCast_pow,Int.natCast_pow,Int.add_mul]
      unfold j k
      rw [Int.pow_add,show ((64:Nat):Int)=64 by rfl]
      omega

theorem packed_end (c:Nat) (x:Bits.Word) :
    packed c (x++[false,false])=packed c x*Q c^2+P c*Q c+P c := by
  induction x with
  | nil => simp [packed]
  | cons b x ih =>
    rw [List.cons_append,packed,ih,packed,List.length_append,Nat.pow_add]
    simp only [List.length_cons,List.length_nil,Nat.add_mul,Nat.mul_assoc,Nat.add_assoc]

theorem grid_index {c:Nat} (hc:3≤c) (x:Bits.Word) :
    grid ⟨observation c x,observation c x,tape c x⟩=(index c x:Int) := by
  simp only [grid,observation,tape,spread_pow,(encoded_bounds hc _).2,packed_end,index]
  rw [show Q c^(x.length+2)=64^(c*(x.length+2)) by rw [Q_base,Nat.pow_mul]]
  simp only [Int.natCast_add,Int.natCast_mul,Int.natCast_pow]
  rw [show ((64:Nat):Int)=64 by rfl]
  omega

end FixedOctal.Block
