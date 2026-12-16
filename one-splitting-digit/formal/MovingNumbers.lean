import MovingMarks
import MovingPhase

/-! Numerical parameters for the fixed prefix and sole appended split.
All expressions are tied to the integer address formula. -/
namespace Moving.AddressBook
open Moving.Addr

def unit (n : Nat) := 2000000*100^(ell n)
def radix (n : Nat) := 10000*unit n
def depth (n : Nat) := 2*100^(ell n+8)-1
def span (n : Nat) := (depth n+1)*radix n
def start (n : Nat) := 6670*unit n+2*100^6
def head (n : Nat) := 5*(depth n+1)+2*100^(ell n+8-11)+1
def crown (n : Nat) := start n+head n*radix n
def move (n : Nat) := 10*(span n/100)+span n/100^10+15000*unit n+2*100^5+1

variable (n : Nat)

theorem unit_large : 20000000000≤unit n := by
  have hp : 100^2≤(100:Nat)^(ell n) := Nat.pow_le_pow_right (by decide) (by unfold ell;omega)
  unfold unit;omega

theorem wide : 8≤radix n := by have := unit_large n;unfold radix;omega
theorem even : radix n%2=0 := by unfold radix;omega

theorem depth_eq : depth n+1=2*100^(ell n+8) := by
  have h : 0<(100:Nat)^(ell n+8) := Nat.pow_pos (by decide)
  unfold depth;omega

theorem slope : 5≤depth n := by
  have h : 100^1≤(100:Nat)^(ell n+8) := Nat.pow_le_pow_right (by decide) (by omega)
  have := depth_eq n
  omega

theorem odd : depth n%2=1 := by have := depth_eq n;omega

theorem size : 100*radix n≤span n := by
  have h : 100^1≤(100:Nat)^(ell n+8) := Nat.pow_le_pow_right (by decide) (by omega)
  rw [span,depth_eq]
  exact Nat.mul_le_mul_right _ (by omega)

theorem height : 3*depth n+1≤head n ∧ head n%2=1 := by
  unfold head;have := odd n;omega

theorem post : 4<start n ∧ start n≤radix n ∧ start n%2=0 := by
  have hu := unit_large n
  unfold start radix
  omega

theorem unit_eq : (unit n:Int)=U (ell n) := by simp [unit,U,Addr.P]
theorem radix_eq : (radix n:Int)=R (ell n) := by simp [radix,unit_eq,R]
theorem span_eq : (span n:Int)=C (ell n) := by
  rw [(formula (ell n)).2,span,depth_eq]
  simp [radix_eq]

theorem cut {k : Nat} (h : k≤ell n+8) :
    span n / 100^k = 2*100^(ell n+8-k)*radix n := by
  have hp : 0<(100:Nat)^k := Nat.pow_pos (by decide)
  have e : span n = (2*100^(ell n+8-k)*radix n)*100^k := by
    rw [span,depth_eq,Nat.mul_right_comm (2*100^(ell n+8-k)),Nat.mul_assoc 2 (100^(ell n+8-k)) (100^k),
      ← Nat.pow_add,Nat.sub_add_cancel h]
  rw [e,Nat.mul_div_cancel _ hp]

theorem split_eq : (move n:Int)=Addr.split n := by
  change (move n:Int)=10*(C (ell n)/100)+C (ell n)/100^10+
    15000*(R (ell n)/10000)+2*100^5+1
  have e : R (ell n)/10000=(unit n:Int) := by
    rw [←radix_eq,radix]
    simp
  rw [e,←span_eq]
  simp [move]

theorem move_range : 0<move n ∧ move n<span n ∧ move n%2=1 := by
  have h := size n
  have v := unit_large n
  have a : span n/100^10≤span n/100 := Nat.div_le_div_left (by decide) (by decide)
  unfold radix at h
  unfold move
  refine ⟨by omega,by omega,?_⟩
  rw [cut n (k:=10) (by unfold ell;omega),Nat.mul_assoc 2]
  omega

theorem crown_eq : (crown n:Int)=Mark.addr n .Q := by
  change (crown n:Int)=500*(C (ell n)/100)+C (ell n)/100^11+
    16670*(R (ell n)/10000)+2*100^6+0
  have e : R (ell n)/10000=(unit n:Int) := by
    rw [←radix_eq,radix]
    simp
  have v : span n/100*100=span n := by
    have c := cut n (k:=1) (by omega)
    rw [Nat.pow_one] at c
    rw [c,span,depth_eq,Nat.mul_right_comm (2*100^(ell n+8-1)),Nat.mul_assoc 2]
    rw [show ell n+8-1=ell n+7 by omega,←Nat.pow_succ]
  rw [e,←span_eq]
  have a : crown n=500*(span n/100)+span n/100^11+
      16670*unit n+2*100^6 := by
    rw [cut n (k:=11) (by unfold ell;omega),crown,head,Nat.add_mul,Nat.one_mul,Nat.add_mul,
      Nat.mul_assoc 5,←span,start]
    unfold radix
    omega
  rw [a]
  simp

end Moving.AddressBook
