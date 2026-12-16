import MovingBaseMask

/-! Section A: the exceptional pads of the D₀ mask. Work with the
integer expression at the base, and with natural row displacements.
The proof obligations listed by Geometry concern the address map only. -/
namespace Moving.AddressBook
open StopOctal WordCode Moving.Mask Moving.Addr

def top (n : Nat) := 1000+200*n

def peg (n : Nat) (j : Nat) : Mark → Prop
  | .pM | .pL _ | .pJ | .pI | .pPhase2 .origin | .pW => j=0
  | .pX i => i<n ∧ (j=0 ∨ j=depth n-1 ∨ j=depth n)
  | .pPhase2 (.gate i) => i<n ∧ i≠1 ∧ (j=0 ∨ j=depth n-1)
  | _ => False

def pad (n x : Nat) := ∃ z j, peg n j z ∧
    (x:Int)=z.addr n+(j:Int)*R (ell n)

structure Geometry (n : Nat) : Prop where
  large : 15≤n
  range : ∀ z : Mark, z.valid n →
    3*C (ell n)<z.addr n ∧ z.addr n < (1000+200*(n:Int))*C (ell n)
  par : ∀ z : Mark, z.valid n → z.addr n % 2=z.parity n
  close : ∀ z : Mark, z.valid n →
    -(C (ell n)) < 10000*(z.addr n-z.time n*T (ell n)) ∧
    10000*(z.addr n-z.time n*T (ell n)) < C (ell n)
  safe : ∀ z j, peg n j z → z.addr n % R (ell n)≠2 ∧
    z.addr n % R (ell n)≠Mark.addr n .Q % R (ell n)

variable {n j x : Nat} {z : Mark}

theorem peg_ok (hz : peg n j z) : z.valid n ∧ j≤depth n := by
  cases z <;> simp [peg,Mark.valid] at hz ⊢ <;> try omega
  case pPhase2 b =>
    cases b <;> simp [Branch.valid] at hz ⊢ <;> omega

theorem rows :
    (depth n-1)*radix n = span n-2*radix n ∧
    depth n*radix n = span n-radix n := by
  have h := Nat.le_mul_of_pos_left (radix n) (by have := slope n;omega : 0<depth n)
  rw [span,Nat.succ_mul,Nat.sub_mul,Nat.one_mul];omega

theorem natural (h : (x:Int)=z.addr n+(j:Int)*R (ell n)) :
    (x:Int)=z.addr n+(↑(j*radix n):Int) := by
  rw [Int.natCast_mul,radix_eq,h]

variable (u : Geometry n)
include u

theorem address (hz : z.valid n) :
    3*span n < (z.addr n).toNat ∧ (z.addr n).toNat < top n*span n := by
  have v := u.range z hz
  rw [←span_eq] at v
  have b : ((top n*span n:Int))=(1000+200*(n:Int))*(span n:Int) := by
    simp [top]
  have e : (↑(top n*span n):Int)=(1000+200*(n:Int))*(span n:Int) := by
    rw [Int.natCast_mul,b]
  omega

theorem positive (hz : z.valid n) : 0<z.addr n := by
  have := (address u hz).1
  omega

theorem toNat (hz : z.valid n) : (↑(z.addr n).toNat:Int)=z.addr n :=
  Int.toNat_of_nonneg (Int.le_of_lt (positive u hz))

theorem pad_range (h : pad n x) :
    2*radix n<x ∧ x≤top n*span n+depth n*radix n := by
  obtain ⟨z,i,hz,hx⟩ := h
  obtain ⟨v,b⟩ := peg_ok hz
  have := natural hx
  have := Nat.mul_le_mul_right (radix n) b
  have := address u v
  have := size n
  have := wide n
  omega

theorem pad_bound : Limited (pad n) := by
  refine ⟨top n*span n+depth n*radix n,fun x h => ?_⟩
  have := pad_range u h
  omega

theorem pad_column (h : pad n x) :
    (x:Int)%R (ell n)≠2 ∧ (x:Int)%R (ell n)≠Mark.addr n .Q % R (ell n) := by
  obtain ⟨z,i,hz,hx⟩ := h
  rw [hx,Int.add_mul_emod_self_right]
  exact u.safe z i hz

theorem pad_two (j : Nat) : ¬pad n (2+j*radix n) := by
  intro h
  have hz := (pad_column u h).1
  have hv : 2<R (ell n) := by rw [←radix_eq];have := wide n;omega
  rw [Int.natCast_add,Int.natCast_mul,radix_eq,Int.add_mul_emod_self_right] at hz
  exact hz (Int.emod_eq_of_lt (by decide) hv)

theorem pad_crown (j : Nat) : ¬pad n (start n+j*radix n) := by
  intro h
  have hz := (pad_column u h).2
  rw [←crown_eq,crown,Int.natCast_add,Int.natCast_mul,Int.natCast_add,
    Int.natCast_mul,radix_eq,Int.add_mul_emod_self_right,Int.add_mul_emod_self_right] at hz
  exact hz rfl

end Moving.AddressBook
