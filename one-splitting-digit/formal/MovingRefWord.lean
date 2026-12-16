import MovingMarker
import MovingLocation

/-! Exactly the reference word in Appendix B.5.  At each designated
root z the positions z−2R,z−R,z (mod C) are reset to false,true,false. -/
namespace Moving.AddressBook
open StopOctal Moving.Addr
variable {n : Nat} {J : Int → Prop}

def pair (n : Nat) : Mark → Prop
  | .X i => i<n
  | .phase (.gate i) | .phase2 (.gate i) | .pPhase2 (.gate i) => i<n ∧ i≠1
  | _ => False

theorem pair_ok {z : Mark} (h : pair n z) : z.valid n ∧ z≠.N ∧ z≠.Z := by
  cases z <;> simp [pair,Mark.valid] at h ⊢ <;> try assumption
  all_goals rename_i b; cases b <;> simp [Branch.valid] at h ⊢ <;> assumption

def altered (n x j : Nat) := ∃ z, pair n z ∧
    (x+j*radix n)%span n=loc n z%span n

def reference (n : Nat) (J : Int → Prop) (x : Nat) :=
  altered n x 1 ∨ (bg (ell n) J x=0 ∧ ¬altered n x 0 ∧ ¬altered n x 2)

theorem changed_repeat (n x j : Nat) :
    altered n (x+span n) j ↔ altered n x j := by
  unfold altered
  rw [Nat.add_right_comm x (span n), Nat.add_mod_right]

theorem reference_period (n : Nat) (J : Int → Prop) :
    PeriodFrom (reference n J) 0 (span n) := by
  intro x _
  have e := periodic (ell n) J x 1
  rw [Int.one_mul] at e
  apply propext
  unfold reference
  rw [changed_repeat,changed_repeat,changed_repeat,Int.natCast_add,span_eq,e]

theorem radix_marker (n : Nat) : radix n=Marker.R (ell n) := by
  apply Int.ofNat_inj.mp
  rw [radix_eq,(formula (ell n)).1]
  simp [Marker.R]

theorem span_marker (n : Nat) : span n=Marker.C (ell n) := by
  rw [span,depth_eq,radix_marker]
  rfl

theorem span_pos (n : Nat) : 0<span n := by have := wide n;have := size n;omega

theorem radix_factor (n : Nat) : radix n ∣ span n :=
  ⟨depth n+1,Nat.mul_comm _ _⟩

theorem shifted (p x y : Nat) : (x+y)%p=x%p ↔ p∣y := by
  constructor
  · intro e
    have ha := Nat.mod_add_div (x+y) p
    have hb := Nat.mod_add_div x p
    refine ⟨(x+y)/p-x/p,?_⟩
    rw [Nat.mul_sub];omega
  · rintro ⟨t,rfl⟩
    exact Nat.add_mul_mod_self_left x p t

theorem project {x j y : Nat} (h : (x+j*radix n)%span n=y%span n) :
    x%radix n=y%radix n := by
  have e := congrArg (· % radix n) h
  rw [Nat.mod_mod_of_dvd _ (radix_factor n),Nat.mod_mod_of_dvd _ (radix_factor n),
    Nat.add_mul_mod_self_right] at e
  exact e

theorem even_shift (n i : Nat) :
    (2*radix n*i)%radix n=0 := by
  rw [Nat.mul_right_comm 2]
  exact Nat.mul_mod_left _ _

theorem step_criterion (n i j x : Nat) :
    (x+2*radix n*i+j*radix n)%span n=x%span n ↔
      2*Marker.M (ell n) ∣ 2*i+j := by
  have hp : 0<radix n := by have := wide n;omega
  have e : span n=2*Marker.M (ell n)*radix n := by rw [span,depth_eq];rfl
  rw [Nat.add_assoc,shifted,Nat.mul_right_comm 2 (radix n),←Nat.add_mul,e,
    Nat.mul_dvd_mul_iff_right hp]

theorem bg_sample (n x i : Nat) (J : Int → Prop) :
    bg (ell n) J (↑(x+2*radix n*i)) = bg (ell n) J x := by
  rw [Nat.mul_right_comm 2 (radix n),Int.natCast_add,Int.natCast_mul,radix_eq,translate,
      Int.natCast_mul]
  simp

end Moving.AddressBook
