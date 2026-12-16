import MovingPads

/-! The four non-programmed unary wires. The same nominal gap
calculation supplies the order of the four terminal marks. -/
namespace Moving.AddressBook
open StopOctal WordCode Moving.Mask Moving.Addr
variable {n i k x : Nat} {y z : Mark}

theorem many (n : Nat) : 1000*R (ell n) ≤ C (ell n) := by
  have h : 100^2≤(100:Nat)^(ell n+8) := Nat.pow_le_pow_right (by decide) (by omega)
  have e : 1000*radix n≤span n := by
    rw [span,depth_eq];exact Nat.mul_le_mul_right _ (by omega)
  rw [←radix_eq,←span_eq]
  omega

theorem fixed_time (h : 15≤n) :
    Mark.time n (.R false)=Mark.time n (.S false)+1 ∧
    Mark.time n (.S true)=Mark.time n (.S false)+2 ∧
    Mark.time n (.R true)=Mark.time n (.S false)+3 := by
  have e : n-1≠n-3 := by omega
  have l : n-3≠1 := by omega
  have u : n-1≠1 := by omega
  change
    (picker n (n-3) 8029 (20000+10000*((n-3:Nat):Int)) + 2500+10 +
      (3000+2500+10)+10) =
        (if n-3=1 then 5000 else picker n (n-3) 5020 (24000+10000*((n-3:Nat):Int))) +2500+10+2500+10+1 ∧
    ((if n-1=1 then 5000 else picker n (n-1) 5020 (24000+10000*((n-1:Nat):Int))) +2500+10+2500+10) =
        (if n-3=1 then 5000 else picker n (n-3) 5020 (24000+10000*((n-3:Nat):Int))) +2500+10+2500+10+2 ∧
    (picker n (n-1) 8029 (20000+10000*((n-1:Nat):Int)) + 2500+10 +
      (3000+2500+10)+10) =
        (if n-3=1 then 5000 else picker n (n-3) 5020 (24000+10000*((n-3:Nat):Int))) +2500+10+2500+10+3
  simp [picker,e,l,u]
  <;> omega

theorem first_gap (h : 15≤n) (b : i≠1) :
    Mark.time n (.X 1)<Mark.time n (.Y i) ∧ Mark.time n (.U i)<Mark.time n (.X i) := by
  change 5000 < picker n i 8029 (20000+10000*(i:Int)) ∧
    picker n i 8029 (20000+10000*(i:Int))+2500+10 <
      if i=1 then 5000 else picker n i 5020 (24000+10000*(i:Int))
  rw [ite_eq_right b]
  unfold picker
  split
  · omega
  split <;> omega

inductive FixedLink (n : Nat) : Mark → Mark → Nat → Prop where
  | master (i : Nat) (h : i<n) (e : i≠1) : FixedLink n (.Y i) (.X 1) 2
  | gate (i : Nat) (h : i<n) (e : i≠1) : FixedLink n (.X i) (.U i) 0
  | top : FixedLink n (.R true) (.S false) 0
  | mid : FixedLink n (.S true) (.R false) 0

theorem fixed_ok (h : 15≤n) (p : FixedLink n y z k) :
    y.valid n ∧ z.valid n ∧ k≤2 ∧ z.time n<y.time n ∧ y.parity n≠z.parity n := by
  obtain ⟨a,b,c⟩ := fixed_time h
  cases p with
  | master i v e => exact ⟨⟨v,e⟩,by change 1<n;omega,by decide,(first_gap h e).1,of_decide_eq_true rfl⟩
  | gate i v e => exact ⟨v,⟨v,e⟩,by decide,(first_gap h e).2,of_decide_eq_true rfl⟩
  | top => exact ⟨trivial,trivial,by decide,by omega,of_decide_eq_true rfl⟩
  | mid => exact ⟨trivial,trivial,by decide,by omega,of_decide_eq_true rfl⟩

def direct (n x : Nat) :=
  ∃ y z k, FixedLink n y z k ∧
     (x:Int)=y.addr n-z.addr n-(k:Int)*R (ell n)

variable (u : Geometry n)
include u

theorem gap (hy : y.valid n) (hz : z.valid n) (ht : z.time n<y.time n) :
    4*R (ell n)<y.addr n-z.addr n := by
  have hh := u.close y hy
  have hg := u.close z hz
  have hr := many n
  have hp := (pos (ell n)).2.2.1
  have hq := (pos (ell n)).2.2.2.2.1
  have he := Int.mul_le_mul_of_nonneg_right (show z.time n+1≤y.time n by omega)
    (Int.le_of_lt hq)
  rw [Int.add_mul,Int.one_mul] at he
  unfold C at *
  omega

theorem direct_bound (v : direct n x) :
    2*radix n<x ∧ x<top n*span n ∧ x%2=1 := by
  obtain ⟨y,z,k,p,e⟩ := v
  obtain ⟨hy,hz,hk,ht,pa⟩ := fixed_ok u.large p
  have hs := gap u hy hz ht
  have h₁ := u.par y hy
  have h₂ := u.par z hz
  have h₃ := positive u hz
  have h₄ := (address u hy).2
  have pr := even n
  rw [←radix_eq] at hs e
  rcases (show k=0 ∨ k=1 ∨ k=2 by omega) with rfl|rfl|rfl <;>
    simp only [Int.natCast_zero,Int.natCast_one,Int.zero_mul,Int.one_mul,
      show ((2:Nat):Int)=2 by rfl] at e <;> omega

end Moving.AddressBook
