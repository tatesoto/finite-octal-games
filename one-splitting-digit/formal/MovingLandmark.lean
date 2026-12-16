import MovingSignature
import MovingRefWord

/-! Isolating X₁ and Z; the reference period is not an input. -/
namespace Moving.AddressBook
open StopOctal Moving.Addr
variable {n : Nat} {J : Int → Prop} {z w : Mark}

theorem same_column (h : 15≤n) (hz : z.valid n) (hw : w.valid n)
    (zn : z≠.N) (wn : w≠.N) :
    loc n z%radix n=loc n w%radix n ↔ z=w := by
  rw [←Int.ofNat_inj,Int.natCast_emod,Int.natCast_emod,radix_eq,loc_ok h hz,loc_ok h hw]
  exact Mark.column h z w hz hw zn wn

theorem at_pair (h : 15≤n) (hz : pair n z) (i j : Nat) :
    altered n (loc n z+2*radix n*i) j ↔ 2*Marker.M (ell n) ∣ 2*i+j := by
  rw [← step_criterion n i j (loc n z)]
  constructor
  · rintro ⟨w,hw,e⟩
    have q := project e
    rw [Nat.mul_right_comm 2 (radix n),Nat.add_mul_mod_self_right] at q
    obtain ⟨vz,zn,_⟩ := pair_ok hz
    obtain ⟨vw,wn,_⟩ := pair_ok hw
    rw [←(same_column h vz vw zn wn).mp q] at e
    exact e
  · exact fun q => ⟨z,hz,q⟩

theorem even_pair (h : 15≤n) (hz : pair n z) (i : Nat)
    (b : bg (ell n) J (z.addr n)=0) :
    ¬reference n J (loc n z+2*radix n*i) ↔
      Marker.M (ell n)∣i ∨ Marker.M (ell n)∣i+1 := by
  have b' := (bg_sample n (loc n z) i J).trans ((congrArg (bg (ell n) J)
    (loc_ok h (pair_ok hz).1)).trans b)
  have no : ¬(2*Marker.M (ell n)∣2*i+1) := by
    rintro ⟨t,e⟩;rw [Nat.mul_assoc] at e;omega
  unfold reference
  rw [at_pair h hz,at_pair h hz,at_pair h hz,b',Nat.add_zero (2*i),
    show 2*i+2=2*(i+1) by omega,Nat.mul_dvd_mul_iff_left (by decide : 0<2),
    Nat.mul_dvd_mul_iff_left (by decide : 0<2)]
  exact ⟨fun e => Classical.byContradiction fun g => e (.inr
     ⟨rfl,fun u => g (.inl u),fun u => g (.inr u)⟩),
    fun a v => v.elim no (fun e => a.elim e.2.1 e.2.2)⟩

theorem mark (h : 15≤n) (b : bg (ell n) J (Mark.addr n (.X 1))=0) :
    Marker.marks (Marker.sample (reference n J) (loc n (.X 1))
      (2*Marker.R (ell n))) (Marker.M (ell n)) := by
  rw [←radix_marker]
  exact ⟨0,fun i _ => even_pair h (show pair n (.X 1) from (show 1<n by omega)) i b⟩

theorem reference_least (h : 15≤n) (b : bg (ell n) J (Mark.addr n (.X 1))=0) :
    Least (reference n J) (span n) := by
  have e : Per (reference n J) (span n) := ⟨span_pos n,0,reference_period n J⟩
  rw [span_marker] at e ⊢
  exact Marker.least _ (mark h b) e

theorem z_free (h : 15≤n) (j : Nat) : ¬altered n (loc n .Z) j := by
  rintro ⟨w,hw,e⟩
  obtain ⟨vw,wn,wz⟩ := pair_ok hw
  exact wz ((same_column h (show Mark.valid n .Z from trivial) vw (by decide) wn).mp (project e)).symm

theorem z_always (h : 15≤n) (b : bg (ell n) J (Mark.addr n .Z)=0) (i : Nat) :
    reference n J (loc n .Z+i*span n) := by
  induction i with
  | zero =>
    rw [Nat.zero_mul,Nat.add_zero]
    refine .inr ⟨?_,z_free h _,z_free h _⟩
    rw [loc_ok h (show Mark.valid n .Z from trivial),b]
  | succ i ih =>
    rw [Nat.succ_mul,←Nat.add_assoc,←reference_period n J _ (Nat.zero_le _)]
    exact ih

theorem disjoint (h : 15≤n) :
    loc n (.X 1)%(2*Marker.R (ell n))≠loc n .Z%(2*Marker.R (ell n)) := by
  rw [←radix_marker]
  intro e
  have d : radix n ∣ 2*radix n := ⟨2,Nat.mul_comm _ _⟩
  have f := congrArg (·%radix n) e
  rw [Nat.mod_mod_of_dvd _ d,Nat.mod_mod_of_dvd _ d] at f
  have eq := (same_column h (show Mark.valid n (.X 1) from (show 1<n by omega))
    (show Mark.valid n .Z from trivial) (by decide) (by decide)).mp f
  contradiction

end Moving.AddressBook
