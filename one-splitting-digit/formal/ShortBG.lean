import Cover

/-! Background witnesses in the presence of all short shifts.
Every low label except b(n) occurs at every n ≥ 3P. -/
namespace StopOctal.Short

theorem ordinary_late (m : Nat) (hm : 2*P ≤ m) :
    startup m = background m := by
  unfold startup
  rw [ite_eq_right (by unfold H P at *; omega)]

theorem bg_small (m : Nat) : background m < S := by
  unfold background H S
  omega

theorem distinct {n m : Nat} (hm : m < n) (hs : Shift (n-m)) :
    background m ≠ background n := by
  have := shift_odd_or_forward hm hs
  unfold background H at *
  omega

theorem old_witness {n z : Nat} (hn : 3*P ≤ n) (h : Covered n z) :
    ∃ m, 2*P ≤ m ∧ m < n ∧ Shift (n-m) ∧ background m=z := by
  rcases h with ⟨ht,_⟩|⟨m,_,hm,hs,hz⟩
  · have := take_positive ht
    exfalso; unfold P at *; omega
  have hb := shift_bounds hs
  have hp : 2*P ≤ m := by omega
  exact ⟨m,hp,hm,hs,(ordinary_late m hp).symm.trans hz⟩

theorem background_cover (q c z : Nat)
    (hc : c<64) (hq : 3*H ≤ q) (hz : z<S)
    (hne : z ≠ 2*(q%H)+c%2) : Covered (64*q+c) z := by
  let r := q - ((q + H - z/2)%H)
  have hr1 : r≤q := Nat.sub_le _ _
  have hr2 : q<r+H := by
    dsimp [r,H]
    unfold H at hq
    omega
  have hm : r%H = z/2 := by
    dsimp [r,H]
    unfold H S at *
    omega
  by_cases he : z%2 = c%2
  · have hr : r<q := by
      by_cases hr : r=q
      · rw [hr] at hm
        omega
      · omega
    have h := same q c r hc hr hr2
    rwa [show 2*(r%H)+c%2=z by omega] at h
  · by_cases h0 : c=0 ∧ r=q
    · have h := donor (q:=q) (c:=c) (r:=q-H) (e:=1) 63 hc (by decide)
        (by decide) (by decide) (by unfold H at *; omega)
        (by unfold H at *; omega)
        (.inl (by unfold H P at *; omega))
      have heq := h0.2
      rw [heq] at hm
      rw [show 2*((q-H)%H)+1=z by unfold H at *; omega] at h
      exact h
    · have h := opposite q c r hc hr1 hr2 (by omega)
      rwa [show 2*(r%H)+(1-c%2)=z by omega] at h

theorem all_low {n z : Nat} (hn : 3*P ≤ n) (hz : z<S)
    (hne : z ≠ background n) :
    ∃ m, 2*P ≤ m ∧ m < n ∧ Shift (n-m) ∧ background m = z := by
  apply old_witness hn
  have hc : n%64<64 := Nat.mod_lt _ (by decide)
  have hq : 3*H ≤ n/64 := by unfold H P at *; omega
  have hu : z ≠ 2*(n/64%H)+(n%64)%2 := by
    unfold background at hne; omega
  have h := background_cover (n/64) (n%64) z hc hq hz hu
  rwa [Nat.add_comm, Nat.mod_add_div] at h

end StopOctal.Short
