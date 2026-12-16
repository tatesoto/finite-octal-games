import Startup

/-! Explicit short-move witnesses for every label below the proposed mex.
Write each target as 64*q+c and each ordinary donor as 64*r+j. -/
namespace StopOctal.Short

def Covered (n z : Nat) : Prop :=
  (Take n ∧ z=0) ∨
  ∃ m, 0 < m ∧ m<n ∧ Shift (n-m) ∧ startup m = z

theorem ordinary (r j : Nat) (hj : j < 64) (h60 : j ≠ 60 ∨ H < r) :
    startup (64*r+j) = 2*(r%H)+j%2 := by
  have hc : ¬ ((64*r+j)%64=60 ∧ (64*r+j)/64 ≤ H) := by omega
  simp only [startup,ite_eq_right hc,background,H]
  omega

theorem donor {q c r e : Nat} (j : Nat) (_hc : c < 64) (hj : j < 64)
    (h60 : j ≠ 60) (he : j%2 = e)
    (hp : 0 < 64*r+j) (hl : 64*r+j < 64*q+c)
    (hd : Shift (64*q+c-(64*r+j))) :
    Covered (64*q+c) (2*(r%H)+e) := by
  have e0 := ordinary r j hj (.inl h60)
  exact .inr ⟨64*r+j,hp,hl,hd,by rw [e0,he]⟩

theorem opposite (q c r : Nat) (hc : c<64) (hq : r≤q)
    (hr : q<r+H) (h0 : c=0 → r<q) :
    Covered (64*q+c) (2*(r%H)+(1-c%2)) := by
  have ho (j : Nat) (hj : j<64) (h60 : j≠60) (he : j%2 = 1-c%2)
      (hp : 0<64*r+j) (hl : 64*r+j<64*q+c)
      (hd : ((64*q+c-(64*r+j))%64=1 ∨ (64*q+c-(64*r+j))%64=3) ∧
            64*q+c-(64*r+j)<P) :=
    donor j hc hj h60 he hp hl (.inl hd)
  unfold H at hr
  unfold P at ho
  by_cases h : c=0
  · apply ho 63 <;> omega
  by_cases h1 : c=1 ∧ r=0
  · by_cases hq0 : q=0
    · left
      simp [Take,h1.1,h1.2,hq0]
    · apply ho 62 <;> omega
  by_cases h61 : c=61
  · apply ho 58 <;> omega
  apply ho (c-1) <;> omega

/-- Shift H-A/64 is missing down a column. The ±8 replacements
always land in ordinary, nonzero columns. -/
theorem missing_step (q c r : Nat) (hc : c<64) (ht : 64*q=64*r+(P-A)) :
    Covered (64*q+c) (2*(r%H)+c%2) := by
  unfold P A at ht
  by_cases h : c ≤ 51
  · apply donor (c+8) hc
    all_goals try omega
    exact .inr (.inr (.inr (.inl (by unfold P A; omega))))
  · apply donor (c-8) hc
    all_goals try omega
    exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (by unfold P A; omega))))))))

theorem column60 (q r : Nat) (hq : r<q) (hr : q<r+H) :
    Covered (64*q+60) (2*(r%H)+60%2) := by
  unfold H at hr
  by_cases h1 : q=r+1
  · apply donor 56 (by decide)
    all_goals try omega
    unfold Shift P A; omega
  by_cases h2 : q+1=r+16777216
  · apply donor 62 (by decide)
    all_goals try omega
    unfold Shift P A; omega
  by_cases h3 : 64*q=64*r+A ∨ 64*q=64*r+(P-A)
  · apply donor 52 (by decide)
    all_goals try omega
    unfold Shift P A at *; omega
  · apply donor 58 (by decide)
    all_goals try omega
    unfold Shift P A at *; omega

theorem same (q c r : Nat) (hc : c<64) (hq : r<q) (hr : q<r+H) :
    Covered (64*q+c) (2*(r%H)+c%2) := by
  by_cases he : c=60
  · subst c; exact column60 q r hq hr
  by_cases hz : c=0 ∧ r=0
  · left
    unfold Take H at *
    omega
  by_cases hm : 64*q=64*r+(P-A)
  · exact missing_step q c r hc hm
  apply donor c hc
  all_goals try omega
  right; left
  unfold H P A at *
  omega

theorem below_background (q c z : Nat) (hc : c<64)
    (hz : z < 2*(q%H)+c%2) : Covered (64*q+c) z := by
  let r := (q/H)*H + z/2
  have hmod : r%H = z/2 := by dsimp [r,H]; unfold H at hz; omega
  have hr : q<r+H := by dsimp [r,H]; unfold H at hz; omega
  by_cases he : z%2 = c%2
  · have hq : r<q := by dsimp [r,H]; unfold H at hz; omega
    have h := same q c r hc hq hr
    rw [show 2*(r%H)+c%2=z by omega] at h
    exact h
  · have hq : r≤q := by dsimp [r,H]; unfold H at hz; omega
    have h0 : c=0 → r<q := by dsimp [r,H]; unfold H at hz; omega
    have h := opposite q c r hc hq hr h0
    rw [show 2*(r%H)+(1-c%2)=z by omega] at h
    exact h

theorem anomaly_top (q : Nat) (hq : q≤H) : Covered (64*q+60) (2*q) := by
  cases q with
  | zero => left; unfold Take H; omega
  | succ r =>
    refine .inr ⟨64*r+60,by omega,by omega,?_,?_⟩
    · rw [show 64*(r+1)+60-(64*r+60)=64 by omega]
      decide
    · have he : (64*r+60)%64=60 ∧ (64*r+60)/64≤H := by omega
      have hl : (64*r+60)/64 < H := by omega
      rw [startup,ite_eq_left he,ite_eq_left hl]
      omega

theorem below_anomaly (q z : Nat) (hq : q≤H)
    (hz : z < (if q<H then 2*(q+1) else S+1)) :
    Covered (64*q+60) z := by
  have h1 : z/2 ≤ q := by split at hz <;> unfold H at * <;> try omega
                          unfold S at hz; omega
  by_cases htop : z = 2*q
  · rw [htop]; exact anomaly_top q hq
  by_cases hz0 : z=0
  · left; unfold Take; omega
  by_cases h : z = 1
  · have hh := opposite q 60 q (by decide) (by omega) (by unfold H; omega) (by omega)
    by_cases hhq : q = H
    · subst q; rw [h]; exact hh
    · have hu := opposite q 60 0 (by decide) (by omega) (by omega) (by omega)
      rw [h]; exact hu
  have h2 : z/2 < H := by
    split at hz
    · omega
    · unfold S at hz; unfold H at *; omega
  have hr : q < z/2 + H := by omega
  have hmod : (z/2)%H=z/2 := Nat.mod_eq_of_lt h2
  by_cases he : z%2=0
  · have hu := column60 q (z/2) (by omega) hr
    rw [show 2*(z/2%H)+60%2 = z by omega] at hu
    exact hu
  · have hu := opposite q 60 (z/2) (by decide) h1 hr (by omega)
    rw [show 2*(z/2%H)+(1-60%2) = z by omega] at hu
    exact hu

theorem cover (n z : Nat) (hz : z < startup n) : Covered n z := by
  let q := n/64
  let c := n%64
  have hc : c<64 := Nat.mod_lt _ (by decide)
  have he : n=64*q+c := by dsimp [q,c]; omega
  by_cases ha : c=60 ∧ q≤H
  · have eq : startup n = if q<H then 2*(q+1) else S+1 := by
      exact ite_eq_left ha
    rw [eq] at hz
    rw [he,ha.1]
    exact below_anomaly q z ha.2 hz
  · have hu : c≠60 ∨ H<q := by omega
    rw [he,ordinary q c hc hu] at hz
    rw [he]
    exact below_background q c z hc hz

end StopOctal.Short
