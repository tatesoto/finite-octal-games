import GuySmith

/-! The claimed losing set is a fixed arithmetic word with precisely two
deleted zeros. Its least period and onset follow even without the game.
The final implication is conditional on the displayed initial and late layout. -/
namespace StopOctal

abbrev H : Nat := 16777216
abbrev P : Nat := 1073741824
abbrev S : Nat := 33554432
abbrev A : Nat := 464519168

def background (n : Nat) : Nat := 2*((n / 64) % H) + n%2

def startup (n : Nat) : Nat :=
  if n%64 = 60 ∧ n/64 ≤ H then
    if n/64 < H then 2*(n/64+1) else S+1
  else background n

def Loss (n : Nat) : Prop :=
  n%P < 64 ∧ n%2 = 0 ∧ n ≠ 60 ∧ n ≠ P+60

theorem bg_zero (n : Nat) :
    background n = 0 ↔ n%P < 64 ∧ n%2 = 0 := by
  unfold background H P
  omega

theorem bg_period : PeriodFrom background 0 P := by
  intro n _
  unfold background H P
  omega

theorem startup_zero (n : Nat) : startup n = 0 ↔ Loss n := by
  unfold startup Loss
  split
  · split <;> simp only [H,P,S] at * <;> omega
  · rw [bg_zero]
    unfold H P at *
    omega

theorem loss_period : PeriodFrom Loss (P+61) P := by
  intro n hn
  apply propext
  unfold Loss
  unfold P at *
  omega

theorem loss_divides {T p : Nat} (hp : PeriodFrom Loss T p) : P ∣ p := by
  let n := T*P
  have hbig : T ≤ n := Nat.le_mul_of_pos_right _ (by decide)
  have hzero : n%P = 0 := Nat.mul_mod_left _ _
  have h0 : Loss n := by
    unfold Loss
    unfold P at *
    omega
  have h62 : Loss (n+62) := by
    unfold Loss
    unfold P at *
    omega
  have hx := (hp n hbig).mp h0
  have hy := (hp (n+62) (Nat.le_trans hbig (Nat.le_add_right _ _))).mp h62
  apply Nat.dvd_of_mod_eq_zero
  unfold Loss at hx hy
  unfold P at *
  omega

theorem loss_onset {T p : Nat} (hp : 0 < p) (h : PeriodFrom Loss T p) :
    P+61 ≤ T := by
  have hdiv := loss_divides h
  have hmod := Nat.mod_eq_zero_of_dvd hdiv
  by_cases hT : T ≤ P+60
  · have h1 : Loss (P+60+p) := by
      unfold Loss
      unfold P at *
      omega
    have h2 := (h (P+60) hT).mpr h1
    exact False.elim (h2.2.2.2 rfl)
  · omega

/-- In the sink-deleted layout the only even marked late residue is pad;
it has positive phase, and all odd changed positions stay positive. -/
structure OutcomeLayout (g : Nat → Nat) : Prop where
  initial : ∀ n, n < 3*P → g n = startup n
  later : ∀ n, 3*P ≤ n → g n = background n ∨
          ((n%2 = 1 ∨ n%P = 828279980) ∧ 0 < g n)

theorem losing_set {g : Nat → Nat} (h : OutcomeLayout g) (n : Nat) :
    g n = 0 ↔ Loss n := by
  by_cases hn : n < 3*P
  · rw [h.initial n hn,startup_zero]
  · rcases h.later n (by omega) with he | he
    · rw [he,bg_zero]
      unfold Loss
      unfold P at *
      omega
    · unfold Loss
      unfold P at *
      omega

theorem outcome_exact {g : Nat → Nat} (h : OutcomeLayout g) :
    PeriodFrom (fun n => g n = 0) (P+61) P ∧
    ∀ T p, 0 < p → PeriodFrom (fun n => g n = 0) T p → P ∣ p ∧ P+61 ≤ T := by
  have he : (fun n => g n = 0) = Loss := funext fun n => propext (losing_set h n)
  rw [he]
  exact ⟨loss_period,fun _ _ hp ht => ⟨loss_divides ht,loss_onset hp ht⟩⟩

end StopOctal
