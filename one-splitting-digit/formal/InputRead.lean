import Std

/-!
Exact input arithmetic for the two-clock construction, with logical frame 51
as the origin. The premise for the clock taps is their stated pulse law:
the physical time of frame 51+x relative to W is x*F and the second clock
fires at the nonnegative multiples of F+1. No physical circuit or octal
realization is assumed to have been formalized here.
-/
namespace Moving.Input

def fires (F x d : Nat) : Prop := ∃ m, x * F = d + m * (F+1)

def tapDelay (F j : Nat) : Nat :=
  if j = 0 then 0 else (256-j) * (F/256)

def pulse (F x j : Nat) : Prop := j < 256 ∧ fires F x (tapDelay F j)

def byte (F x : Nat) : Nat := (256 * (x % (F+1))) / (F+1)

private theorem fires_mod {F x d : Nat} (hd : d ≤ F) :
    fires F x d ↔ x * F % (F+1) = d := by
  constructor
  · rintro ⟨m, h⟩
    rw [h, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
  · intro h
    refine ⟨x * F / (F+1), ?_⟩
    rw [← h, Nat.mul_comm _ (F+1), Nat.mod_add_div]

private theorem sum_mod {F x : Nat} :
    (x*F % (F+1) = 0 ∧ x % (F+1) = 0) ∨ x*F % (F+1) + x % (F+1) = F+1 := by
  have h : (x*F % (F+1) + x % (F+1)) % (F+1) = 0 := by
    rw [← Nat.add_mod, ← Nat.mul_succ, Nat.mul_mod_left]
  have h1 := Nat.mod_lt x (show F+1 > 0 by omega)
  have h2 := Nat.mod_lt (x*F) (show F+1 > 0 by omega)
  by_cases e : x*F % (F+1) + x % (F+1) < F+1
  · rw [Nat.mod_eq_of_lt e] at h
    omega
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h
    omega

theorem untapped_iff {F x : Nat} : fires F x 0 ↔ x % (F+1) = 0 := by
  rw [fires_mod (by omega)]
  have h := sum_mod (F:=F) (x:=x)
  have h1 := Nat.mod_lt x (show F+1 > 0 by omega)
  have h2 := Nat.mod_lt (x*F) (show F+1 > 0 by omega)
  omega

theorem tap_iff {F x j : Nat} (hF : 0 < F) (hd : F % 256 = 0)
    (hj : 0 < j) (hj' : j < 256) :
    fires F x ((256-j) * (F/256)) ↔ x % (F+1) = 1 + j * (F/256) := by
  have hu : 256 * (F/256) = F := by omega
  have hjm := Nat.mul_le_mul_right (F/256) (show j+1 ≤ 256 from by omega)
  rw [Nat.add_mul, Nat.one_mul] at hjm
  rw [Nat.sub_mul, fires_mod (by omega)]
  have h := sum_mod (F:=F) (x:=x)
  omega

private theorem scaled {F : Nat} (hd : F % 256 = 0) (j : Nat) :
    j * (F+1) = 256 * (j*(F/256)) + j := by
  have hu : 256 * (F/256) = F := by omega
  rw [Nat.mul_add, Nat.mul_one, Nat.mul_left_comm 256 j, hu]

theorem byte_lt (F x : Nat) : byte F x < 256 := by
  apply (Nat.div_lt_iff_lt_mul (show F+1 > 0 by omega)).mpr
  exact Nat.mul_lt_mul_of_pos_left (Nat.mod_lt _ (show F+1 > 0 by omega)) (by decide)

theorem pulse_byte {F x j : Nat} (hF : 0 < F) (hd : F % 256 = 0)
    (hp : pulse F x j) : byte F x = j := by
  rcases hp with ⟨hj', hp⟩
  unfold tapDelay at hp
  by_cases hj : j=0
  · rw [ite_eq_left hj, untapped_iff] at hp
    simp [byte, hp, hj]
  rw [ite_eq_right hj, tap_iff hF hd (by omega) hj'] at hp
  unfold byte
  apply Nat.div_eq_of_lt_le
  · rw [scaled hd j]
    omega
  · rw [scaled hd (j+1), Nat.add_mul, Nat.one_mul]
    omega

/-- A register driven by the 256 clock taps. At time zero the undelayed
tap always fires. At every later time without a pulse it copies its value. -/
def IsLatch (F : Nat) (b : Nat → Nat) : Prop :=
  (∀ x j, pulse F x j → b x = j) ∧
  (∀ x, (¬ ∃ j, pulse F (x+1) j) → b (x+1) = b x)

private theorem no_pulse {F x : Nat} (hF : 0 < F) (hd : F % 256 = 0)
    (hn : ¬ ∃ j, pulse F (x+1) j) : byte F (x+1) = byte F x := by
  have nz : (x+1) % (F+1) ≠ 0 := by
    intro e
    exact hn ⟨0,by decide,untapped_iff.mpr e⟩
  have hm : (x+1) % (F+1) = x % (F+1) + 1 := by
    have e := Nat.mod_lt x (show F+1>0 by omega)
    have h : (x+1) % (F+1) = (x % (F+1)+1) % (F+1) := by
      rw [Nat.add_mod x 1, Nat.mod_eq_of_lt (show 1 < F+1 by omega)]
    have lt : x % (F+1)+1 < F+1 := by
      by_cases hh : x % (F+1)+1 < F+1
      · exact hh
      rw [show x % (F+1)+1 = F+1 by omega, Nat.mod_self] at h
      exact False.elim (nz h)
    rw [Nat.mod_eq_of_lt lt] at h
    exact h
  let j := byte F (x+1)
  have hj : j < 256 := byte_lt F (x+1)
  have hj1 : j*(F+1) ≤ 256*((x+1)%(F+1)) :=
    (Nat.le_div_iff_mul_le (show F+1>0 by omega)).mp (Nat.le_refl _)
  have hj2 : 256*((x+1)%(F+1)) < (j+1)*(F+1) :=
    (Nat.div_lt_iff_lt_mul (show F+1>0 by omega)).mp (Nat.lt_succ_self j)
  symm
  apply Nat.div_eq_of_lt_le
  · by_cases hjz : j=0
    · change j*(F+1) ≤ _
      rw [hjz, Nat.zero_mul]
      exact Nat.zero_le _
    have ne : (x+1)%(F+1) ≠ 1+j*(F/256) := by
      intro he
      apply hn
      refine ⟨j,hj,?_⟩
      unfold tapDelay
      rw [ite_eq_right hjz]
      exact (tap_iff hF hd (by omega) hj).mpr he
    change j*(F+1) ≤ _
    rw [scaled hd j] at hj1 ⊢
    omega
  · change _ < (j+1)*(F+1)
    omega

theorem exact_latch {F : Nat} (hF : 0 < F) (hd : F % 256 = 0) :
    IsLatch F (byte F) :=
  ⟨fun _ _ hp => pulse_byte hF hd hp, fun _ h => no_pulse hF hd h⟩

theorem unique_latch {F : Nat} (hF : 0 < F) (hd : F % 256 = 0)
    {b : Nat → Nat} (hb : IsLatch F b) (x : Nat) : b x = byte F x := by
  induction x with
  | zero =>
    have e : pulse F 0 0 := ⟨by decide,untapped_iff.mpr (Nat.zero_mod _)⟩
    exact (hb.1 _ 0 e).trans (pulse_byte hF hd e).symm
  | succ x ih =>
    by_cases hp : ∃ j, pulse F (x+1) j
    · obtain ⟨j,hj⟩ := hp
      exact (hb.1 _ j hj).trans (pulse_byte hF hd hj).symm
    · exact (hb.2 _ hp).trans (ih.trans (no_pulse hF hd hp).symm)

/-- Absolute frame number of the t-th right-boundary cell. -/
def boundary (t : Nat) : Nat := 51 * (256^t + 4)

/-- The 153-frame delay precedes a register whose index zero is frame 51. -/
def sample (b : Nat → Nat) (t : Nat) : Nat := b (boundary t - 153 - 51)

def digits (b : Nat → Nat) : Nat → Nat
  | 0 => 0
  | t+1 => 256 * digits b t + sample b t

def prefixValue (y t : Nat) : Nat := 51 * 256^t / y

theorem read_digit {F : Nat} (hF : 0 < F) (hd : F % 256 = 0)
    {b : Nat → Nat} (hb : IsLatch F b) (t : Nat) :
    sample b t = prefixValue (F+1) (t+1) % 256 := by
  unfold sample boundary prefixValue
  rw [unique_latch hF hd hb, Nat.mul_add, show 51 * 256^t + 51*4 - 153 - 51 = 51 * 256^t by omega]
  rw [← Nat.mod_mul_right_div_self, Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_mod_mul_right]
  exact congrArg (fun z => z / (F+1)) (Nat.mul_comm _ _)

theorem read_prefix {F : Nat} (hF : 0 < F) (hd : F % 256 = 0)
    {b : Nat → Nat} (hb : IsLatch F b) (t : Nat) :
    digits b t = prefixValue (F+1) t := by
  induction t with
  | zero =>
    simp only [digits, prefixValue, Nat.pow_zero, Nat.mul_one]
    exact (Nat.div_eq_of_lt (by omega)).symm
  | succ t ih =>
    rw [digits, ih, read_digit hF hd hb]
    have h : prefixValue (F+1) (t+1) / 256 = prefixValue (F+1) t := by
      unfold prefixValue
      rw [Nat.div_div_eq_div_mul, Nat.pow_succ, ← Nat.mul_assoc]
      exact Nat.mul_div_mul_right _ _ (show 0 < 256 by decide)
    rw [← h]
    exact Nat.div_add_mod _ _

def candidate (k a y : Nat) : Prop :=
  a * y ≤ 51 * 256^k ∧ 51 * 256^k < (a+1)*y

theorem candidate_exact {F : Nat} (hF : 0 < F) (hd : F % 256 = 0)
    {b : Nat → Nat} (hb : IsLatch F b) (k : Nat) :
    candidate k (digits b k) (F+1) := by
  rw [read_prefix hF hd hb]
  unfold candidate prefixValue
  refine ⟨Nat.div_mul_le_self _ _, ?_⟩
  rw [Nat.mul_comm _ (F+1)]
  exact Nat.lt_mul_div_succ _ (show F+1>0 by omega)

private theorem distinct {k a y z : Nat} (hy : candidate k a y) (hz : candidate k a z)
    (ha : y ≤ a) : z = y := by
  rcases hy with ⟨hy1,hy2⟩
  rcases hz with ⟨hz1,hz2⟩
  rw [Nat.add_mul, Nat.one_mul] at hy2 hz2
  by_cases h : z<y
  · have h' := Nat.mul_le_mul_left a (show z+1≤y by omega)
    rw [Nat.mul_add, Nat.mul_one] at h'
    omega
  · by_cases h' : y<z
    · have hx := Nat.mul_le_mul_left a (show y+1≤z by omega)
      rw [Nat.mul_add, Nat.mul_one] at hx
      omega
    · omega

theorem finite_recovery {F : Nat} (hF : 0 < F) (hd : F % 256 = 0)
    {b : Nat → Nat} (hb : IsLatch F b) :
    ∃ k, 0 < digits b k ∧ ∀ y, candidate k (digits b k) y ↔ y = F+1 := by
  let k := (F+1) * (F+1)
  have hg : F+1 ≤ digits b k := by
    rw [read_prefix hF hd hb]
    apply (Nat.le_div_iff_mul_le (show 0<F+1 by omega)).mpr
    have hp : k < 256^k := Nat.lt_pow_self (by decide)
    change k ≤ 51 * 256^k
    omega
  refine ⟨k,by omega,fun y => ?_⟩
  have h := candidate_exact hF hd hb k
  constructor
  · exact fun he => distinct h he hg
  · intro he
    rw [he]
    exact h


/-- A finite, decidable test on the observed prefix. -/
def lower (k a : Nat) := 51 * 256^k / (a+1) + 1
def upper (k a : Nat) := 51 * 256^k / a

theorem candidate_interval {k a y : Nat} (ha : 0<a) :
    candidate k a y ↔ lower k a ≤ y ∧ y ≤ upper k a := by
  unfold candidate lower upper
  rw [Nat.le_div_iff_mul_le ha, Nat.mul_comm y a,
      show 51 * 256^k / (a+1) + 1 ≤ y ↔ 51 * 256^k / (a+1) < y from by omega,
      Nat.div_lt_iff_lt_mul (show 0<a+1 by omega), Nat.mul_comm y (a+1)]
  exact and_comm

def recover? (b : Nat → Nat) (k : Nat) : Option Nat :=
  let a := digits b k
  if 0 < a ∧ lower k a = upper k a then some (upper k a) else none

theorem recover_sound {F : Nat} (hF : 0 < F) (hd : F % 256 = 0)
    {b : Nat → Nat} (hb : IsLatch F b) {k y : Nat}
    (he : recover? b k = some y) : y = F+1 := by
  unfold recover? at he
  dsimp only at he
  split at he
  · rename_i h
    have hc := (candidate_interval h.1).mp (candidate_exact hF hd hb k)
    have hyr := Option.some.inj he
    omega
  · contradiction

theorem recover_complete {F : Nat} (hF : 0 < F) (hd : F % 256 = 0)
    {b : Nat → Nat} (hb : IsLatch F b) : ∃ k, recover? b k = some (F+1) := by
  obtain ⟨k,ha,hy⟩ := finite_recovery hF hd hb
  have hc := (candidate_interval ha).mp ((hy _).mpr rfl)
  have hl := (hy (lower k (digits b k))).mp ((candidate_interval ha).mpr (by omega))
  have hu := (hy (upper k (digits b k))).mp ((candidate_interval ha).mpr (by omega))
  refine ⟨k,?_⟩
  unfold recover?
  dsimp only
  rw [ite_eq_left (by exact ⟨ha,hl.trans hu.symm⟩),hu]

theorem latch_period {F : Nat} (hF : 0 < F) (hd : F % 256 = 0)
    {b : Nat → Nat} (hb : IsLatch F b) (x : Nat) : b (x+(F+1)) = b x := by
  rw [unique_latch hF hd hb, unique_latch hF hd hb]
  unfold byte
  rw [Nat.add_mod_right]

end Moving.Input
