import Clocks

/-!
Consequences of the exact arithmetic solution: auxiliary alternating lines,
the feedback event, explicit finite cutoffs, and the square retained after
an actual grid report. No assumptions about mex values are made here.
-/
namespace StopOctal.Clocks
open StopOctal.ClockPhase

/-- Support equations for the two alternating auxiliary rows. -/
structure LineLaws (u₀ u₁ : Word) : Prop where
  left : ∀ n, u₀ n ↔ n=1 ∨ ∃ m, 0<m ∧ u₁ m ∧ m+1=n
  right : ∀ n, u₁ n ↔ ∃ m, 0<m ∧ u₀ m ∧ m+1=n

theorem line_alternation {u₀ u₁ : Word} (h : LineLaws u₀ u₁) (n : Nat) :
    (u₀ n ↔ n%2=1) ∧ (u₁ n ↔ 0<n ∧ n%2=0) := by
  induction n with
  | zero => simp [h.left 0,h.right 0]
  | succ m ih =>
    rw [h.left,h.right]
    simp [← and_assoc,ih.1,ih.2]
    omega

theorem dense_carrier {u₀ u₁ v : Word} (h : LineLaws u₀ u₁)
    (hv : ∀ n, v n ↔ u₀ n ∨ u₁ n) (n : Nat) : v n ↔ 0<n := by
  rw [hv,(line_alternation h n).1,(line_alternation h n).2]
  omega

/-- A report reaches every later macro index, but never its own. -/
theorem feedback_after {r v : Word} {z : Nat}
    (hv : ∀ n, v n ↔ 0<n) (hz : 0<z) (hr : r z)
    (hmin : ∀ m, 0<m → r m → z≤m) (n : Nat) :
    Sum r v n ↔ z<n := by
  constructor
  · rintro ⟨x,y,hx,hy,he,h,_⟩
    have := hmin x hx h
    omega
  · intro hn
    exact ⟨z,n-z,hz,by omega,by omega,hr,(hv _).mpr (by omega)⟩

theorem no_feedback {r v : Word} (hr : ∀ m, 0<m → ¬r m) (n : Nat) :
    ¬Sum r v n := by
  rintro ⟨x,y,hx,_,_,h,_⟩
  exact hr x hx h

def guardFrom (r v : Word) : Word := fun n => ¬ Sum r v n

theorem guard_cut {r v : Word} {z : Nat}
    (hv : ∀ n, v n ↔ 0<n) (hz : 0<z) (hr : r z)
    (hmin : ∀ m, 0<m → r m → z≤m) :
    guardFrom r v = through z := by
  funext n
  apply propext
  exact (not_congr (feedback_after hv hz hr hmin n)).trans Nat.not_lt

theorem guard_all {r v : Word} (hr : ∀ m, 0<m → ¬r m) :
    guardFrom r v = allOn := by
  funext n
  exact propext ⟨fun _ => True.intro,fun _ => no_feedback hr n⟩

variable {s z n M : Nat} {p : ClockPhase}

theorem through_first :
    First s (through z) p n ↔
      ∃ i : Nat, s*16^i≤z ∧ n=coeff p*(s*16^i) := by
  constructor
  · rintro ⟨x,⟨⟨i,rfl⟩,h⟩,he⟩
    exact ⟨i,h,he⟩
  · rintro ⟨i,h,he⟩
    exact ⟨_,⟨⟨i,rfl⟩,h⟩,he⟩

theorem through_pulse :
    Pulse s (through z) p n ↔
      ∃ i j : Nat, s*16^i≤z ∧ s*16^j≤z ∧ n=coeff (prev p)*(s*16^i+s*16^j) := by
  constructor
  · rintro ⟨x,y,⟨⟨i,rfl⟩,h⟩,⟨⟨j,rfl⟩,h'⟩,he⟩
    exact ⟨i,j,h,h',he⟩
  · rintro ⟨i,j,h,h',he⟩
    exact ⟨_,_,⟨⟨i,rfl⟩,h⟩,⟨⟨j,rfl⟩,h'⟩,he⟩

theorem empty_cut (h : z<s) :
    (¬First s (through z) p n) ∧ (¬Pulse s (through z) p n) ∧
    (Second s (through z) p n ↔ p=p0 ∧ n=s) := by
  have he : ∀ x, ¬E s (through z) x := by
    intro x hx
    have := e_lower hx
    have ht : x≤z := hx.2
    omega
  simp [Second,Active,Pulse,First,he]

theorem finite_max {f : Word} (hz : ∃ a, a≤z ∧ f a) :
    ∃ m, m≤z ∧ f m ∧ ∀ n, n≤z → f n → n≤m := by
  induction z with
  | zero =>
    obtain ⟨a,ha,h⟩ := hz
    exact ⟨a,ha,h,by intro n h _; omega⟩
  | succ n ih =>
    by_cases hi : f (n+1)
    · exact ⟨n+1,Nat.le_refl _,hi,fun _ h _ => h⟩
    obtain ⟨a,ha,h⟩ := hz
    have hne : a ≠ n+1 := fun e => hi (e ▸ h)
    obtain ⟨m,hm,hf,hmax⟩ := ih ⟨a,by omega,h⟩
    refine ⟨m,by omega,hf,?_⟩
    intro x h1 h2
    have hx : x ≠ n+1 := fun e => hi (e ▸ h2)
    exact hmax _ (by omega) h2

/-- A nonempty prefix of the scaled powers has a last element. -/
theorem last_power (hs : 0<s) (hz : s≤z) :
    ∃ m, E s (through z) m ∧ (∀ a, E s (through z) a → a≤m) ∧ z<16*m := by
  obtain ⟨m,_,hm,h⟩ := finite_max (f:=E s (through z)) (z:=z) ⟨s,hz,e_seed hz⟩
  have hm' : ∀ a, E s (through z) a → a≤m := fun a ha => h a ha.2 ha
  refine ⟨m,hm,hm',?_⟩
  by_cases hcut : 16*m≤z
  · have hh := hm' _ (e_up hm hcut)
    have hp := e_pos hs hm
    omega
  · omega

theorem first_bound {keep : Word} (hm : ∀ a, E s keep a → a≤M)
    (h : First s keep p n) : n≤coeff p*M := by
  obtain ⟨a,ha,rfl⟩ := h
  exact Nat.mul_le_mul_left _ (hm _ ha)

theorem pulse_bound {keep : Word} (hm : ∀ a, E s keep a → a≤M)
    (h : Pulse s keep p n) : n≤coeff (prev p)*(M+M) := by
  obtain ⟨a,b,ha,hb,rfl⟩ := h
  exact Nat.mul_le_mul_left _ (Nat.add_le_add (hm _ ha) (hm _ hb))

theorem active_bound {keep : Word} (hm : ∀ a, E s keep a → a≤M)
    (hseed : s≤16*M) (h : Active s keep p n) :
    n≤16*M ∧ (p≠p0 → n≤8*M) := by
  rcases h with h|⟨rfl,rfl⟩
  · have hb := pulse_bound hm h
    cases p <;> simp only [prev,coeff] at hb <;> grind
  · simp [hseed]

/-- Equality at the last possible macro index. Both main rows are suppressed
there (high with the second tag), while the phase-zero pulse is active. -/
theorem last_activation (hs : 0<s) (hM : E s (through z) M)
    (hmax : ∀ a, E s (through z) a → a≤M) :
    Pulse s (through z) p0 (16*M) ∧ Second s (through z) p0 (16*M) ∧
    z<16*M ∧ ∀ p n, Active s (through z) p n → n ≤ 16*M ∧ (p≠p0 → n≤8*M) := by
  have hpulse : Pulse s (through z) p0 (16*M) :=
    ⟨M,M,hM,hM,by simp only [coeff,prev]; omega⟩
  have hlt : z < 16*M := by
    have hpos := e_pos hs hM
    by_cases h : 16*M≤z
    · have := hmax _ (e_up hM h)
      omega
    · omega
  have hseed : s≤M := e_lower hM
  refine ⟨hpulse,⟨Or.inl hpulse,?_⟩,hlt,fun p n h => active_bound hmax (by omega) h⟩
  intro h
  exact Nat.not_le_of_gt hlt (first0.mp h).2

/-- A uniform bound that also covers a scale-15 seed after an earlier halt. -/
theorem trace_cutoff {t : Trace} (hs : 0<s) (hodd : s%2=1)
    (hseed : s≤16*z) (hl : Laws s (through z) t)
    (p : ClockPhase) (j : Bool) (n : Nat) (hn : 16*z<n) :
    ¬t.first p j n ∧ ¬t.second p j n ∧ ¬t.pulse p n := by
  have hnone : ¬Active s (through z) p n := by
    intro ha
    have hb := active_bound (fun _ h => h.2) hseed ha
    omega
  have hmain := (not_congr (main_active hs hodd (down_through z) hl p j n)).mpr hnone
  have hpulse : ¬ t.pulse p n :=
    fun h => hnone (Or.inl ((solve hs hodd (down_through z) hl n p j).1.mp h))
  exact ⟨fun h => hmain (Or.inl h),fun h => hmain (Or.inr h),hpulse⟩

/-- At a real grid report, the two sets E determine a square without needing
the exact order of the two reporting coordinates. -/
theorem report_window (i j : Nat) :
    16^(max i j) ≤ 16^i+4*16^j ∧ 16^i+4*16^j ≤ 5*16^(max i j) := by
  have hi := Nat.pow_le_pow_right (by decide : 0<(16:Nat)) (Nat.le_max_left i j)
  have hj := Nat.pow_le_pow_right (by decide : 0<(16:Nat)) (Nat.le_max_right i j)
  have hpi : 0<(16:Nat)^i := Nat.pow_pos (by decide)
  have hpj : 0<(16:Nat)^j := Nat.pow_pos (by decide)
  by_cases hij : i≤j
  · rw [Nat.max_eq_right hij] at hi hj ⊢
    omega
  · rw [Nat.max_eq_left (by omega : j≤i)] at hi hj ⊢
    omega

theorem c_exponent {r i : Nat} (hl : 16^r≤z) (hu : z≤5*16^r) :
    16^i≤z ↔ i≤r := by
  constructor
  · intro he
    by_cases h : i≤r
    · exact h
    have h' := Nat.pow_le_pow_right (by decide : 0<(16:Nat)) (by omega : r+1≤i)
    rw [Nat.pow_succ] at h'
    have hpos : 0<(16:Nat)^r := Nat.pow_pos (by decide)
    omega
  · intro h
    exact Nat.le_trans (Nat.pow_le_pow_right (by decide) h) hl

theorem d_exponent {r i : Nat} (hl : 16^r≤z) (hu : z≤5*16^r) :
    15*16^i≤z ↔ i<r := by
  constructor
  · intro he
    by_cases h : i<r
    · exact h
    have h' := Nat.pow_le_pow_right (by decide : 0<(16:Nat)) (by omega : r≤i)
    have hpos : 0<(16:Nat)^r := Nat.pow_pos (by decide)
    omega
  · intro h
    have h' := Nat.pow_le_pow_right (by decide : 0<(16:Nat)) (show i+1≤r from h)
    rw [Nat.pow_succ] at h'
    omega

theorem c_first {r : Nat} (hl : 16^r≤z) (hu : z≤5*16^r) :
    First 1 (through z) p n ↔ ∃ i : Nat, i≤r ∧ n=coeff p*16^i := by
  rw [through_first]
  simp only [Nat.one_mul,c_exponent hl hu]

theorem d_first {r : Nat} (hl : 16^r≤z) (hu : z≤5*16^r) :
    First 15 (through z) p n ↔ ∃ i : Nat, i<r ∧ n=coeff p*(15*16^i) := by
  rw [through_first]
  simp only [d_exponent hl hu]

/-- The last active macro index in the two clocks is exactly 16^(r+1).
Only phase zero of c is live there. -/
theorem joint_last {r : Nat} (hl : 16^r≤z) (hu : z≤5*16^r) :
    Pulse 1 (through z) p0 (16^(r+1)) ∧ Second 1 (through z) p0 (16^(r+1)) ∧
    z < 16^(r+1) ∧
    (∀ p n, Active 1 (through z) p n → n≤16^(r+1) ∧ (p≠p0 → n<16^(r+1))) ∧
    (∀ p n, Active 15 (through z) p n → n<16^(r+1)) := by
  have hm : E 1 (through z) (16^r) := ⟨⟨r,by simp⟩,hl⟩
  have hmax : ∀ a, E 1 (through z) a → a≤16^r := by
    rintro a ⟨⟨i,rfl⟩,hi⟩
    simp only [Nat.one_mul,through] at hi ⊢
    exact Nat.pow_le_pow_right (by decide) ((c_exponent hl hu).mp hi)
  have hpos : 0<(16:Nat)^r := Nat.pow_pos (by decide)
  obtain ⟨ht,hb,hh,hall⟩ := last_activation (by decide) hm hmax
  rw [Nat.pow_succ,Nat.mul_comm _ 16]
  refine ⟨ht,hb,hh,?_,?_⟩
  · intro p n h
    obtain ⟨hle,hlt⟩ := hall p n h
    exact ⟨hle,fun hp => by have := hlt hp; omega⟩
  · intro p n h
    rcases h with h|⟨_,he⟩
    · obtain ⟨i,j,hi,hj,he⟩ := through_pulse.mp h
      have hi' := Nat.pow_le_pow_right (by decide : 0<(16:Nat))
        (show i+1 ≤ r from (d_exponent hl hu).mp hi)
      have hj' := Nat.pow_le_pow_right (by decide : 0<(16:Nat))
        (show j+1 ≤ r from (d_exponent hl hu).mp hj)
      rw [Nat.pow_succ] at hi' hj'
      cases p <;> simp only [prev,coeff] at he <;> omega
    · omega

end StopOctal.Clocks
