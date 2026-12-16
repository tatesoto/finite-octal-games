import Std

/-!
Pure arithmetic of the finite-octal stopping construction, independent of
the mex layer. An index set is a predicate on natural numbers. The threshold
is any downward closed guard; use true or (· ≤ z). A phase has two main
rows (indexed by Bool) and a pulse, with strictly positive sum operands.
-/

namespace StopOctal

def ClockSupport (v : Nat) : Prop :=
  (∃ a : Nat, v = 16^a) ∨
  (∃ a b : Nat, a < b ∧ v = 8*(16^a + 16^b))

inductive ClockPhase where
  | p0 | p1 | p2 | p3
  deriving DecidableEq

namespace Clocks
open ClockPhase

abbrev Word := Nat → Prop

def prev : ClockPhase → ClockPhase
  | p0 => p3 | p1 => p0 | p2 => p1 | p3 => p2

def coeff : ClockPhase → Nat
  | p0 => 1 | p1 => 2 | p2 => 4 | p3 => 8

def Down (keep : Word) : Prop := ∀ {x y}, x ≤ y → keep y → keep x

def allOn : Word := fun _ => True
def through (z : Nat) : Word := fun q => q ≤ z

theorem down_allOn : Down allOn := by intro _ _ _ _; trivial
theorem down_through (z : Nat) : Down (through z) := by
  intro _ _ h h'
  exact Nat.le_trans h h'

def E (s : Nat) (keep : Word) (n : Nat) : Prop :=
  (∃ a : Nat, n = s * 16^a) ∧ keep n

def First (s : Nat) (keep : Word) (p : ClockPhase) (n : Nat) : Prop :=
  ∃ a, E s keep a ∧ n = coeff p * a

def Pulse (s : Nat) (keep : Word) (p : ClockPhase) (n : Nat) : Prop :=
  ∃ a b, E s keep a ∧ E s keep b ∧ n = coeff (prev p) * (a + b)

def Active (s : Nat) (keep : Word) (p : ClockPhase) (n : Nat) : Prop :=
  Pulse s keep p n ∨ (p = p0 ∧ n = s)

def Second (s : Nat) (keep : Word) (p : ClockPhase) (n : Nat) : Prop :=
  Active s keep p n ∧ ¬First s keep p n

/-- Positive sumset: at index n each partner is strictly earlier than n. -/
def Sum (A B : Word) (n : Nat) : Prop :=
  ∃ x y, 0 < x ∧ 0 < y ∧ x + y = n ∧ A x ∧ B y

def Forced (s : Nat) (keep : Word) (p : ClockPhase) (n : Nat) : Prop :=
  Sum (Second s keep (prev p)) (Pulse s keep (prev p)) n ∨
  (p = p1 ∧ ∃ y, 0 < y ∧ s + y = n ∧ Pulse s keep p0 y) ∨
  (p = p0 ∧ ¬keep n)

variable {s n a b c d z : Nat} {keep : Word} {p : ClockPhase}

theorem e_lower (ha : E s keep a) : s ≤ a := by
  obtain ⟨⟨i,rfl⟩,_⟩ := ha
  have h : 0 < (16:Nat)^i := Nat.pow_pos (by decide)
  simpa using Nat.mul_le_mul_left s h

theorem e_pos (hs : 0 < s) (ha : E s keep a) : 0 < a :=
  Nat.lt_of_lt_of_le hs (e_lower ha)

theorem e_seed (h : keep s) : E s keep s :=
  ⟨⟨0, by simp⟩,h⟩

theorem e_up (ha : E s keep a) (h : keep (16*a)) : E s keep (16*a) := by
  obtain ⟨⟨i,hi⟩,_⟩ := ha
  refine ⟨⟨i+1,?_⟩,h⟩
  rw [hi, Nat.pow_succ]; grind

theorem e_down (hk : Down keep) (ha : E s keep a) :
    a = s ∨ ∃ b, E s keep b ∧ a = 16*b := by
  obtain ⟨⟨i,rfl⟩,h⟩ := ha
  cases i with
  | zero => left; simp
  | succ j =>
    rw [Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_comm _ 16] at *
    exact Or.inr ⟨s*16^j,⟨⟨j,rfl⟩,hk (by omega) h⟩,rfl⟩

/-- Separation avoids needing a base-16 digit library: a power bounded by
four times another power cannot be strictly larger than it. -/
theorem e_gap (ha : E s keep a) (hz : E s keep z) (h : a ≤ 4*z) : a ≤ z := by
  obtain ⟨⟨i,rfl⟩,_⟩ := ha
  obtain ⟨⟨j,rfl⟩,_⟩ := hz
  by_cases hij : i ≤ j
  · exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hij)
  have hj : j+1 ≤ i := by omega
  have ht := Nat.mul_le_mul_left s (Nat.pow_le_pow_right (by decide : 0 < (16:Nat)) hj)
  rw [Nat.pow_succ, ← Nat.mul_assoc] at ht
  omega

theorem four_equal (ha : E s keep a) (hb : E s keep b)
    (hc : E s keep c) (hd : E s keep d) (hz : E s keep z)
    (h : a+b+(c+d)=4*z) : a=z ∧ b=z ∧ c=z ∧ d=z := by
  have ha' := e_gap ha hz (by omega)
  have hb' := e_gap hb hz (by omega)
  have hc' := e_gap hc hz (by omega)
  have hd' := e_gap hd hz (by omega)
  omega

theorem first0 : First s keep p0 n ↔ E s keep n := by
  simp [First, coeff]

theorem first_active (hk : Down keep) (h : First s keep p n) :
    Active s keep p n := by
  obtain ⟨x,hx,rfl⟩ := h
  cases p with
  | p0 =>
    rcases e_down hk hx with h|⟨y,hy,h⟩
    · exact Or.inr ⟨rfl,by simp [coeff,h]⟩
    · exact Or.inl ⟨y,y,hy,hy,by simp [coeff,prev,h]; omega⟩
  | p1 | p2 | p3 =>
    exact Or.inl ⟨x,x,hx,hx,by simp [prev,coeff]; omega⟩

theorem scaled_four (hs : 0<s) (hk : Down keep)
    (ha : E s keep a) (hb : E s keep b)
    (hc : E s keep c) (hd : E s keep d) (hz : E s keep z)
    (h : 4*(a+b+(c+d))=z) :
    ∃ u, E s keep u ∧ z=16*u ∧ a=u ∧ b=u := by
  rcases e_down hk hz with he|⟨u,hu,he⟩
  · have := e_lower ha
    omega
  · obtain ⟨h1,h2,_⟩ := four_equal ha hb hc hd hu (by omega)
    exact ⟨u,hu,he,h1,h2⟩

/-- A genuine diagonal cannot be recolored by the ordinary classifier. -/
theorem no_pair (hs : 0<s) (hk : Down keep)
    (hn : First s keep p n) :
    ¬ Sum (Second s keep (prev p)) (Pulse s keep (prev p)) n := by
  obtain ⟨z,hz,hzn⟩ := hn
  rintro ⟨x,y,_,_,hxy,⟨hact,hnot⟩,c,d,hc,hd,hy⟩
  rcases hact with ⟨a,b,ha,hb,hx⟩|⟨hp,hx⟩
  · cases p <;> simp only [prev,coeff] at hzn hx hy hnot
    · obtain ⟨u,hu,_,ha',hb'⟩ := scaled_four hs hk ha hb hc hd hz (by omega)
      exact hnot ⟨u,hu,by simp only [coeff]; omega⟩
    · obtain ⟨u,hu,hzu,ha',hb'⟩ := scaled_four hs hk ha hb hc hd hz (by omega)
      exact hnot (first0.mpr (show E s keep x from (by
        have : x=z := by omega
        rwa [this])))
    · obtain ⟨ha',hb',_⟩ := four_equal ha hb hc hd hz (by omega)
      exact hnot ⟨z,hz,by simp only [coeff]; omega⟩
    · obtain ⟨ha',hb',_⟩ := four_equal ha hb hc hd hz (by omega)
      exact hnot ⟨z,hz,by simp only [coeff]; omega⟩
  · rw [hp] at hnot
    subst x
    exact hnot (first0.mpr (e_seed (hk (e_lower hz) hz.2)))

theorem first_unforced (hs : 0<s) (hodd : s%2=1)
    (hk : Down keep) (hn : First s keep p n) : ¬ Forced s keep p n := by
  rintro (h|⟨rfl,y,_,hy,a,b,ha,hb,h⟩|⟨rfl,h⟩)
  · exact no_pair hs hk hn h
  · obtain ⟨z,_,hz⟩ := hn
    simp only [prev,coeff] at h hz
    omega
  · exact h (first0.mp hn).2

/-- A positive first power other than the seed belongs to the phase-zero pulse. -/
theorem e_pulse (hk : Down keep) (ha : E s keep a) (h : a ≠ s) :
    Pulse s keep p0 a := by
  rcases e_down hk ha with he|⟨u,hu,he⟩
  · exact (h he).elim
  · exact ⟨u,u,hu,hu,by simp only [prev,coeff]; omega⟩

theorem double_force {x : Nat} (hx : 0 < x) (he : x+x=n)
    (hp : Pulse s keep (prev p) x) (hnot : ¬First s keep (prev p) x) :
    Forced s keep p n :=
  Or.inl ⟨x,x,hx,hx,he,⟨Or.inl hp,hnot⟩,hp⟩

/-- Every activated row that is not a diagonal receives a conditional input.
This covers the scale-15 seed even when the report precedes that seed. -/
theorem second_forced (hs : 0<s) (hk : Down keep)
    (h : Second s keep p n) : Forced s keep p n := by
  obtain ⟨ha,hnot⟩ := h
  rcases ha with ⟨a,b,ha,hb,he⟩|⟨rfl,rfl⟩
  · have hpa := e_pos hs ha
    have hpb := e_pos hs hb
    cases p <;> simp only [prev,coeff] at he
    · by_cases hkeep : keep n
      · have hpulse : Pulse s keep p3 (4*(a+b)) := ⟨a,b,ha,hb,rfl⟩
        apply double_force (x:=4*(a+b)) (by omega) (by omega) hpulse
        rintro ⟨z,hz,h⟩
        simp only [prev,coeff] at h
        have hn : n=16*z := by omega
        apply hnot
        apply first0.mpr
        rw [hn] at hkeep ⊢
        exact e_up hz hkeep
      · exact Or.inr (Or.inr ⟨rfl,hkeep⟩)
    · by_cases h1 : a=s
      · by_cases h2 : b=s
        · exact (hnot ⟨a,ha,by simp only [coeff]; omega⟩).elim
        · exact Or.inr (Or.inl ⟨rfl,b,hpb,by omega,e_pulse hk hb h2⟩)
      by_cases h2 : b=s
      · exact Or.inr (Or.inl ⟨rfl,a,hpa,by omega,e_pulse hk ha h1⟩)
      obtain ⟨u,hu,he1⟩ := (e_down hk ha).resolve_left h1
      obtain ⟨v,hv,he2⟩ := (e_down hk hb).resolve_left h2
      have hpulse : Pulse s keep p0 (8*(u+v)) := ⟨u,v,hu,hv,rfl⟩
      apply double_force (x:=8*(u+v)) (by omega) (by omega) hpulse
      intro hx
      exact hnot ⟨8*(u+v),first0.mp hx,by simp only [coeff]; omega⟩
    · have hpulse : Pulse s keep p1 (1*(a+b)) := ⟨a,b,ha,hb,rfl⟩
      apply double_force (x:=1*(a+b)) (by omega) (by omega) hpulse
      rintro ⟨z,hz,h⟩
      simp only [prev,coeff] at h
      exact hnot ⟨z,hz,by simp only [coeff]; omega⟩
    · have hpulse : Pulse s keep p2 (2*(a+b)) := ⟨a,b,ha,hb,rfl⟩
      apply double_force (x:=2*(a+b)) (by omega) (by omega) hpulse
      rintro ⟨z,hz,h⟩
      simp only [prev,coeff] at h
      exact hnot ⟨z,hz,by simp only [coeff]; omega⟩
  · exact Or.inr (Or.inr ⟨rfl,fun h => hnot (first0.mpr (e_seed h))⟩)

theorem first_iff (hs : 0<s) (hodd : s%2=1) (hk : Down keep) :
    First s keep p n ↔ Active s keep p n ∧ ¬Forced s keep p n := by
  constructor
  · intro h
    exact ⟨first_active hk h,first_unforced hs hodd hk h⟩
  · rintro ⟨ha,hf⟩
    by_cases h : First s keep p n
    · exact h
    · exact (hf (second_forced hs hk ⟨ha,h⟩)).elim

theorem second_iff (hs : 0<s) (hodd : s%2=1) (hk : Down keep) :
    Second s keep p n ↔ Active s keep p n ∧ Forced s keep p n := by
  constructor
  · intro h
    exact ⟨h.1,second_forced hs hk h⟩
  · rintro ⟨ha,hf⟩
    exact ⟨ha,fun h => first_unforced hs hodd hk h hf⟩

theorem pulse_iff (hs : 0<s) :
    Pulse s keep p n ↔ Sum (First s keep (prev p)) (First s keep (prev p)) n := by
  constructor
  · rintro ⟨a,b,ha,hb,he⟩
    have hp : 0 < coeff (prev p) := by cases p <;> decide
    refine ⟨_,_,Nat.mul_pos hp (e_pos hs ha),Nat.mul_pos hp (e_pos hs hb),?_,
      ⟨a,ha,rfl⟩,⟨b,hb,rfl⟩⟩
    rw [he,Nat.mul_add]
  · rintro ⟨x,y,_,_,he,⟨a,ha,hx⟩,⟨b,hb,hy⟩⟩
    exact ⟨a,b,ha,hb,by rw [←he,hx,hy,Nat.mul_add]⟩

/-- The physically relevant equations have two independent main rows.
No equality of those rows is built into a trace. -/
structure Trace where
  first : ClockPhase → Bool → Word
  second : ClockPhase → Bool → Word
  pulse : ClockPhase → Word

def Trace.live (t : Trace) (s : Nat) (p : ClockPhase) (n : Nat) : Prop :=
  t.pulse p n ∨ (p=p0 ∧ n=s)

def Trace.switchTag (t : Trace) (s : Nat) (keep : Word)
    (p : ClockPhase) (j : Bool) (n : Nat) : Prop :=
  Sum (t.second (prev p) j) (t.pulse (prev p)) n ∨
  (p=p1 ∧ ∃ y, 0 < y ∧ s+y=n ∧ t.pulse p0 y) ∨
  (p=p0 ∧ ¬keep n)

/-- These are local hypotheses for the arithmetic subsystem, not claims that
the finite octal palette implements it. That is a separate proof obligation. -/
structure Laws (s : Nat) (keep : Word) (t : Trace) : Prop where
  pulse : ∀ p n, t.pulse p n ↔ Sum (t.first (prev p) false) (t.first (prev p) true) n
  first : ∀ p j n, t.first p j n ↔ t.live s p n ∧ ¬t.switchTag s keep p j n
  second : ∀ p j n, t.second p j n ↔ t.live s p n ∧ t.switchTag s keep p j n

def solution (s : Nat) (keep : Word) : Trace where
  first p _ := First s keep p
  second p _ := Second s keep p
  pulse := Pulse s keep

theorem solution_laws (hs : 0<s) (hodd : s%2=1) (hk : Down keep) :
    Laws s keep (solution s keep) where
  pulse _ _ := pulse_iff hs
  first _ _ _ := first_iff hs hodd hk
  second _ _ _ := second_iff hs hodd hk

theorem sum_congr {A B A' B' : Word}
    (ha : ∀ m, m<n → (A m ↔ A' m)) (hb : ∀ m, m<n → (B m ↔ B' m)) :
    Sum A B n ↔ Sum A' B' n := by
  constructor
  · rintro ⟨x,y,hx,hy,he,h1,h2⟩
    exact ⟨x,y,hx,hy,he,(ha x (by omega)).mp h1,(hb y (by omega)).mp h2⟩
  · rintro ⟨x,y,hx,hy,he,h1,h2⟩
    exact ⟨x,y,hx,hy,he,(ha x (by omega)).mpr h1,(hb y (by omega)).mpr h2⟩

def Agree (u v : Trace) (n : Nat) : Prop :=
  ∀ p, (u.pulse p n ↔ v.pulse p n) ∧
    ∀ j, (u.first p j n ↔ v.first p j n) ∧ (u.second p j n ↔ v.second p j n)

theorem agree_switch {u v : Trace} (hs : 0<s) (j : Bool)
    (ih : ∀ m, m<n → Agree u v m) :
    u.switchTag s keep p j n ↔ v.switchTag s keep p j n := by
  apply or_congr
  · exact sum_congr (fun m h => ((ih m h _).2 j).2) (fun m h => (ih m h _).1)
  apply or_congr _ Iff.rfl
  apply and_congr Iff.rfl
  constructor
  · rintro ⟨y,hy,he,h⟩
    exact ⟨y,hy,he,(ih y (by omega) p0).1.mp h⟩
  · rintro ⟨y,hy,he,h⟩
    exact ⟨y,hy,he,(ih y (by omega) p0).1.mpr h⟩

/-- Causality gives uniqueness; the two main rows now agree as a consequence. -/
theorem laws_unique {u v : Trace} (hs : 0<s) (hu : Laws s keep u) (hv : Laws s keep v)
    (n : Nat) : Agree u v n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro p
    have hp : u.pulse p n ↔ v.pulse p n := by
      rw [hu.pulse,hv.pulse]
      exact sum_congr (fun m h => ((ih m h _).2 _).1) (fun m h => ((ih m h _).2 _).1)
    have hl : u.live s p n ↔ v.live s p n := or_congr hp Iff.rfl
    refine ⟨hp,?_⟩
    intro j
    rw [hu.first,hv.first,hu.second,hv.second,hl,agree_switch hs j ih]
    exact ⟨Iff.rfl,Iff.rfl⟩

theorem solve {t : Trace} (hs : 0<s) (hodd : s%2=1) (hk : Down keep)
    (hl : Laws s keep t) (n : Nat) (p : ClockPhase) (j : Bool) :
    (t.pulse p n ↔ Pulse s keep p n) ∧
    (t.first p j n ↔ First s keep p n) ∧
    (t.second p j n ↔ Second s keep p n) :=
  ⟨(laws_unique hs hl (solution_laws hs hodd hk) n p).1,
    (laws_unique hs hl (solution_laws hs hodd hk) n p).2 j⟩

theorem main_active {t : Trace} (hs : 0<s) (hodd : s%2=1) (hk : Down keep)
    (hl : Laws s keep t) (p : ClockPhase) (j : Bool) (n : Nat) :
    (t.first p j n ∨ t.second p j n) ↔ Active s keep p n := by
  obtain ⟨_,h1,h2⟩ := solve hs hodd hk hl n p j
  rw [h1,h2]
  constructor
  · rintro (h|h)
    · exact first_active hk h
    · exact h.1
  · intro h
    by_cases ha : First s keep p n
    · exact Or.inl ha
    · exact Or.inr ⟨h,ha⟩

theorem uninterrupted_first :
    First s allOn p n ↔ ∃ i : Nat, n=coeff p * (s*16^i) := by
  constructor
  · rintro ⟨x,⟨⟨i,hi⟩,_⟩,h⟩
    exact ⟨i,by rw [h,hi]⟩
  · rintro ⟨i,hi⟩
    exact ⟨_,⟨⟨i,rfl⟩,True.intro⟩,hi⟩

theorem diagonal (ha : E s allOn a)
    (hn : n=coeff (prev p)*(a+a)) : First s allOn p n := by
  cases p <;> simp only [prev,coeff] at hn
  · exact first0.mpr (by
      have H : n=16*a := by omega
      rw [H]
      exact e_up ha True.intro)
  all_goals exact ⟨a,ha,by simp only [coeff]; omega⟩

theorem first_only_diagonal (hs : 0<s)
    (ha : E s keep a) (hb : E s keep b)
    (hn : n=coeff (prev p)*(a+b)) (hf : First s keep p n) : a=b := by
  obtain ⟨z,hz,he⟩ := hf
  cases p <;> simp only [prev,coeff] at hn he
  · obtain ⟨u,_,_,ha',hb'⟩ :=
      scaled_four hs down_allOn (keep:=allOn)
        (a:=a) (b:=b) (c:=a) (d:=b) (z:=z)
        ⟨ha.1,True.intro⟩ ⟨hb.1,True.intro⟩ ⟨ha.1,True.intro⟩ ⟨hb.1,True.intro⟩
        ⟨hz.1,True.intro⟩ (by omega)
    omega
  all_goals
    obtain ⟨ha',hb',_⟩ := four_equal ha hb ha hb hz (by omega)
    omega

theorem uninterrupted_second (hs : 0<s) :
    Second s allOn p n ↔ ∃ i j : Nat, i<j ∧
      n=coeff (prev p)*(s*16^i + s*16^j) := by
  constructor
  · rintro ⟨(⟨a,b,ha,hb,hn⟩|⟨rfl,rfl⟩),hnot⟩
    · have hne : a≠b := by
        intro he
        exact hnot (diagonal ha (by rwa [←he] at hn))
      obtain ⟨i,rfl⟩ := ha.1
      obtain ⟨j,rfl⟩ := hb.1
      by_cases h : i<j
      · exact ⟨i,j,h,hn⟩
      · have hnij : i ≠ j := by
          rintro rfl
          exact hne rfl
        exact ⟨j,i,by omega,by rwa [Nat.add_comm]⟩
    · exact (hnot (first0.mpr (e_seed True.intro))).elim
  · rintro ⟨i,j,hij,he⟩
    have hi : E s allOn (s*16^i) := ⟨⟨i,rfl⟩,True.intro⟩
    have hj : E s allOn (s*16^j) := ⟨⟨j,rfl⟩,True.intro⟩
    refine ⟨Or.inl ⟨_,_,hi,hj,he⟩,?_⟩
    intro hf
    have hlt := Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_right (by decide : 1<(16:Nat)) hij) hs
    exact Nat.ne_of_lt hlt (first_only_diagonal hs hi hj he hf)

/-- The predicate requested at the first c-clock row. -/
theorem clockSupport_iff :
    ClockSupport n ↔ Active 1 allOn p0 n := by
  have h := main_active (by decide : 0<1) (by decide) down_allOn
    (solution_laws (s:=1) (by decide) (by decide) down_allOn) p0 false n
  change (First 1 allOn p0 n ∨ Second 1 allOn p0 n) ↔ _ at h
  rw [←h,uninterrupted_first,uninterrupted_second (by decide : 0<1)]
  simp only [ClockSupport,prev,coeff,Nat.one_mul]

theorem uninterrupted_main {t : Trace} (hl : Laws 1 allOn t) (n : Nat) (j : Bool) :
    (t.first p0 j n ∨ t.second p0 j n) ↔ ClockSupport n :=
  (main_active (by decide) (by decide) down_allOn hl p0 j n).trans clockSupport_iff.symm

end Clocks
end StopOctal
