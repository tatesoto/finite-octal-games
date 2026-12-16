import ShortNeed
import ShortLayout

/-! Physical timing in Appendix A of the fixed binary game.
    All inequalities are over integers. The sets of displacements are exact
    on guaranteed rails and are upper envelopes on optional pulse rails.
    We use the formal board without a special case for its size. -/
namespace Octal.Binary.Short.Board.Timing

variable {P A : Type} {R C τ d x y k l : Int} {t u s : Shape}

def Main (C k : Int) : Prop := ∃ i : Int, 0 ≤ i ∧ k = i*C
def Twin (R C k : Int) : Prop := ∃ i : Int, 1 ≤ i ∧ k = i*C - 2*R
def Pair (R C k : Int) : Prop := Main C k ∨ Twin R C k
def Tower (R C k : Int) : Prop :=
  ∃ i : Int, 3 ≤ i ∧ i*R < 2*C ∧ i%2=1 ∧ k = -(i*R)

/-- Allowed high displacement from the formal address, ignoring whether
    a pulse fires. No false lower bound on the variable rails is needed. -/
def Occurs (R C : Int) (s : Shape) (k : Int) : Prop :=
  match s with
  | .N => Tower R C k
  | .lane .padY _ => k=0 ∨ k=C-2*R
  | .lane .X _ | .lane .Y _ => Pair R C k
  | .lane .U r => Main C k ∨ (master r=true ∧ Twin R C k)
  | .lane .T _ | .sum _ _ | .Z => Main C k
  | .E _ | .O _ => False
  | _ => k=0

/-- All allowed occurrences are high, independently of every gate bit. -/
def certain : Shape → Bool
  | .lane .U r => master r
  | .lane .T _ | .sum _ _ | .Z | .E _ | .O _ => false
  | _ => true

def chosen (R : Int) (s : Shape) : Int :=
  if s = .N then -3*R else 0

/-- A unit of nominal time is C/100. -/
structure Frame (R C τ d : Int) : Prop where
  pos : 0 < R
  wide : 100*R < τ
  size : C=100*τ
  split : -τ < 100*(d-τ*10) ∧ 100*(d-τ*10)<τ

theorem frame_of_layout {ι : Type} (z : Layout ι)
    (h : -z.tick < 100*(d-z.tick*10) ∧ 100*(d-z.tick*10)<z.tick) :
    Frame z.R z.C z.tick d := by
  refine ⟨z.rpos,?_,rfl,h⟩
  have := z.rpos
  have := z.wide
  unfold Layout.tick
  omega

theorem Frame.scale (f : Frame R C τ d) :
    0 < τ ∧ 0 < C ∧ 3*R < C ∧ 2*R < d ∧ d < C := by
  have := f.pos
  have := f.wide
  have := f.size
  have := f.split
  omega

structure Timed (τ : Int) (s : Shape) (x : Int) : Prop where
  below : -τ < 100*(x-τ*paint start s)
  above : ready s=true → 100*(x-τ*paint start s)<τ

theorem of_nominal {T : Int} (hp : 0 < τ) (hl : paint start t ≤ T)
    (he : ready t=true → T=paint start t)
    (hx : -τ < 100*(x-τ*T) ∧ 100*(x-τ*T)<τ) : Timed τ t x := by
  constructor
  · have := Int.mul_le_mul_of_nonneg_left hl (show 0 ≤ τ by omega)
    omega
  · intro hr
    rw [←he hr]
    exact hx.2

set_option maxHeartbeats 800000 in
theorem minimum (t : Shape) :
    493 ≤ paint start t ∧
    (single t=true → ready t=true) ∧
    (ready t=true → certain t=true) ∧
    (paint par t % 2=1 → 1003 ≤ paint start t) ∧
    (single t=true → paint start t ≤ 2500) ∧
    (single t=false → 3490 ≤ paint start t) := by
  have h : shapes.all (fun s => decide (493 ≤ paint start s ∧
      (single s=true → ready s=true) ∧
      (ready s=true → certain s=true) ∧
      (paint par s % 2=1 → 1003 ≤ paint start s) ∧
      (single s=true → paint start s ≤ 2500) ∧
      (single s=false → 3490 ≤ paint start s)))=true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp h t (all_shapes t))

theorem Occurs.range (h : Occurs R C t k) :
    (t=.N ∧ Tower R C k) ∨
    (t≠.N ∧ Pair R C k ∧ (single t=true → k=0)) := by
  by_cases ht : t=.N
  · subst t;exact .inl ⟨rfl,h⟩
  right
  refine ⟨ht,?_⟩
  have zer : Pair R C 0 := .inl ⟨0,by decide,by simp⟩
  have pad : Pair R C (C-2*R) := .inr ⟨1,by decide,by simp⟩
  unfold Occurs at h
  split at h
  · contradiction
  · rcases h with rfl|rfl <;> simp [single,zer,pad]
  · simp [single,h]
  · simp [single,h]
  · exact ⟨h.imp_right And.right,by simp [single]⟩
  · exact ⟨.inl h,by simp [single]⟩
  · exact ⟨.inl h,by simp [single]⟩
  · exact ⟨.inl h,by simp [single]⟩
  · contradiction
  · contradiction
  · subst k;exact ⟨zer,fun _ => rfl⟩

theorem Occurs.bounds (h : Occurs R C t k) (f : Frame R C τ d) :
    -τ*towerAdjustment t ≤ k ∧ (single t=true → k ≤ 0) ∧ (t≠.N → 0 ≤ k) := by
  have := f.pos
  have := f.scale
  have := f.size
  rcases h.range with ⟨rfl,i,h₁,h₂,_,rfl⟩|⟨hn,hk,hz⟩
  · have := Int.mul_le_mul_of_nonneg_right h₁ (show 0 ≤ R by omega)
    simp only [towerAdjustment,single]
    exact ⟨by omega, fun _ => by omega, fun hh => (hh rfl).elim⟩
  · have hz' : 0 ≤ k := by
      rcases hk with ⟨i,hi,rfl⟩|⟨i,hi,rfl⟩
      · exact Int.mul_nonneg hi (by omega)
      · have := Int.mul_le_mul_of_nonneg_right hi (show 0 ≤ C by omega)
        omega
    have ha : towerAdjustment t=0 := by unfold towerAdjustment;split <;> simp_all
    rw [ha]
    exact ⟨by omega, fun hs => by rw [hz hs]; omega, fun _ => hz'⟩

theorem Occurs.rail (h : Occurs R C t k) (cc : ∃ q : Int, C=2*q*R) :
    ∃ z : Int, k=z*R ∧ 2*(z%2).toNat=eta t := by
  rcases h.range with ⟨rfl,i,_,_,hi,rfl⟩|⟨hn,hk,_⟩
  · exact ⟨-i,by rw [Int.neg_mul],by simp only [eta]; omega⟩
  · have ha : eta t=0 := by unfold eta;split <;> simp_all
    obtain ⟨q,rfl⟩ := cc
    rcases hk with ⟨i,_,rfl⟩|⟨i,_,rfl⟩
    · refine ⟨2*(i*q),?_,by omega⟩
      rw [←Int.mul_assoc,←Int.mul_assoc,Int.mul_comm i 2,Int.mul_assoc 2 i q]
    · refine ⟨2*(i*q)-2,?_,by omega⟩
      rw [Int.sub_mul,←Int.mul_assoc,←Int.mul_assoc,Int.mul_comm i 2,Int.mul_assoc 2 i q]

theorem ready_site (hr : ready t=true) (f : Frame R C τ d) :
    certain t=true ∧ Occurs R C t (chosen R t) ∧ chosen R t ≤ 0 := by
  refine ⟨(minimum t).2.2.1 hr,?_⟩
  have := f.scale
  have := f.pos
  by_cases h : t=.N
  · subst t
    simp only [chosen,ite_true,Occurs,Tower]
    exact ⟨⟨3,by decide,by omega,by decide,by omega⟩,by omega⟩
  · have zer : Main C 0 := ⟨0,by decide,by simp⟩
    simp only [chosen,ite_eq_right h]
    refine ⟨?_,by omega⟩
    unfold Occurs
    split <;> first | contradiction | exact .inl zer | exact rfl | simp [ready,single] at hr

end Octal.Binary.Short.Board.Timing
