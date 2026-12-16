import ShortBG

/-! Uniform short-shift repair, replacing finite local sweeps. -/
namespace StopOctal.Short

/-- At most seven horizontal displacements are needed. -/
theorem shift_repair {d : Nat} (hd : Shift d) :
    Shift (d+2) ∨ (2 < d ∧ Shift (d-2)) ∨
    Shift (d+4) ∨ (4 < d ∧ Shift (d-4)) ∨
    (8 < d ∧ Shift (d-8)) ∨ (16 < d ∧ Shift (d-16)) ∨ d=A := by
  rcases hd with ⟨h|h,hb⟩ | ⟨h,hb,hc,he⟩ | ⟨h,hb,hc,he,hf⟩ |
    rfl | rfl | rfl | rfl | rfl | rfl
  · left; left; unfold P at *; omega
  · right; left; refine ⟨by omega,.inl ?_⟩; unfold P at *; omega
  · by_cases h1 : d=64
    · subst d; decide
    by_cases h2 : d=P-64
    · subst d; decide
    by_cases h3 : d=A
    · subst d; decide
    left; right; right; left
    unfold P A at *
    omega
  · right; left; refine ⟨by omega,.inr (.inl ?_)⟩
    unfold P A at *
    omega
  all_goals decide

def Near (x n y : Nat) : Prop :=
  0<y ∧ y≠x ∧ y/64=x/64 ∧ background y=background x ∧ y<n ∧ Shift (n-y)

theorem near_left {x d u : Nat} (hc : u < x%64) (hu : 0<u)
    (he : u%2=0) (hd : Shift (d+u)) :
    Near x (x+d) (x-u) := by
  have hq : (x-u)/64=x/64 := by omega
  have hp : (x-u)%2=x%2 := by omega
  refine ⟨by omega,by omega,hq,?_,by omega,?_⟩
  · unfold background; rw [hq,hp]
  · rwa [show x+d-(x-u)=d+u by omega]

theorem near_right {x d u : Nat} (hc : x%64+u<64) (hu : 0<u)
    (he : u%2=0) (hd : u<d ∧ Shift (d-u)) :
    Near x (x+d) (x+u) := by
  have hq : (x+u)/64=x/64 := by omega
  have hp : (x+u)%2=x%2 := by omega
  refine ⟨by omega,by omega,hq,?_,by omega,?_⟩
  · unfold background; rw [hq,hp]
  · rw [show x+d-(x+u)=d-u by omega]; exact hd.2

def Usable (x : Nat) : Prop := x%64=5 ∨ (9≤x%64 ∧ x%64≤47)

theorem repair {x n : Nat} (hc : Usable x) (hn : x<n) (hd : Shift (n-x))
    (he : ¬(x%64=5 ∧ n=x+A)) :
    ∃ y, Near x n y := by
  let d := n-x
  have h : n=x+d := by dsimp [d]; omega
  unfold Usable at hc
  rw [h]
  rcases shift_repair (d:=d) hd with h'|h'|h'|h'|h'|h'|h'
  · exact ⟨_,near_left (by omega) (by decide) (by decide) h'⟩
  · exact ⟨_,near_right (by omega) (by decide) (by decide) h'⟩
  · exact ⟨_,near_left (by omega) (by decide) (by decide) h'⟩
  · exact ⟨_,near_right (by omega) (by decide) (by decide) h'⟩
  · exact ⟨_,near_right (by omega) (by decide) (by decide) h'⟩
  · exact ⟨_,near_right (by omega) (by decide) (by decide) h'⟩
  · rw [h']
    exact ⟨_,near_left (u:=8) (by omega) (by decide) (by decide) (by decide)⟩

theorem only_source {x m : Nat} (hc : x%64=5) (hm : m<x+A)
    (hd : Shift (x+A-m)) (he : background m=background x) : m=x := by
  have h0 := shift_bounds hd
  unfold background H at he
  unfold A P at *
  have hq : m/64=x/64 := by omega
  unfold Shift P A at hd
  omega

theorem only_extra {x n : Nat} (hc : x%64=5) (hm : x+A<n)
    (hd : Shift (n-(x+A))) (he : background n=background x) : n=x+P+8 := by
  have h0 := shift_bounds hd
  unfold background H at he
  unfold A P at *
  have hq : n/64=x/64+16777216 := by omega
  unfold Shift P A at hd
  omega

end StopOctal.Short
