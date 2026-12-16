import MovingHeavy

namespace Moving.Plain
open StopOctal
variable {R : Rules} {r m n z j a k : Nat} (g : Deck R r m)

theorem prior (ha : 0<a) (hu : a≤r) :
    k*r<a+j*r ↔ k≤j := by
  constructor
  · intro v
    apply Nat.le_of_not_gt
    intro e
    have := Nat.mul_le_mul_right r (show j+1≤k from e)
    rw [Nat.succ_mul] at this
    omega
  · intro v
    have := Nat.mul_le_mul_right r v
    omega

theorem before (e : k≤j) : a+j*r-k*r=a+(j-k)*r := by
  have := Nat.mul_le_mul_right r e
  rw [Nat.sub_mul];omega

include g

theorem stripe (ih : Earlier R r n) (e : n=2+j*r) : game R n=track j := by
  subst n
  have hr := g.wide
  have he := g.mul j
  have a : (2+j*r)%2=0 := by omega
  have miss : ¬O R (2+j*r) (track j) := by
    have odd (k : Nat) (ko : k%2=1) (hk : k*r<2+j*r) :
        track j≠game R (2+j*r-k*r) := by
      have u := (prior (by decide : 0<2) (by omega : 2≤r)).mp hk
      have lt : 2+j*r-k*r<2+j*r := by
        have := Nat.mul_pos (show 0<k by omega) g.positive
        omega
      rw [(ih _ lt).stripe (j-k) (before u)]
      unfold track;omega
    rw [even_axis g ih a (by unfold track;omega) (by unfold track;omega)]
    rintro (⟨h,_⟩|⟨h,v⟩|⟨h,v⟩)
    · exact g.closed j h
    · exact odd 1 (by decide) (by simpa using h) (by simpa using v)
    · exact odd m g.odd h v
  apply (game_spec _ _).unique
  refine ⟨miss,?_⟩
  intro z hz
  unfold track at hz
  have hj : 1≤j := by omega
  have h : r<2+j*r := by have := Nat.mul_le_mul_right r hj;omega
  rcases (show z=0 ∨ z=1 by omega) with rfl|rfl
  · refine .inr (.inl ⟨r,(g.steps r g.even).mpr (.inl rfl),h,?_⟩)
    have eq : 2+j*r-r=2+(j-1)*r := by simpa using (before (r:=r) (a:=2) hj)
    rw [(ih _ (by omega)).stripe (j-1) eq]
    unfold track;omega
  · exact (odds g ih a (by omega)).1

theorem all (n : Nat) : Laws R r n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    exact ⟨light g ih,heavy g ih,fun _ e => stripe g ih e,four g ih⟩

theorem cap (n : Nat) : game R n≤5 := by
  obtain h|h : n%2=0 ∨ n%2=1 := by omega
  · exact ((all g n).heavy h).2.2
  · rw [(all g n).light h,flip];omega

theorem options (he : n%2=0) (l : z≠1) (q : z≠3) :
    O R n z ↔ Axis R r m n z :=
  even_axis g (fun t _ => all g t) he l q

end Moving.Plain
