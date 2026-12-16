import MovingLight

namespace Moving.Plain
open StopOctal
variable {R : Rules} {r m n z j : Nat} (g : Deck R r m) (ih : Earlier R r n)

include g ih

theorem odds (a : n%2=0) (p : 0<n) : O R n 1 ∧ (r<n → O R n 3) := by
  have hr := g.wide
  have u := g.even
  have t := take g (n:=n) (j:=n-1) (by omega) (by omega) (by omega) (by omega)
  rw [(ih (n-1) (by omega)).light (by omega)] at t
  by_cases e : n≤r
  · rw [first_page g (by omega)] at t
    exact ⟨t,fun h => False.elim (by omega)⟩
  have v := take g (n:=n) (j:=n-1-r) (by omega) (by omega) (by omega) (by omega)
  rw [(ih _ (by omega)).light (by omega)] at v
  have h := adjacent g (n:=n-1) (by omega)
  unfold flip at t v h
  by_cases y : page r (n-1)%2=0
  · rw [y] at t
    rw [show page r (n-1-r)%2=1 by omega] at v
    exact ⟨t,fun _ => v⟩
  · rw [show page r (n-1)%2=1 by omega] at t
    rw [show page r (n-1-r)%2=0 by omega] at v
    exact ⟨v,fun _ => t⟩

theorem first_even (a : n%2=0) (e : n≤r) : game R n≤2 := by
  apply Nat.le_of_not_gt
  intro l
  have v : O R n 2 := (game_spec R n).2 _ l
  rw [even_axis g ih a (by decide) (by decide)] at v
  have := g.long
  unfold Axis at v
  omega

theorem heavy (a : n%2=0) :
    game R n≠1 ∧ game R n≠3 ∧ game R n≤5 := by
  by_cases p : n=0
  · have e : game R n=0 := by
      apply Nat.eq_zero_of_not_pos
      intro x
      have t := (even_axis g ih a (z:=0) (by decide) (by decide)).mp ((game_spec R n).2 0 x)
      rcases t with ⟨q,_⟩|⟨q,_⟩|⟨q,_⟩
      · have := q.1;omega
      · omega
      · omega
    omega
  obtain ⟨o,t⟩ := odds g ih a (by omega)
  have e := (game_spec R n).1
  refine ⟨fun h => e (h.symm ▸ o),?_,?_⟩
  · by_cases u : n≤r
    · have := first_even g ih a u;omega
    · exact fun h => e (h.symm ▸ t (by omega))
  · apply Nat.le_of_not_gt
    intro h
    have x (z : Nat) (e : z≠0) (f : z≠1) (b : z≠3) (y : z≤5) :
        z=game R (n-r) ∨ z=game R (n-m*r) := by
      have := (even_axis g ih a f b).mp ((game_spec R n).2 z (by omega))
      unfold Axis at this
      omega
    have x2 := x 2 (by decide) (by decide) (by decide) (by decide)
    have x4 := x 4 (by decide) (by decide) (by decide) (by decide)
    have x5 := x 5 (by decide) (by decide) (by decide) (by decide)
    omega

theorem four (e : n=4) : game R n=2 := by
  have a : n%2=0 := by omega
  have h := first_even g ih a (by have := g.wide;omega)
  have u := (heavy g ih a).1
  have w : game R n≠0 := fun z => (game_spec _ _).1 (.inl ⟨e.symm ▸ g.four,z⟩)
  omega

end Moving.Plain
