import MovingParity

namespace Moving.Plain
open StopOctal
variable {R : Rules} {r m n z : Nat} (g : Deck R r m) (ih : Earlier R r n)

include g ih

theorem both_even (a : n%2=1) (h : r<n) : O R n 0 ∧ O R n 2 := by
  have h0 := g.wide
  by_cases b : n≤2*r
  · have p := take g (n:=n) (j:=2) (by decide) (by omega) (by omega) (by omega)
    have q := take g (n:=n) (j:=4) (by decide) (by omega) (by omega) (by omega)
    rw [(ih 2 (by omega)).stripe 0 (by simp)] at p
    rw [(ih 4 (by omega)).four rfl] at q
    exact ⟨p,q⟩
  obtain ⟨j,v,u⟩ := Bands.neighbors (x:=2) h0 (by decide) (by decide) (by omega : 2*r<n)
  have par := g.mul j
  have hr := g.even
  have p := take g (n:=n) (j:=2+j*r) (by omega) (by omega) u (by omega)
  have q := take g (n:=n) (j:=2+j*r+r) (by omega) v (by omega) (by omega)
  rw [(ih _ (by omega)).stripe j rfl] at p
  rw [(ih _ v).stripe (j+1) (by rw [Nat.succ_mul,Nat.add_assoc])] at q
  unfold track at p q
  by_cases e : j%2=0
  · rw [e] at p
    rw [show (j+1)%2=1 by omega] at q
    exact ⟨p,q⟩
  · rw [show j%2=1 by omega] at p
    rw [show (j+1)%2=0 by omega] at q
    exact ⟨q,p⟩

theorem light (a : n%2=1) : game R n=flip r n := by
  have miss : ¬ O R n (flip r n) := by
    rw [axis g (fun k hk ha => by
      obtain ⟨u,v,_⟩ := (ih k hk).heavy (by omega)
      unfold flip;omega)]
    rintro (⟨_,e⟩|⟨v,e⟩|⟨v,e⟩)
    · unfold flip at e;omega
    · have b := g.even
      rw [(ih _ (by have := g.wide;omega)).light (by omega)] at e
      have x := adjacent g v
      unfold flip at x e
      omega
    · have b := g.mul m
      rw [(ih _ (by have := g.long;omega)).light (by omega)] at e
      have x := opposite g g.odd v
      unfold flip at x e
      omega
  apply (game_spec _ _).unique
  refine ⟨miss,?_⟩
  intro z hz
  by_cases v : n≤r
  · rw [first_page g v] at hz
    exact .inl ⟨g.opening n v a,by omega⟩
  have h := g.even
  obtain ⟨p,q⟩ := both_even g ih a (by omega)
  have v1 := adjacent g (n:=n) (by omega)
  have x := (ih (n-r) (by have := g.wide;omega)).light (by omega)
  have zz : z=0 ∨ z=2 ∨ z=game R (n-r) := by
    unfold flip at x hz v1;omega
  rcases zz with e|e|e
  · exact e.symm ▸ p
  · exact e.symm ▸ q
  · exact .inr (.inl ⟨r,(g.steps _ h).mpr (.inl rfl),by omega,e⟩)

end Moving.Plain
