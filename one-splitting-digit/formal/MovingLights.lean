import MovingRays

/-! Projection of active paired and pulsed high cells to explicit rays.
Inactive pulses never become rays, regardless of the background tint. -/
namespace Moving.AddressBook
open StopOctal Moving.Addr Moving.Early Moving.Catalogue
variable {n x y w i j k l a b u v r t : Nat} {p : Int} {X Y z : Mark} {I : Ink} {F : Rules}

theorem Ray.px (hn : 15≤n) (hk : k<n) (I : Ink) : Ray n I (.pX k) 1 2 4 := by
  refine Ray.cell hn hk (by simp) (by simp) (by decide) ?_
  intro l _
  simp [Ink.stripe,paired,singles]

theorem Ray.tint (hn : 15≤n) (hz : z.valid n) (p : paired z=some (u,v))
    (ex : ∀ k, z≠.X k) (ey : ∀ k,z≠.Y k)
    (f : Live (u*I.s) i j) : Ray n I z i j v := by
  refine Ray.cell hn hz (pair_at p).2 (pair_at p).1 (by unfold Live at f;omega) ?_
  intro l _
  simp only [Ink.stripe,p]
  unfold Ink.pairInk
  rcases f with ⟨rfl,t⟩|⟨rfl,t⟩
  · rw [ite_eq_left rfl,ite_eq_left t]
    split
    · exact False.elim (ex _ rfl)
    · exact False.elim (ey _ rfl)
    · rfl
  · rw [ite_eq_right (by decide),ite_eq_left t,ite_eq_right (by decide)]

theorem HighSpot.tint (q : HighSpot n I x t z i j) (p : paired z=some (u,v))
    (ex : ∀ k, z≠.X k) (ey : ∀ k,z≠.Y k) :
    Live (u*I.s) i j ∧ t=v := by
  have f := q.live p
  refine ⟨f,?_⟩
  obtain ⟨l,_,e⟩ := q.data (pair_at p).1 (pair_at p).2
  simp only [Ink.stripe,p] at e
  unfold Ink.pairInk at e
  rcases f with ⟨rfl,d⟩|⟨rfl,d⟩
  · rw [ite_eq_left rfl,ite_eq_left d] at e
    split at e
    · exact False.elim (ex _ rfl)
    · exact False.elim (ey _ rfl)
    · exact e
  · rw [ite_eq_right (by decide),ite_eq_left d,ite_eq_right (by decide)] at e;exact e

theorem HighSpot.px (q : HighSpot n I x t (.pX k) i j) :
    seeds 0 i j ∧ t=4 := by
  obtain ⟨l,hl,e⟩ := q.data (by simp) (by simp)
  have := q.high
  simp [Ink.stripe,paired,singles] at e
  split at e
  · exact ⟨by unfold seeds;omega,e⟩
  · omega

theorem Ray.xVal (hn : 15≤n) (a : Awake I) (hk : k<n) (b : k≠1)
    (h : I.bit k (i+18*I.s)) : Ray n I (.X k) i 0 11 := by
  refine Ray.cell hn hk (by simp) (by simp) (by decide) ?_
  intro l _
  have h0 := a.bit _ _ h
  change I.pairInk (.X k) 2 8 i 0 l=11
  rw [Ink.pairInk,ite_eq_left rfl,ite_eq_left (by omega)]
  exact dropInk.true_at ⟨b,h⟩ _ _

theorem Ray.yVal (hn : 15≤n) (a : Awake I) (hk : k<n ∧ k≠1)
    (h : I.bit k (i+22*I.s)) : Ray n I (.Y k) i 0 8 := by
  refine Ray.cell hn hk (by simp) (by simp) (by decide) ?_
  intro l _
  have h0 := a.bit _ _ h
  change I.pairInk (.Y k) 5 11 i 0 l=8
  rw [Ink.pairInk,ite_eq_left rfl,ite_eq_left (by omega)]
  exact dropInk.true_at h _ _

theorem HighSpot.x_view (q : HighSpot n I x u (.X k) i j) :
    u=8 ∨ j=0 ∧ u=11 ∧ I.bit k (i+18*I.s) := by
  obtain ⟨l,_,e⟩ := q.data (by simp) (by simp)
  change u=I.pairInk (.X k) 2 8 i j l at e
  unfold Ink.pairInk at e
  rcases q.live (u:=2) (v:=8) rfl with ⟨rfl,d⟩|⟨rfl,d⟩
  · rw [ite_eq_left rfl,ite_eq_left d] at e
    change u=dropInk (k≠1 ∧ I.bit k (i+18*I.s)) 8 11 at e
    unfold dropInk at e;split at e
    · rename_i h;exact .inr ⟨rfl,e,h.2⟩
    exact .inl e
  · rw [ite_eq_right (by decide),ite_eq_left d,ite_eq_right (by decide)] at e;exact .inl e

theorem HighSpot.y_view (q : HighSpot n I x u (.Y k) i j) :
    u=11 ∨ j=0 ∧ u=8 ∧ I.bit k (i+22*I.s) := by
  rcases q.normal (by simp) with rfl|rfl
  · by_cases h : I.bit k (i+22*I.s)
    · obtain ⟨l,_,e⟩ := q.data (by simp) (by simp)
      change u=I.pairInk (.Y k) 5 11 i 0 l at e
      have d : 5*I.s≤i := by have := q.live (u:=5) (v:=11) rfl;unfold Live at this;omega
      rw [Ink.pairInk,ite_eq_left rfl,ite_eq_left d] at e
      change u=dropInk (I.bit k (i+22*I.s)) 11 8 at e
      exact .inr ⟨rfl,e.trans (dropInk.true_at h _ _),h⟩
    exact .inl (q.y_off h)
  exact .inl q.y_twin

theorem Ray.uVal (hn : 15≤n) (hk : k<n ∧ k≠1) (h : I.bit k (i+18*I.s)) :
    Ray n I (.U k) i 0 8 := by
  refine Ray.cell hn hk (by simp) (by simp) (by decide) ?_
  intro l _
  exact dropInk.true_at h l 8

theorem Ray.tVal (hn : 15≤n) (hk : k<n ∧ k≠1) (h : I.bit k (i+14*I.s)) :
    Ray n I (.T k) i 0 (if 0<k ∧ k%2=0 then 11 else 8) := by
  refine Ray.cell hn hk (by simp) (by simp) (by decide) ?_
  intro l _
  exact dropInk.true_at h l _

theorem Ray.kVal (hn : 15≤n) (hk : Primary n k ∧ Auxiliary n l)
    (h : both (I.bit k) (I.bit l) (i+27*I.s)) : Ray n I (.K k l) i 0 4 := by
  refine Ray.cell hn hk (by simp) (by simp) (by decide) ?_
  intro r _
  exact dropInk.true_at h r 4

theorem HighSpot.k_view (q : HighSpot n I x u (.K k l) i j) :
    j=0 ∧ u=4 ∧ both (I.bit k) (I.bit l) (i+27*I.s) := by
  obtain ⟨r,hr,h⟩ := q.data (by simp) (by simp)
  have hv := q.high
  change u=(if j=0 then dropInk (both (I.bit k) (I.bit l) (i+27*I.s)) r 4 else r) at h
  unfold dropInk at h;split at h
  · split at h
    · exact ⟨by assumption,h,by assumption⟩
    · omega
  · omega

end Moving.AddressBook
