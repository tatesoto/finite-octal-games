import MovingRendered

/-! Absolute cap and parity, obtained from the explicit table. -/
namespace Moving.AddressBook
open Moving.Addr Moving.Early Moving.Terminal
variable {n x i j a b : Nat} {z : Mark} {G : Int → Prop} {I : Ink}

theorem cap (n : Nat) (G : Int → Prop) (I : Ink) (x : Nat) :
    render n G I x≤17 := by
  rcases tag_render n G I x with e|⟨_,_,_,t,_,_,_,v⟩
  · exact Nat.le_trans e.low (by decide)
  · unfold offset at v;split at v <;> omega

theorem single_high (q : singles z=some (a,b)) : 4≤b := by
  cases z <;> simp [singles] at q <;> try omega
  all_goals rename_i k; cases k <;> simp at q <;> omega

theorem paired_high (q : paired z=some (a,b)) : 4≤b := by
  cases z <;> simp [paired] at q <;> try omega
  all_goals rename_i k; cases k <;> simp at q <;> omega

theorem pulse_low (I : Ink) (z : Mark) (i l : Nat)
    (h : I.pulse z i l<4) : I.pulse z i l=l := by
  cases z <;> simp only [Ink.pulse] at * <;> try rfl
  all_goals unfold dropInk at *;split <;> first | rfl | (split at h <;> try contradiction)
  all_goals first | omega | (split at h <;> omega)

theorem stripe_low (I : Ink) (z : Mark) (i j l : Nat)
    (h : I.stripe z i j l<4) :
    I.stripe z i j l=l ∨ j=1 ∧ I.stripe z i j l=z.ground.toNat := by
  revert h
  rw [Ink.stripe]
  split
  · rename_i u v p
    have hv := paired_high p
    unfold Ink.pairInk
    split
    · split
      · split
        · unfold dropInk;split <;> omega
        · unfold dropInk;split <;> omega
        · omega
      · exact fun _ => .inl rfl
    · split
      · split
        · exact fun _ => .inr ⟨by assumption,rfl⟩
        · omega
      · exact fun _ => .inl rfl
  · split
    · rename_i u v p
      have hv := single_high p
      split
      · omega
      · exact fun _ => .inl rfl
    · split
      · exact fun h => .inl (pulse_low _ _ _ _ h)
      · exact fun _ => .inl rfl

theorem crown_mod (n : Nat) : crown n%radix n=start n%radix n := by
  rw [crown,Nat.add_mul_mod_self_right]

theorem tower_even (h : towerAt n x) : x%2=0 := by
  have hd : 2∣radix n := Nat.dvd_of_mod_eq_zero (even n)
  rw [← Nat.mod_mod_of_dvd x hd,h.2,crown_mod,Nat.mod_mod_of_dvd _ hd,(post n).2.2]

theorem parity_render (hn : 15≤n) (g : Book n G) (I : Ink)
    (x : Nat) (hl : render n G I x<4) : render n G I x%2=x%2 := by
  by_cases hx : x=0
  · rw [hx,start_render]
  by_cases ht : towerAt n x
  · rw [tower_stroke (Nat.pos_of_ne_zero hx) ht] at hl ⊢
    have hv := validate_tower n x
    have he := tower_even ht
    unfold Bands.Tower at hv;omega
  have hb := brightness n G x
  by_cases hs : ∃ c : Stone,c.At n x
  · obtain ⟨c,hc⟩ := hs
    rw [stroke hn hc] at hl ⊢
    rcases stripe_low _ _ _ _ _ hl with e|⟨e,w⟩
    · rw [e,hb.2]
    · rw [w]
      have hh := g.here hn hc
      rw [ite_eq_left e] at hh
      have := c.root.ground_range
      omega
  · rw [render_misc (Nat.pos_of_ne_zero hx) ht hs,hb.2]

end Moving.AddressBook
