import MovingStampPulse

namespace Moving.AddressBook
open Moving.Addr Moving.Addr.Demand Moving.Early
variable {n i j x v l : Nat} {z : Mark} {I : Ink} {G : Int → Prop}

theorem tower_on (t : towerAt n x) : ∃ i, x+i*radix n=crown n := by
  have e := (shifted (radix n) x (crown n-x)).mp (by rw [Nat.add_sub_of_le t.1,t.2])
  obtain ⟨i,h⟩ := e
  exact ⟨i,by rw [Nat.mul_comm i,← h,Nat.add_sub_of_le t.1]⟩

theorem tower_spot (h : 4≤render n G I x) (t : towerAt n x) :
    ∃ z i j, HighSpot n I x (render n G I x) z i j := by
  have h0 : 0<x := Nat.pos_of_ne_zero (by rintro rfl;rw [start_render] at h;omega)
  obtain ⟨i,hx⟩ := tower_on t
  have hv := along_tower G I h0 hx
  have hc : loc n .Q=crown n := by rw [loc,←crown_eq];simp
  have hd : loc n .N=crown n := hc
  unfold Bands.Tower at hv
  rcases (show render n G I x=5 ∧ i=0 ∨ render n G I x=4 ∧ i%2=1 ∧ 3≤i ∧ i≤2*depth n+1 by omega) with ⟨q,rfl⟩|⟨q,w⟩
  · rw [q]
    simp only [Nat.zero_mul,Nat.add_zero] at hx
    exact ⟨.Q,0,0,trivial,by simp [hx,hc],⟨List.mem_cons.mpr (.inl rfl),by simp⟩,
      by change 0*I.s≤0;omega,.inl rfl,by simp,fun _ => hx,by simp,by simp,by simp,fun _ => Nat.zero_le _,by decide⟩
  · rw [q]
    exact ⟨.N,0,i,trivial,by simp [hd,hx],⟨List.mem_cons.mpr (.inl rfl),by simp⟩,
      by change 0*I.s≤0;omega,.inr (.inr rfl),by simp,by simp,by simp,fun _ => ⟨rfl,w.1,w.2.1,w.2.2,rfl⟩,
      by simp,fun _ => Nat.zero_le _,by decide⟩

theorem high_spot (hn : 15≤n) (ho : n%2=1) (ha : Awake I) (h : 4≤render n G I x) :
    ∃ z i j, HighSpot n I x (render n G I x) z i j := by
  have hx : 0<x := Nat.pos_of_ne_zero (by rintro rfl;rw [start_render] at h;omega)
  by_cases t : towerAt n x
  · exact tower_spot h t
  by_cases q : ∃ c : Stone,c.At n x
  · obtain ⟨c,u⟩ := q
    have st := stroke (J:=G) (I:=I) hn u
    rw [st] at h ⊢
    have l := (brightness n G x).1
    obtain ⟨p,r⟩ := stamp_render hn ho ha l h
    have d := u.1.2.2.2
    exact ⟨c.root,c.row,c.shift,u.1.1,u.2,p.label,p.time,by omega,p.special,
      fun e => False.elim (u.1.2.2.1 e),fun e => False.elim (u.1.2.2.1 e),
      fun e => False.elim (u.1.2.1 e),fun _ _ => ⟨_,l,rfl⟩,p.first,h⟩
  · rw [render_misc hx t q] at h
    have := (brightness n G x).1
    omega

end Moving.AddressBook
