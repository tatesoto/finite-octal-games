import MovingStrokePage

namespace Moving.AddressBook
open StopOctal Moving.Addr Moving.Early
variable {n x y z i j : Nat} {p : Int} {I : Ink} {G : Int → Prop} {F : Rules}

theorem tower_site (n : Nat) : loc n .Q=crown n := by rw [loc,←crown_eq];simp

theorem Page.tower (h : Page n .Q x p) : (x:Int)=(crown n:Int)+p*R (ell n) := by
  rw [h,crown_eq]

theorem Page.tower_coord (h : Page n .Q x p) :
    x+i*radix n=crown n ↔ (i:Int)= -p := by
  have e := h.tower
  constructor
  · intro eq
    have t : (x:Int)+(i:Int)*R (ell n)=(crown n:Int) := by
      rw [←radix_eq,←Int.natCast_mul,←Int.natCast_add,eq]
    exact cancel_page n (by rw [Int.neg_mul];omega)
  · intro eq
    rw [show p= -(i:Int) by omega,Int.neg_mul,←radix_eq,←Int.natCast_mul] at e
    omega

theorem Page.tower_mod (hn : 15≤n) (h : Page n .Q x p) :
    x%radix n=crown n%radix n := by rw [Page.natural hn (show Mark.valid n .Q from trivial) h,tower_site]

theorem Page.tower_value (hn : 15≤n) (g : Book n G) (I : Ink)
    (h : Page n .Q x p) (hx : 0<x) :
    Bands.Tower (depth n) (-p) (render n G I x) := by
  by_cases v : p≤0
  · have e : ((-p).toNat:Int)= -p := by omega
    have t := along_tower G I hx (h.tower_coord.mpr e)
    rw [e] at t
    exact t
  · have hq := Int.mul_pos (show 0<p by omega) (pos (ell n)).2.2.1
    have he := h.tower
    have t : ¬towerAt n x := fun e => by have := e.1;omega
    have u : ¬∃ c : Stone,c.At n x := fun ⟨_,q⟩ => q.not_Q hn (h.tower_mod hn)
    rw [render_misc hx t u,h.under g trivial]
    change Bands.Tower _ _ (if p%2=0 then 0 else 2)
    unfold Bands.Tower
    split <;> omega

theorem Page.tower_whole (hn : 15≤n) (h : Page n .Q x p) (hb : 2*radix n<x)
    (G : Int → Prop) :
    whole n (fun i => G i) (pad n) x ↔ Bands.Cup (depth n) (-p) := by
  have hp : ¬pad n x := fun a => (pad_column (geometry hn) a).2 h.column
  unfold whole
  rw [or_iff_right (by omega : ¬(0<x ∧ x≤radix n ∧ _)),or_iff_left hp,tower_iff]
  have eq : x=crown n ↔ (0:Int)= -p := by simpa using (h.tower_coord (i:=0))
  constructor
  · rintro (t|⟨i,a,b,c,d⟩)
    · exact .inl (eq.mp t).symm
    · have := h.tower_coord.mp d
      exact .inr (by omega)
  · rintro (t|⟨a,b,c⟩)
    · exact .inl (eq.mpr t.symm)
    · exact .inr ⟨(-p).toNat,by omega,by omega,by omega,h.tower_coord.mpr (by omega)⟩

theorem Page.tower_nosplit (hn : 15≤n) (ho : n%2=1) (ha : Awake I)
    (h : Page n .Q x p) (a : Nat) :
    ¬Bands.Double (render n G I) (move n+I.s*span n) x a := by
  rintro ⟨y,z,_,_,_,eq,hy,hz,_,_⟩
  obtain ⟨_,_,_,s⟩ := high_spot hn ho ha hy
  obtain ⟨_,_,_,t⟩ := high_spot hn ho ha hz
  have c := hit_columns hn ho s.valid t.valid (show Mark.valid n .Q from trivial)
    (s.column hn) (t.column hn) h.column eq
  rcases c with h|h <;> exact h

theorem tower_window (hn : 15≤n) (ho : n%2=1) (ha : Awake I) (g : Book n G)
    (hw : ∀t,allow F 0 t ↔ whole n (fun k => G k) (pad n) t)
    (hx : 2*radix n<x) (h : Page n .Q x p) :
    Bands.Window F (render n G I) (radix n) (depth n*radix n) (move n+I.s*span n) x := by
  have hh (a : Nat) : Bands.Hook F (render n G I) (move n+I.s*span n) x a ↔
      Bands.Cup (depth n) (-p) ∧ a=0 := by
    rw [Bands.Hook,or_iff_left (h.tower_nosplit hn ho ha a),hw,h.tower_whole hn hx]
  have ht := h.tower_value hn g I (by omega)
  have hu := (h.left (by omega)).tower_value hn g I (by omega)
  rw [show -(p-1)= -p+1 by omega] at hu
  have he : x%2=0 := by
    have hd : 2∣radix n := Nat.dvd_of_mod_eq_zero (even n)
    rw [←Nat.mod_mod_of_dvd x hd,h.tower_mod hn,crown_mod,Nat.mod_mod_of_dvd _ hd,(post n).2.2]
  have hm := slope n
  have hp := odd n
  by_cases w : depth n*radix n<x
  · have hv := (h.previous (Nat.le_of_lt w)).tower_value hn g I (by omega)
    rw [show -(p-(depth n:Int))= -p+depth n by omega] at hv
    refine .ladder w he (by omega) (by omega) ?_ ht hu hv
    exact ⟨fun a => ((hh _).mp a).1,fun a => by have := ((hh _).mp a).2;omega,
      fun a => .inl ⟨(hw x).mpr ((h.tower_whole hn hx G).mpr a),rfl⟩⟩
  · have hh' := (height n).1
    have h₁ := post n
    have q : -(p)>2*(depth n:Int)+1 := by
      have mo : x+(2*depth n+1)*radix n<crown n := by
        have hd := Nat.mul_le_mul_right (radix n) hh'
        rw [Nat.succ_mul,Nat.mul_assoc] at hd
        rw [Nat.succ_mul,Nat.mul_assoc,crown]
        omega
      have e := h.tower
      have a : (x:Int)+(↑(2*depth n+1:Nat):Int)*R (ell n)<crown n := by
        rw [←radix_eq,←Int.natCast_mul,←Int.natCast_add];omega
      by_cases k : -p≤(↑(2*depth n+1:Nat):Int)
      · have b := Int.mul_le_mul_of_nonneg_right k (Int.le_of_lt (pos (ell n)).2.2.1)
        rw [Int.neg_mul] at b;omega
      · omega
    unfold Bands.Tower at ht hu
    refine .plain ⟨by omega,by omega,by omega,by omega,by omega⟩ (by omega) ?_
    intro a
    have := ((hh _).mp a).1
    unfold Bands.Cup at this;omega

end Moving.AddressBook
