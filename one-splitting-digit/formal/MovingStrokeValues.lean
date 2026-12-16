import MovingStroke

namespace Moving.AddressBook
open Moving.Addr Moving.Early Moving.Catalogue Moving.Terminal
variable {n x : Nat} {z : Mark} {G : Int → Prop} {I : Ink}

theorem brightness (n : Nat) (G : Int → Prop) (x : Nat) :
    underlay n G x<4 ∧ underlay n G x%2=x%2 := by
  unfold underlay bg
  split <;> omega

theorem tower_stroke (hx : 0<x) (e : towerAt n x) :
    render n G I x=towerLabel n x := by
  rw [render,ite_eq_right (Nat.ne_of_gt hx),ite_eq_left e]

theorem validate_tower (n x : Nat) :
    Bands.Tower (depth n) (↑((crown n-x)/radix n):Int) (towerLabel n x) :=
  Classical.choose_spec (Plain.occurs (m:=depth n) (i:=((crown n-x)/radix n:Nat)))

theorem render_Q (h : 15≤n) (G : Int → Prop) (I : Ink) : render n G I (crown n)=5 := by
  have a := (address (geometry h) (show Mark.valid n .Q from trivial)).1
  rw [←crown_eq] at a
  have hx : 0<crown n := by omega
  rw [tower_stroke hx ⟨Nat.le_refl _,rfl⟩]
  have b := validate_tower n (crown n)
  rw [Nat.sub_self,Nat.zero_div] at b
  unfold Bands.Tower at b
  omega

theorem Book.low (g : Book n G) (h : 15≤n) (hz : z.valid n) (i : Nat) :
    underlay n G (loc n z+i*span n)=z.ground.toNat := by
  rw [underlay,Int.natCast_add,Int.natCast_mul,loc_ok h hz,span_eq,periodic,g.base z hz]

theorem Book.main (g : Book n G) (h : 15≤n) (hz : z.valid n)
    (zn : z≠.N) (zq : z≠.Q) (I : Ink) (i : Nat) :
    render n G I (loc n z+i*span n)=I.stripe z i 0 z.ground.toNat := by
  have e : (⟨z,i,0⟩ : Stone).At n (loc n z+i*span n) :=
    ⟨⟨hz,zn,zq,by exact Nat.zero_le 2⟩,by simp⟩
  rw [stroke h e,g.low h hz]

theorem Book.here (g : Book n G) (h : 15≤n) {c : Stone} (e : c.At n x) :
    underlay n G x =
      if c.shift=1 then (2+2*(c.root.ground%2)-c.root.ground).toNat else c.root.ground.toNat := by
  have hi : (x:Int)=c.root.addr n+(c.row:Int)*C (ell n)+(-(c.shift:Int))*R (ell n) := by
    have et := congrArg (fun t : Nat => (t:Int)) e.2
    simp only [Int.natCast_add,Int.natCast_mul,radix_eq,span_eq,loc_ok h e.1.1] at et
    rw [Int.neg_mul];omega
  have hull : bg (ell n) G (c.root.addr n+(c.row:Int)*C (ell n))=c.root.ground := by
    rw [periodic,g.base _ e.1.1]
  have par : (c.root.addr n+(c.row:Int)*C (ell n))%2=c.root.ground%2 := by
    unfold bg at hull;split at hull <;> omega
  rw [underlay,hi,translate,hull,par]
  have := e.1.2.2.2
  split <;> split <;> first | rfl | omega

theorem lit (P : Prop) (v w : Nat) :
    Bands.Ink (dropInk P v w) v w P :=
  ⟨fun p => ite_eq_left p,fun q => ite_eq_right q⟩

theorem dropInk.true_at {P : Prop} (h : P) (v w : Nat) : dropInk P v w=w := ite_eq_left h

theorem dropInk.false_at {P : Prop} (h : ¬P) (v w : Nat) : dropInk P v w=v := ite_eq_right h

theorem Ink.single (I : Ink) {z : Mark} (p : paired z=none) {t v : Nat}
    (s : singles z=some (t,v)) (low : Nat) : I.stripe z (t*I.s) 0 low=v := by
  rw [Ink.stripe,p,s]
  simp

theorem witness (h : 15≤n) (g : Book n G) (I : Ink)
    {z : Mark} (hz : z.valid n) (zn : z≠.N) (zq : z≠.Q)
    (p : paired z=none) {t v : Nat} (s : singles z=some (t,v)) :
    ∃ x, render n G I x=v :=
  ⟨loc n z+t*I.s*span n,(g.main h hz zn zq I _).trans (I.single p s _)⟩

theorem occurs (h : 15≤n) (g : Book n G) (I : Ink) {k : Nat}
    (a : k∈[4,5,6,8,9,11,12,14]) : ∃ x, render n G I x=k := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at a
  rcases a with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact witness h g I (z:=.pM) (t:=0) trivial (by decide) (by decide) rfl rfl
  · exact ⟨_,render_Q h G I⟩
  · exact witness h g I (z:=.P) (t:=12) trivial (by decide) (by decide) rfl rfl
  · exact witness h g I (z:=.J) (t:=2) trivial (by decide) (by decide) rfl rfl
  · exact witness h g I (z:=.E0 .D) (t:=3) trivial (by decide) (by decide) rfl rfl
  · exact witness h g I (z:=.UV) (t:=7) trivial (by decide) (by decide) rfl rfl
  · exact witness h g I (z:=.E) (t:=4) trivial (by decide) (by decide) rfl rfl
  · exact witness h g I (z:=.A) (t:=6) trivial (by decide) (by decide) rfl rfl

end Moving.AddressBook
