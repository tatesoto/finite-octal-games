import MovingRibbonWindow

/-! A ray is a concrete, positive summand with its displacement and colour.
The contact table translates such witnesses in both directions. -/
namespace Moving.AddressBook
open StopOctal Moving.Addr Moving.Early Moving.Catalogue
variable {n x y w i j k l a b u v r t : Nat} {p : Int} {X Y z : Mark} {I : Ink} {F : Rules}

def Ray (n : Nat) (I : Ink) (z : Mark) (i j v : Nat) :=
  ∃ y, 0<y ∧ y+j*radix n=loc n z+i*span n ∧ render n (Demand.J n) I y=v

theorem Ray.cell (hn : 15≤n) (hz : z.valid n) (zn : z≠.N) (zq : z≠.Q) (hj : j≤2)
    (f : ∀ l, l<4 → I.stripe z i j l=v) : Ray n I z i j v := by
  have h : 3*span n<loc n z := (address (geometry hn) hz).1
  have := Stone.bounded_offset n j hj
  let t := loc n z+i*span n-j*radix n
  have he : t+j*radix n=loc n z+i*span n := by unfold t;omega
  have e : (⟨z,i,j⟩ : Stone).At n t := ⟨⟨hz,zn,zq,hj⟩,he⟩
  exact ⟨t,e.positive hn,he,(stroke hn e).trans (f _ (brightness _ _ _).1)⟩

theorem Ray.single (hn : 15≤n) (hz : z.valid n) (s : singles z=some (u,v)) :
    Ray n I z (u*I.s) 0 v :=
  Ray.cell hn hz (single_at s).2.2 (single_at s).2.1 (by decide)
    (fun l _ => I.single (single_at s).1 s l)

theorem Ray.queen (hn : 15≤n) (I : Ink) : Ray n I .Q 0 0 5 := by
  have h : 3*span n<loc n .Q := (address (geometry hn) (show Mark.valid n .Q from trivial)).1
  have m : loc n .Q=crown n := by rw [loc,←crown_eq];simp
  exact ⟨crown n,by omega,by simp [m],render_Q hn _ I⟩

def Spark (n : Nat) (I : Ink) (z : Mark) (i j : Nat) :=
  ∃ X Y a b k l u v, X.valid n ∧ Y.valid n ∧ Route n X Y z ∧
    Ray n I X a k u ∧ Ray n I Y b l v ∧ 4≤u ∧ 4≤v ∧
    z.ground.toNat=(u ^^^ v) ∧ i=a+b+I.s ∧ j=k+l

theorem Spark.hook (hn : 15≤n) (hz : z.valid n) (h : Page n z x p) (f : p=bar n i j)
    (e : Spark n I z i j) :
    Bands.Hook F (render n (Demand.J n) I) (move n+I.s*span n) x z.ground.toNat := by
  obtain ⟨X,Y,a,b,k,l,u,v,hX,hY,c,⟨y,hy,cy,vy⟩,⟨w,hw,cw,vw⟩,hu,hv,g,rfl,rfl⟩ := e
  have ha := high_address hn hX hY hz (.inl c)
  have t := (h.coords hn hz).mpr f
  simp only [Nat.add_mul] at t
  refine .inr ⟨y,w,hy,hw,Demand.lag_pos _ _,by omega,vy.symm ▸ hu,vw.symm ▸ hv,?_,?_⟩
  · rw [vy,vw]
    apply (Bands.same_band 2 _ _).mp
    rw [←g]
    change z.ground.toNat<4
    have := z.ground_range;omega
  · rw [vy,vw,g]

theorem Page.arrival (hn : 15≤n) (hz : z.valid n) (h : Page n z x p)
    (q : HighSpot n I y u X i j) (s : HighSpot n I w v Y a b)
    (c : Contact n X Y z) (eq : y+w+(move n+I.s*span n)=x) :
    p=bar n (i+a+I.s) (j+b) := by
  have := high_address hn q.valid s.valid hz c
  have := q.coord;have := s.coord
  apply (h.coords hn hz).mp
  simp only [Nat.add_mul]
  omega

end Moving.AddressBook
