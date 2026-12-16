import MovingLights

/-! Explicit witnesses for the seven variable pulse types.  Truncated
subtraction causes no loss: each Boolean gate fires only after 27s. -/
namespace Moving.AddressBook
open StopOctal Moving.Addr Moving.Early Moving.Catalogue
variable {n x y w i j k l a b u v r t : Nat} {p : Int} {X Y z : Mark} {I : Ink} {F : Rules}

theorem primary_index (hn : 15≤n) (h : Primary n k) : k<n ∧ k≠1 := by
  unfold Primary at h;omega

theorem secondary_index (h : Auxiliary n k) : k<n ∧ k≠1 := by
  unfold Auxiliary at h;omega

theorem primary_t (h : Primary n k) : (if 0<k ∧ k%2=0 then 11 else 8)=8 := by
  unfold Primary at h;split <;> omega

theorem secondary_t (h : Auxiliary n k) : (if 0<k ∧ k%2=0 then 11 else 8)=11 := by
  unfold Auxiliary at h;split <;> omega

theorem spark_Z (hn : 15≤n) (a : Awake I) (h : I.bit 0 (i+19*I.s)) :
    Spark n I .Z i 0 := by
  have := a.bit _ _ h
  have t : 0<n ∧ 0≠1 := by omega
  have g : I.bit 0 (i-3*I.s+22*I.s) := by rw [show i-3*I.s+22*I.s=i+19*I.s by omega];exact h
  exact ⟨.J,.Y 0,2*I.s,i-3*I.s,0,0,8,8,trivial,t,⟨rfl,rfl⟩,
    Ray.single hn trivial rfl,Ray.yVal hn a t g,by decide,by decide,rfl,by omega,rfl⟩

theorem spark_U (hn : 15≤n) (a : Awake I) (hk : k<n ∧ k≠1) (h : I.bit k (i+18*I.s)) :
    Spark n I (.U k) i 0 := by
  have := a.bit _ _ h
  have g : I.bit k (i-4*I.s+22*I.s) := by rw [show i-4*I.s+22*I.s=i+18*I.s by omega];exact h
  exact ⟨.E0 .D,.Y k,3*I.s,i-4*I.s,0,0,9,8,trivial,hk,⟨rfl,rfl⟩,
    Ray.single hn trivial rfl,Ray.yVal hn a hk g,by decide,by decide,rfl,by omega,rfl⟩

theorem spark_T (hn : 15≤n) (a : Awake I) (hk : k<n ∧ k≠1) (h : I.bit k (i+14*I.s)) :
    Spark n I (.T k) i 0 := by
  have := a.bit _ _ h
  have g : I.bit k (i-4*I.s+18*I.s) := by rw [show i-4*I.s+18*I.s=i+14*I.s by omega];exact h
  exact ⟨.E0 .D,.X k,3*I.s,i-4*I.s,0,0,9,11,trivial,hk.1,⟨rfl,rfl⟩,
    Ray.single hn trivial rfl,Ray.xVal hn a hk.1 hk.2 g,by decide,by decide,rfl,by omega,rfl⟩

theorem spark_K (hn : 15≤n) (a : Awake I) (hk : Primary n k ∧ Auxiliary n l)
    (h : both (I.bit k) (I.bit l) (i+27*I.s)) : Spark n I (.K k l) i 0 := by
  obtain ⟨r,t,h1,h2,eq⟩ := h
  have := a.bit _ _ h1;have := a.bit _ _ h2
  have h3 := primary_index hn hk.1
  have h4 := secondary_index hk.2
  have a1 := Ray.tVal hn h3 (i:=r-14*I.s) (I:=I)
    (by rw [show r-14*I.s+14*I.s=r by omega];exact h1)
  have a2 := Ray.tVal hn h4 (i:=t-14*I.s) (I:=I)
    (by rw [show t-14*I.s+14*I.s=t by omega];exact h2)
  rw [primary_t hk.1] at a1
  rw [secondary_t hk.2] at a2
  exact ⟨.T k,.T l,_,_,0,0,8,11,h3,h4,.inl ⟨rfl,rfl⟩,a1,a2,by decide,by decide,rfl,by omega,rfl⟩

theorem spark_B (hn : 15≤n) (a : Awake I) (hk : Primary n k ∧ Auxiliary n l)
    (h : both (I.bit k) (I.bit l) (i+14*I.s)) : Spark n I (.B k l) i 0 := by
  have := a.sum h
  have g := Ray.kVal hn hk (i:=i-13*I.s) (I:=I)
    (by rw [show i-13*I.s+27*I.s=i+14*I.s by omega];exact h)
  exact ⟨.K k l,.P,_,12*I.s,0,0,4,6,hk,trivial,⟨rfl,rfl⟩,g,
    Ray.single hn trivial rfl,by decide,by decide,rfl,by omega,rfl⟩

theorem spark_S (hn : 15≤n) (ho : n%2=1) (a : Coherent n I) (b : Bool)
    (h : I.record (i+10*I.s)) : Spark n I (.S b) i 0 := by
  have := a.record _ h
  have t := choose_aux hn ho b
  have v := secondary_index t
  have g := Ray.tVal hn v (i:=i-4*I.s) (I:=I)
    (by rw [a.copy,show i-4*I.s+14*I.s=i+10*I.s by omega];exact h)
  rw [secondary_t t] at g
  exact ⟨.E0 .D,.T (chosen n b),3*I.s,_,0,0,9,11,trivial,v,⟨rfl,rfl⟩,
    Ray.single hn trivial rfl,g,by decide,by decide,rfl,by omega,rfl⟩

theorem spark_R (hn : 15≤n) (ho : n%2=1) (a : Coherent n I) (b : Bool)
    (h : I.record (i+10*I.s)) : Spark n I (.R b) i 0 := by
  have := a.record _ h
  have v := secondary_index (choose_aux hn ho b)
  have g := Ray.uVal hn v (i:=i-8*I.s) (I:=I)
    (by rw [a.copy,show i-8*I.s+18*I.s=i+10*I.s by omega];exact h)
  exact ⟨.UV,.U (chosen n b),7*I.s,_,0,0,11,8,trivial,v,⟨rfl,rfl⟩,
    Ray.single hn trivial rfl,g,by decide,by decide,rfl,by omega,rfl⟩

end Moving.AddressBook
