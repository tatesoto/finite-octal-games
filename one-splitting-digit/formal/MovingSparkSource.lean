import MovingLights

/-! Constant-height ignition sources. For each mark we choose one
ordered pair of witnesses; no uniqueness of the actual move is needed. -/
namespace Moving.AddressBook
open StopOctal Moving.Addr Moving.Early Moving.Catalogue
variable {n x y w i j k l a b u v r t : Nat} {p : Int} {X Y z : Mark} {I : Ink} {F : Rules}

theorem source_M (hn : 15≤n) (I : Ink) : Spark n I (.M) (1*I.s) 0 :=
  ⟨.Q,.pM,0,0*I.s,0,0,5,4,trivial,trivial,⟨.inl rfl,rfl⟩,
    Ray.queen hn I,Ray.single hn trivial rfl,by decide,by decide,rfl,by omega,rfl⟩

theorem source_L (hn : 15≤n) (I : Ink) (e : Edge) : Spark n I (.L e) (1*I.s) 0 :=
  ⟨.Q,.pL e,0,0*I.s,0,0,5,4,trivial,trivial,⟨.inl rfl,rfl⟩,
    Ray.queen hn I,Ray.single hn trivial rfl,by decide,by decide,rfl,by omega,rfl⟩

theorem source_E0 (hn : 15≤n) (I : Ink) (e : Edge) : Spark n I (.E0 e) (3*I.s) 0 :=
  ⟨.M,.L e,1*I.s,1*I.s,0,0,5,4,trivial,trivial,.inl ⟨rfl,rfl⟩,
    Ray.single hn trivial rfl,Ray.single hn trivial rfl,by decide,by decide,rfl,by omega,rfl⟩

theorem source_J (hn : 15≤n) (I : Ink) : Spark n I (.J) (2*I.s) 0 :=
  ⟨.L .D,.pJ,1*I.s,0*I.s,0,0,4,4,trivial,trivial,⟨rfl,rfl⟩,
    Ray.single hn trivial rfl,Ray.single hn trivial rfl,by decide,by decide,rfl,by omega,rfl⟩

theorem source_I (hn : 15≤n) (I : Ink) : Spark n I (.I) (2*I.s) 0 :=
  ⟨.L .D,.pI,1*I.s,0*I.s,0,0,4,4,trivial,trivial,⟨rfl,rfl⟩,
    Ray.single hn trivial rfl,Ray.single hn trivial rfl,by decide,by decide,rfl,by omega,rfl⟩

theorem source_phase2 (hn : 15≤n) (I : Ink) : Spark n I (.phase2 .origin) (2*I.s) 0 :=
  ⟨.L .D,.pPhase2 .origin,1*I.s,0*I.s,0,0,4,4,trivial,trivial,⟨rfl,rfl⟩,
    Ray.single hn trivial rfl,Ray.single hn trivial rfl,by decide,by decide,rfl,by omega,rfl⟩

theorem source_phase (hn : 15≤n) (I : Ink) : Spark n I (.phase .origin) (4*I.s) 0 :=
  ⟨.L .D,.phase2 .origin,1*I.s,2*I.s,0,0,4,4,trivial,trivial,⟨rfl,rfl⟩,
    Ray.single hn trivial rfl,Ray.single hn trivial rfl,by decide,by decide,rfl,by omega,rfl⟩

theorem source_O (hn : 15≤n) (I : Ink) : Spark n I (.O) (5*I.s) 0 :=
  ⟨.Q,.phase .origin,0,4*I.s,0,0,5,4,trivial,trivial,⟨.inl rfl,rfl⟩,
    Ray.queen hn I,Ray.single hn trivial rfl,by decide,by decide,rfl,by omega,rfl⟩

theorem source_W (hn : 15≤n) (I : Ink) : Spark n I (.W) (2*I.s) 0 :=
  ⟨.pW,.L .V,0*I.s,1*I.s,0,0,4,4,trivial,trivial,⟨rfl,rfl⟩,
    Ray.single hn trivial rfl,Ray.single hn trivial rfl,by decide,by decide,rfl,by omega,rfl⟩

theorem source_WW (hn : 15≤n) (I : Ink) : Spark n I (.WW) (4*I.s) 0 :=
  ⟨.L .H,.W,1*I.s,2*I.s,0,0,4,4,trivial,trivial,⟨rfl,rfl⟩,
    Ray.single hn trivial rfl,Ray.single hn trivial rfl,by decide,by decide,rfl,by omega,rfl⟩

theorem source_A (hn : 15≤n) (I : Ink) : Spark n I (.A) (6*I.s) 0 :=
  ⟨.L .V,.WW,1*I.s,4*I.s,0,0,4,4,trivial,trivial,⟨rfl,rfl⟩,
    Ray.single hn trivial rfl,Ray.single hn trivial rfl,by decide,by decide,rfl,by omega,rfl⟩

theorem source_E (hn : 15≤n) (I : Ink) : Spark n I (.E) (4*I.s) 0 :=
  ⟨.L .G,.W,1*I.s,2*I.s,0,0,4,4,trivial,trivial,⟨rfl,rfl⟩,
    Ray.single hn trivial rfl,Ray.single hn trivial rfl,by decide,by decide,rfl,by omega,rfl⟩

theorem source_P (hn : 15≤n) (I : Ink) : Spark n I (.P) (12*I.s) 0 :=
  ⟨.O,.A,5*I.s,6*I.s,0,0,12,14,trivial,trivial,⟨rfl,rfl⟩,
    Ray.single hn trivial rfl,Ray.single hn trivial rfl,by decide,by decide,rfl,by omega,rfl⟩

theorem source_UV (hn : 15≤n) (I : Ink) : Spark n I (.UV) (7*I.s) 0 :=
  ⟨.E0 .D,.E0 .V,3*I.s,3*I.s,0,0,9,8,trivial,trivial,⟨rfl,rfl⟩,
    Ray.single hn trivial rfl,Ray.single hn trivial rfl,by decide,by decide,rfl,by omega,rfl⟩

theorem source_RR (hn : 15≤n) (I : Ink) : Spark n I (.RR) (7*I.s) 0 :=
  ⟨.E0 .C₀,.E0 .D,3*I.s,3*I.s,0,0,8,9,trivial,trivial,⟨rfl,rfl⟩,
    Ray.single hn trivial rfl,Ray.single hn trivial rfl,by decide,by decide,rfl,by omega,rfl⟩

theorem source_X (hn : 15≤n) (hk : k<n) (h : seeds (2*I.s) i j) :
    Spark n I (.X k) i j := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨.L .D,.pX k,1*I.s,0*I.s,0,0,4,4,trivial,hk,⟨rfl,rfl⟩,
      Ray.single hn trivial rfl,Ray.single hn hk rfl,by decide,by decide,rfl,by omega,rfl⟩
  · exact ⟨.L .D,.pX k,1*I.s,1,0,2,4,4,trivial,hk,⟨rfl,rfl⟩,
      Ray.single hn trivial rfl,Ray.px hn hk I,by decide,by decide,rfl,by omega,rfl⟩

theorem source_FF (hn : 15≤n) (hk : k<n ∧ k≠1) (h : seeds (2*I.s) i j) :
    Spark n I (.phase2 (.gate k)) i j := by
  have t : Live (0*I.s) (i-2*I.s) j := by unfold seeds at h;unfold Live;omega
  exact ⟨.L .D,.pPhase2 (.gate k),1*I.s,i-2*I.s,0,j,4,4,trivial,hk,⟨rfl,rfl⟩,
    Ray.single hn trivial rfl,Ray.tint hn hk (u:=0) rfl (by simp) (by simp) t,
    by decide,by decide,rfl,by unfold seeds at h;omega,(Nat.zero_add _).symm⟩

theorem source_F (hn : 15≤n) (hk : k<n ∧ k≠1) (h : seeds (4*I.s) i j) :
    Spark n I (.phase (.gate k)) i j := by
  have t : Live (2*I.s) (i-2*I.s) j := by unfold seeds at h;unfold Live;omega
  exact ⟨.L .D,.phase2 (.gate k),1*I.s,i-2*I.s,0,j,4,4,trivial,hk,⟨rfl,rfl⟩,
    Ray.single hn trivial rfl,Ray.tint hn hk (u:=2) rfl (by simp) (by simp) t,
    by decide,by decide,rfl,by unfold seeds at h;omega,(Nat.zero_add _).symm⟩

theorem source_Y (hn : 15≤n) (hk : k<n ∧ k≠1) (h : seeds (5*I.s) i j) :
    Spark n I (.Y k) i j := by
  have t : Live (4*I.s) (i-I.s) j := by unfold seeds at h;unfold Live;omega
  exact ⟨.Q,.phase (.gate k),0,i-I.s,0,j,5,4,trivial,hk,⟨.inl rfl,rfl⟩,
    Ray.queen hn I,Ray.tint hn hk (u:=4) rfl (by simp) (by simp) t,
    by decide,by decide,rfl,by unfold seeds at h;omega,(Nat.zero_add _).symm⟩

end Moving.AddressBook
