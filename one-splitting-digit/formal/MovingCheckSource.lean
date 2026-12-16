import MovingLights

/-! A permitted low XOR from a pair of high children must equal
the column's base colour, and must fall on a genuinely active cell. -/
namespace Moving.AddressBook
open StopOctal Moving.Addr Moving.Early Moving.Catalogue
variable {n x y w i j k l a b u v r t : Nat} {p : Int} {X Y z : Mark} {I : Ink} {F : Rules}

def Checked (I : Ink) (z : Mark) (i j a b u v : Nat) :=
  (u ^^^ v)=z.ground.toNat ∧ active I z (i+a+I.s) (j+b)

theorem Checked.exchange (h : Checked I z i j a b u v) : Checked I z a b i j v u := by
  unfold Checked
  rw [Nat.xor_comm,Nat.add_comm a i,Nat.add_comm b j]
  exact h

theorem Checked.fixed (p : paired z=none) (q : singles z=some (k,l))
    (g : (u ^^^ v)=z.ground.toNat) (t : i+a+I.s=k*I.s) (d : j+b=0) :
    Checked I z i j a b u v := by
  refine ⟨g,?_⟩
  simp only [active,p,q]
  exact .inl ⟨d,t⟩

theorem Checked.pair (p : paired z=some (k,l)) (g : (u ^^^ v)=z.ground.toNat)
    (f : Live (k*I.s) (i+a+I.s) (j+b)) : Checked I z i j a b u v := by
  refine ⟨g,?_⟩
  simp only [active,p];exact f

theorem Checked.dynamic (p : paired z=none) (q : singles z=none)
    (g : (u ^^^ v)=z.ground.toNat) (d : j+b=0) (e : ignition I (i+a+I.s) z) :
    Checked I z i j a b u v := by
  refine ⟨g,?_⟩
  simp only [active,p,q];exact ⟨d,e⟩

theorem HighSpot.tower_result (q : HighSpot n I x u X i j)
    (h : X=.Q ∨ X=.N) (odd : (u ^^^ 4)%2=1) : i=0 ∧ j=0 ∧ u=5 := by
  rcases h with t|t
  · exact q.towerQ t
  · rw [(q.towerN t).2.2.2.2] at odd;contradiction

theorem verify_M (f : HighSpot n I x u X i j)
    (g : HighSpot n I y v (.pM) a b) (h : X=.Q ∨ X=.N) (par : (u ^^^ v)%2=1) :
    Checked I (.M) i j a b u v := by
  obtain ⟨rfl,rfl,rfl⟩ := g.one (u:=0) (v:=4) rfl (by simp)
  obtain ⟨rfl,rfl,rfl⟩ := f.tower_result h par
  exact Checked.fixed rfl (k:=1) (l:=5) rfl rfl (by omega) rfl

theorem verify_L {e : Edge} (f : HighSpot n I x u X i j)
    (g : HighSpot n I y v (.pL e) a b) (h : X=.Q ∨ X=.N) (par : (u ^^^ v)%2=1) :
    Checked I (.L e) i j a b u v := by
  obtain ⟨rfl,rfl,rfl⟩ := g.one (u:=0) (v:=4) rfl (by simp)
  obtain ⟨rfl,rfl,rfl⟩ := f.tower_result h par
  exact Checked.fixed rfl (k:=1) (l:=4) rfl rfl (by omega) rfl

theorem verify_E0 {e : Edge} (f : HighSpot n I x u (.M) i j)
    (g : HighSpot n I y v (.L e) a b) :
    Checked I (.E0 e) i j a b u v := by
  obtain ⟨rfl,rfl,rfl⟩ := g.one (u:=1) (v:=4) rfl (by simp)
  obtain ⟨rfl,rfl,rfl⟩ := f.one (u:=1) (v:=5) rfl (by simp)
  cases e
  case D => exact Checked.fixed rfl (k:=3) (l:=9) rfl rfl (by omega) rfl
  all_goals exact Checked.fixed rfl (k:=3) (l:=8) rfl rfl (by omega) rfl

theorem verify_J (f : HighSpot n I x u (.L .D) i j)
    (g : HighSpot n I y v (.pJ) a b) :
    Checked I (.J) i j a b u v := by
  obtain ⟨rfl,rfl,rfl⟩ := g.one (u:=0) (v:=4) rfl (by simp)
  obtain ⟨rfl,rfl,rfl⟩ := f.one (u:=1) (v:=4) rfl (by simp)
  exact Checked.fixed rfl (k:=2) (l:=8) rfl rfl (by omega) rfl

theorem verify_I (f : HighSpot n I x u (.L .D) i j)
    (g : HighSpot n I y v (.pI) a b) :
    Checked I (.I) i j a b u v := by
  obtain ⟨rfl,rfl,rfl⟩ := g.one (u:=0) (v:=4) rfl (by simp)
  obtain ⟨rfl,rfl,rfl⟩ := f.one (u:=1) (v:=4) rfl (by simp)
  exact Checked.fixed rfl (k:=2) (l:=8) rfl rfl (by omega) rfl

theorem verify_phase2 (f : HighSpot n I x u (.L .D) i j)
    (g : HighSpot n I y v (.pPhase2 .origin) a b) :
    Checked I (.phase2 .origin) i j a b u v := by
  obtain ⟨rfl,rfl,rfl⟩ := g.one (u:=0) (v:=4) rfl (by simp)
  obtain ⟨rfl,rfl,rfl⟩ := f.one (u:=1) (v:=4) rfl (by simp)
  exact Checked.fixed rfl (k:=2) (l:=4) rfl rfl (by omega) rfl

theorem verify_phase (f : HighSpot n I x u (.L .D) i j)
    (g : HighSpot n I y v (.phase2 .origin) a b) :
    Checked I (.phase .origin) i j a b u v := by
  obtain ⟨rfl,rfl,rfl⟩ := g.one (u:=2) (v:=4) rfl (by simp)
  obtain ⟨rfl,rfl,rfl⟩ := f.one (u:=1) (v:=4) rfl (by simp)
  exact Checked.fixed rfl (k:=4) (l:=4) rfl rfl (by omega) rfl

theorem verify_O (f : HighSpot n I x u X i j)
    (g : HighSpot n I y v (.phase .origin) a b) (h : X=.Q ∨ X=.N) (par : (u ^^^ v)%2=1) :
    Checked I (.O) i j a b u v := by
  obtain ⟨rfl,rfl,rfl⟩ := g.one (u:=4) (v:=4) rfl (by simp)
  obtain ⟨rfl,rfl,rfl⟩ := f.tower_result h par
  exact Checked.fixed rfl (k:=5) (l:=12) rfl rfl (by omega) rfl

theorem verify_W (f : HighSpot n I x u (.pW) i j)
    (g : HighSpot n I y v (.L .V) a b) :
    Checked I (.W) i j a b u v := by
  obtain ⟨rfl,rfl,rfl⟩ := g.one (u:=1) (v:=4) rfl (by simp)
  obtain ⟨rfl,rfl,rfl⟩ := f.one (u:=0) (v:=4) rfl (by simp)
  exact Checked.fixed rfl (k:=2) (l:=4) rfl rfl (by omega) rfl

theorem verify_WW (f : HighSpot n I x u (.L .H) i j)
    (g : HighSpot n I y v (.W) a b) :
    Checked I (.WW) i j a b u v := by
  obtain ⟨rfl,rfl,rfl⟩ := g.one (u:=2) (v:=4) rfl (by simp)
  obtain ⟨rfl,rfl,rfl⟩ := f.one (u:=1) (v:=4) rfl (by simp)
  exact Checked.fixed rfl (k:=4) (l:=4) rfl rfl (by omega) rfl

theorem verify_A (f : HighSpot n I x u (.L .V) i j)
    (g : HighSpot n I y v (.WW) a b) :
    Checked I (.A) i j a b u v := by
  obtain ⟨rfl,rfl,rfl⟩ := g.one (u:=4) (v:=4) rfl (by simp)
  obtain ⟨rfl,rfl,rfl⟩ := f.one (u:=1) (v:=4) rfl (by simp)
  exact Checked.fixed rfl (k:=6) (l:=14) rfl rfl (by omega) rfl

theorem verify_E (f : HighSpot n I x u (.L .G) i j)
    (g : HighSpot n I y v (.W) a b) :
    Checked I (.E) i j a b u v := by
  obtain ⟨rfl,rfl,rfl⟩ := g.one (u:=2) (v:=4) rfl (by simp)
  obtain ⟨rfl,rfl,rfl⟩ := f.one (u:=1) (v:=4) rfl (by simp)
  exact Checked.fixed rfl (k:=4) (l:=12) rfl rfl (by omega) rfl

theorem verify_P (f : HighSpot n I x u (.O) i j)
    (g : HighSpot n I y v (.A) a b) :
    Checked I (.P) i j a b u v := by
  obtain ⟨rfl,rfl,rfl⟩ := g.one (u:=6) (v:=14) rfl (by simp)
  obtain ⟨rfl,rfl,rfl⟩ := f.one (u:=5) (v:=12) rfl (by simp)
  exact Checked.fixed rfl (k:=12) (l:=6) rfl rfl (by omega) rfl

theorem verify_UV (f : HighSpot n I x u (.E0 .D) i j)
    (g : HighSpot n I y v (.E0 .V) a b) :
    Checked I (.UV) i j a b u v := by
  obtain ⟨rfl,rfl,rfl⟩ := g.one (u:=3) (v:=8) rfl (by simp)
  obtain ⟨rfl,rfl,rfl⟩ := f.one (u:=3) (v:=9) rfl (by simp)
  exact Checked.fixed rfl (k:=7) (l:=11) rfl rfl (by omega) rfl

theorem verify_RR (f : HighSpot n I x u (.E0 .C₀) i j)
    (g : HighSpot n I y v (.E0 .D) a b) :
    Checked I (.RR) i j a b u v := by
  obtain ⟨rfl,rfl,rfl⟩ := g.one (u:=3) (v:=9) rfl (by simp)
  obtain ⟨rfl,rfl,rfl⟩ := f.one (u:=3) (v:=8) rfl (by simp)
  exact Checked.fixed rfl (k:=7) (l:=12) rfl rfl (by omega) rfl

theorem verify_X (f : HighSpot n I x u (.L .D) i j)
    (g : HighSpot n I y v (.pX k) a b) :
    Checked I (.X k) i j a b u v := by
  obtain ⟨rfl,rfl,rfl⟩ := f.one (u:=1) (v:=4) rfl (by simp)
  obtain ⟨h,rfl⟩ := g.px
  exact Checked.pair (k:=2) (l:=8) rfl rfl (by unfold seeds at h;unfold Live;omega)

theorem verify_FF (f : HighSpot n I x u (.L .D) i j)
    (g : HighSpot n I y v (.pPhase2 (.gate k)) a b) :
    Checked I (.phase2 (.gate k)) i j a b u v := by
  obtain ⟨rfl,rfl,rfl⟩ := f.one (u:=1) (v:=4) rfl (by simp)
  obtain ⟨h,rfl⟩ := g.tint (u:=0) (v:=4) rfl (by simp) (by simp)
  exact Checked.pair (k:=2) (l:=4) rfl rfl (by unfold Live at h ⊢;omega)

theorem verify_F (f : HighSpot n I x u (.L .D) i j)
    (g : HighSpot n I y v (.phase2 (.gate k)) a b) :
    Checked I (.phase (.gate k)) i j a b u v := by
  obtain ⟨rfl,rfl,rfl⟩ := f.one (u:=1) (v:=4) rfl (by simp)
  obtain ⟨h,rfl⟩ := g.tint (u:=2) (v:=4) rfl (by simp) (by simp)
  exact Checked.pair (k:=4) (l:=4) rfl rfl (by unfold Live at h ⊢;omega)

theorem verify_Y (f : HighSpot n I x u X i j)
    (g : HighSpot n I y v (.phase (.gate k)) a b) (h : X=.Q ∨ X=.N)
    (par : (u ^^^ v)%2=1) : Checked I (.Y k) i j a b u v := by
  obtain ⟨r,rfl⟩ := g.tint (u:=4) (v:=4) rfl (by simp) (by simp)
  obtain ⟨rfl,rfl,rfl⟩ := f.tower_result h par
  exact Checked.pair (k:=5) (l:=11) rfl rfl (by unfold Live at r ⊢;omega)

end Moving.AddressBook
