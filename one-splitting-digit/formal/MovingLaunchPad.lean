import MovingRays

/-! On non-tower marked pages the compulsory whole-removal fires
are precisely the pad seeds. The centre of pX is a repaired low cell. -/
namespace Moving.AddressBook
open StopOctal Moving.Addr Moving.Early Moving.Catalogue
variable {n x y w i j k l a b u v r t : Nat} {p : Int} {X Y z : Mark} {I : Ink} {F : Rules}

def Flag (n : Nat) (z : Mark) (i j : Nat) :=
  z.ground.toNat=0 ∧ ∃ k,peg n k z ∧ bar n i j=(k:Int)

def Starts (n : Nat) (I : Ink) (z : Mark) (i j : Nat) :=
  Flag n z i j ∨ Spark n I z i j

theorem Flag.first (g : z.ground.toNat=0) (f : peg n 0 z) : Flag n z 0 0 :=
  ⟨g,0,f,by simp [bar]⟩

theorem stamp_one (n : Nat) : bar n 1 1=(depth n:Int) := by
  rw [bar,Int.natCast_one,Int.one_mul,pitch]
  exact Int.add_sub_cancel _ _

theorem stamp_two (n : Nat) : bar n 1 2=↑(depth n-1) := by
  rw [bar,Int.natCast_one,Int.one_mul,pitch]
  have f (m : Nat) (h : 1≤m) : (m:Int)+1-(↑(2:Nat):Int)=↑(m-1) := by omega
  exact f (depth n) (by have := slope n;omega)

theorem peg_lit (I : Ink) (b : peg n k z) :
    z.ground.toNat=0 ∧ validHit n I z k := by
  have h0 : bar n 0 0=0 := by simp [bar]
  have h1 := stamp_one n
  have h2 := stamp_two n
  cases z <;> try exact False.elim b
  case pX c =>
    refine ⟨rfl,?_⟩
    rcases b.2 with t|t|t
    · exact ⟨0,0,(congrArg (fun r : Nat => (r:Int)) t).trans h0.symm,.inl (.inl ⟨rfl,(Nat.zero_mul _).symm⟩)⟩
    · exact ⟨1,2,(congrArg (fun r : Nat => (r:Int)) t).trans h2.symm,.inl (.inr ⟨rfl,rfl,c,rfl⟩)⟩
    · exact ⟨1,1,(congrArg (fun r : Nat => (r:Int)) t).trans h1.symm,.inr ⟨⟨c,rfl⟩,rfl,rfl⟩⟩
  case pPhase2 c =>
    cases c
    · change k=0 at b;subst k;exact ⟨rfl,0,0,h0.symm,.inl (.inl ⟨rfl,(Nat.zero_mul _).symm⟩)⟩
    · rcases b.2.2 with t|t
      · exact ⟨rfl,0,0,(congrArg (fun r : Nat => (r:Int)) t).trans h0.symm,.inl (.inl ⟨rfl,by simp⟩)⟩
      · exact ⟨rfl,1,2,(congrArg (fun r : Nat => (r:Int)) t).trans h2.symm,.inl (.inr ⟨rfl,by simp⟩)⟩
  all_goals change k=0 at b;subst k;exact ⟨rfl,0,0,h0.symm,.inl (.inl ⟨rfl,(Nat.zero_mul _).symm⟩)⟩

theorem pad_lit (hn : 15≤n) (hz : z.valid n) (zn : z≠.N) (zq : z≠.Q)
    (h : Page n z x p) (hx : radix n<x) (I : Ink)
    (a : whole n (fun k => Demand.J n k) (pad n) x) :
    z.ground.toNat=0 ∧ validHit n I z p := by
  rcases a with ⟨_,t,_⟩|⟨i,_,rfl,_⟩|⟨w,j,v,t⟩
  · omega
  · have hq := h.column
    rw [Int.natCast_add,Int.natCast_mul,radix_eq,Int.add_mul_emod_self_right] at hq
    apply False.elim (Mark.noQ hn z hz zq zn ?_)
    rw [←crown_eq,crown,Int.natCast_add,Int.natCast_mul,radix_eq,Int.add_mul_emod_self_right,hq]
  · have u : Page n w x j := t
    have e : w≠.N := by rintro rfl;contradiction
    obtain rfl := h.same hn hz (peg_ok v).1 zn e u
    rw [h.unique u]
    exact peg_lit I v

theorem Starts.hook (hn : 15≤n) (hz : z.valid n) (h : Page n z x p) (f : p=bar n i j)
    (hw : allow F 0 x ↔ whole n (fun k => Demand.J n k) (pad n) x)
    (e : Starts n I z i j) :
    Bands.Hook F (render n (Demand.J n) I) (move n+I.s*span n) x z.ground.toNat := by
  rcases e with ⟨g,k,t,u⟩|s
  · refine .inl ⟨hw.mpr (.inr (.inr ⟨z,k,t,?_⟩)),g⟩
    rw [←u,←f];exact h
  exact s.hook hn hz h f

theorem launch_pad (hz : z.valid n) (p0 : peg n 0 z) (q : must I z i j) :
    Flag n z i j := by
  have h1 := stamp_one n
  have h2 := stamp_two n
  cases z <;> try exact False.elim p0
  case pX k =>
    rcases (q.allowed) with (⟨rfl,t⟩|⟨rfl,rfl,_⟩)|⟨_,rfl,rfl⟩
    · rw [t,Nat.zero_mul];exact Flag.first rfl ⟨hz,.inl rfl⟩
    · exact ⟨rfl,depth n-1,⟨hz,.inr (.inl rfl)⟩,h2⟩
    · exact ⟨rfl,depth n,⟨hz,.inr (.inr rfl)⟩,h1⟩
  case pPhase2 c =>
    cases c
    case gate c =>
      rcases q with ⟨rfl,t⟩|⟨rfl,t⟩
      · rw [t,Nat.zero_mul];exact Flag.first rfl ⟨hz.1,hz.2,.inl rfl⟩
      · rw [t,Nat.zero_mul,Nat.zero_add];exact ⟨rfl,depth n-1,⟨hz.1,hz.2,.inr rfl⟩,h2⟩
    case origin =>
      have h : i=0 ∧ j=0 := by
        simp [must,allowed,active,paired,singles,plug] at q;omega
      obtain ⟨rfl,rfl⟩ := h
      exact Flag.first rfl rfl
  all_goals
    have h : i=0 ∧ j=0 := by
      simp [must,allowed,active,paired,singles,plug] at q;omega
    obtain ⟨rfl,rfl⟩ := h
    exact Flag.first rfl rfl

end Moving.AddressBook
