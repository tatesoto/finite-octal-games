import MovingLaunchPad
import MovingSparkSource
import MovingSparkPulse

/-! Every required start on an ordinary marked column is witnessed by
a legal move or by a whole-removal mark. -/
namespace Moving.AddressBook
open StopOctal Moving.Addr Moving.Early Moving.Catalogue
variable {n x y w i j k l a b u v r t : Nat} {p : Int} {X Y z : Mark} {I : Ink} {F : Rules}

theorem fixed_start (p : paired z=none) (q : singles z=some (u,v)) (ex : ∀ k,z≠.pX k)
    (h : must I z i j) (r : Spark n I z (u*I.s) 0) : Starts n I z i j := by
  simp only [must,allowed,active,plug,p,q] at h
  rcases h with (⟨rfl,rfl⟩|⟨_,_,k,e⟩)|⟨⟨k,e⟩,_⟩
  · exact .inr r
  · exact False.elim (ex k e)
  · exact False.elim (ex k e)

theorem pulse_start (p : paired z=none) (q : singles z=none) (ex : ∀ k,z≠.pX k)
    (h : must I z i j) (r : ignition I i z → Spark n I z i 0) : Starts n I z i j := by
  simp only [must,allowed,active,plug,p,q] at h
  rcases h with ⟨rfl,m⟩|⟨⟨k,e⟩,_⟩
  · exact .inr (r m)
  · exact False.elim (ex k e)

theorem starts_at (hn : 15≤n) (ho : n%2=1) (a : Coherent n I) (hz : z.valid n)
    (zn : z≠.N) (zq : z≠.Q) (h : must I z i j) : Starts n I z i j := by
  have g := a.toAwake
  cases z
  case N => exact False.elim (zn rfl)
  case Q => exact False.elim (zq rfl)
  case pX k => exact .inl (launch_pad hz ⟨hz,.inl rfl⟩ h)
  case pPhase2 c =>
    cases c
    · exact .inl (launch_pad hz rfl h)
    · exact .inl (launch_pad hz ⟨hz.1,hz.2,.inl rfl⟩ h)
  case X k => exact .inr (source_X hn hz h)
  case Y k => exact .inr (source_Y hn hz h)
  case phase2 c =>
    cases c
    · exact fixed_start rfl (u:=2) (v:=4) rfl (by simp) h (source_phase2 hn I)
    · exact .inr (source_FF hn hz h)
  case phase c =>
    cases c
    · exact fixed_start rfl (u:=4) (v:=4) rfl (by simp) h (source_phase hn I)
    · exact .inr (source_F hn hz h)
  case E0 e =>
    have t := source_E0 hn I e
    cases e
    case D => exact fixed_start rfl (u:=3) (v:=9) rfl (by simp) h t
    all_goals exact fixed_start rfl (u:=3) (v:=8) rfl (by simp) h t
  case M => exact fixed_start rfl (u:=1) (v:=5) rfl (by simp) h (source_M hn I)
  case L e => exact fixed_start rfl (u:=1) (v:=4) rfl (by simp) h (source_L hn I e)
  case J => exact fixed_start rfl (u:=2) (v:=8) rfl (by simp) h (source_J hn I)
  case I => exact fixed_start rfl (u:=2) (v:=8) rfl (by simp) h (source_I hn I)
  case O => exact fixed_start rfl (u:=5) (v:=12) rfl (by simp) h (source_O hn I)
  case W => exact fixed_start rfl (u:=2) (v:=4) rfl (by simp) h (source_W hn I)
  case WW => exact fixed_start rfl (u:=4) (v:=4) rfl (by simp) h (source_WW hn I)
  case A => exact fixed_start rfl (u:=6) (v:=14) rfl (by simp) h (source_A hn I)
  case E => exact fixed_start rfl (u:=4) (v:=12) rfl (by simp) h (source_E hn I)
  case P => exact fixed_start rfl (u:=12) (v:=6) rfl (by simp) h (source_P hn I)
  case UV => exact fixed_start rfl (u:=7) (v:=11) rfl (by simp) h (source_UV hn I)
  case RR => exact fixed_start rfl (u:=7) (v:=12) rfl (by simp) h (source_RR hn I)
  case Z => exact pulse_start rfl rfl (by simp) h (spark_Z hn g)
  case U k => exact pulse_start rfl rfl (by simp) h (spark_U hn g hz)
  case T k => exact pulse_start rfl rfl (by simp) h (spark_T hn g hz)
  case K k l => exact pulse_start rfl rfl (by simp) h (spark_K hn g hz)
  case B k l => exact pulse_start rfl rfl (by simp) h (spark_B hn g hz)
  case S b => exact pulse_start rfl rfl (by simp) h (spark_S hn ho a b)
  case R b => exact pulse_start rfl rfl (by simp) h (spark_R hn ho a b)
  all_goals exact .inl (launch_pad hz rfl h)

theorem witnesses (hn : 15≤n) (ho : n%2=1) (a : Coherent n I)
    (hw : allow F 0 x ↔ whole n (fun k => Demand.J n k) (pad n) x)
    (hz : z.valid n) (zn : z≠.N) (zq : z≠.Q) (h : Page n z x p) : Witness n F I z x p := by
  rintro ⟨i,j,f,t⟩
  exact (starts_at hn ho a hz zn zq t).hook hn hz h f hw

end Moving.AddressBook
