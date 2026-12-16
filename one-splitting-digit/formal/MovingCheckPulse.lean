import MovingCheckSource
import MovingSparkPulse

/-! Inspect variable columns. On the donor X/Y rows the opposite
label has the wrong parity, and so does not assert a false pulse. -/
namespace Moving.AddressBook
open StopOctal Moving.Addr Moving.Early Moving.Catalogue
variable {n x y w i j k l a b u v r t : Nat} {p : Int} {X Y z : Mark} {I : Ink} {F : Rules}

theorem verify_Z (f : HighSpot n I x u .J i j)
    (g : HighSpot n I y v (.Y 0) a b) (par : (u ^^^ v)%2=0) :
    Checked I .Z i j a b u v := by
  obtain ⟨rfl,rfl,rfl⟩ := f.one (u:=2) (v:=8) rfl (by simp)
  rcases g.y_view with rfl|⟨rfl,rfl,h⟩
  · contradiction
  refine Checked.dynamic rfl rfl rfl rfl ?_
  change I.bit 0 _
  rw [show 2*I.s+a+I.s+19*I.s=a+22*I.s by omega]
  exact h

theorem verify_U (f : HighSpot n I x u (.E0 .D) i j)
    (g : HighSpot n I y v (.Y k) a b) (par : (u ^^^ v)%2=1) :
    Checked I (.U k) i j a b u v := by
  obtain ⟨rfl,rfl,rfl⟩ := f.one (u:=3) (v:=9) rfl (by simp)
  rcases g.y_view with rfl|⟨rfl,rfl,h⟩
  · contradiction
  refine Checked.dynamic rfl rfl rfl rfl ?_
  change I.bit k _
  rw [show 3*I.s+a+I.s+18*I.s=a+22*I.s by omega]
  exact h

theorem verify_T (f : HighSpot n I x u (.E0 .D) i j)
    (g : HighSpot n I y v (.X k) a b) (par : (u ^^^ v)%2=0) :
    Checked I (.T k) i j a b u v := by
  obtain ⟨rfl,rfl,rfl⟩ := f.one (u:=3) (v:=9) rfl (by simp)
  rcases g.x_view with rfl|⟨rfl,rfl,h⟩
  · contradiction
  refine Checked.dynamic rfl rfl rfl rfl ?_
  change I.bit k _
  rw [show 3*I.s+a+I.s+14*I.s=a+18*I.s by omega]
  exact h

theorem verify_K (hk : Primary n k ∧ Auxiliary n l)
    (f : HighSpot n I x u (.T k) i j)
    (g : HighSpot n I y v (.T l) a b) :
    Checked I (.K k l) i j a b u v := by
  obtain ⟨rfl,e,h⟩ := f.t_wire
  obtain ⟨rfl,e',h'⟩ := g.t_wire
  rw [e,e',primary_t hk.1,secondary_t hk.2]
  refine Checked.dynamic rfl rfl rfl rfl ?_
  exact ⟨_,_,h,h',by omega⟩

theorem verify_B (f : HighSpot n I x u (.K k l) i j)
    (g : HighSpot n I y v .P a b) :
    Checked I (.B k l) i j a b u v := by
  obtain ⟨rfl,rfl,h⟩ := f.k_view
  obtain ⟨rfl,rfl,rfl⟩ := g.one (u:=12) (v:=6) rfl (by simp)
  refine Checked.dynamic rfl rfl rfl rfl ?_
  change both (I.bit k) (I.bit l) _
  rw [show i+12*I.s+I.s+14*I.s=i+27*I.s by omega]
  exact h

theorem verify_S (hn : 15≤n) (ho : n%2=1) (c : Coherent n I) {d : Bool}
    (f : HighSpot n I x u (.E0 .D) i j)
    (g : HighSpot n I y v (.T (chosen n d)) a b) :
    Checked I (.S d) i j a b u v := by
  obtain ⟨rfl,rfl,rfl⟩ := f.one (u:=3) (v:=9) rfl (by simp)
  obtain ⟨rfl,e,h⟩ := g.t_wire
  rw [e,secondary_t (choose_aux hn ho d)]
  rw [c.copy] at h
  refine Checked.dynamic rfl rfl rfl rfl ?_
  change I.record _
  rw [show 3*I.s+a+I.s+10*I.s=a+14*I.s by omega]
  exact h

theorem verify_R (c : Coherent n I) {d : Bool}
    (f : HighSpot n I x u .UV i j)
    (g : HighSpot n I y v (.U (chosen n d)) a b) :
    Checked I (.R d) i j a b u v := by
  obtain ⟨rfl,rfl,rfl⟩ := f.one (u:=7) (v:=11) rfl (by simp)
  obtain ⟨rfl,rfl,h⟩ := g.u_wire
  rw [c.copy] at h
  refine Checked.dynamic rfl rfl rfl rfl ?_
  change I.record _
  rw [show 7*I.s+a+I.s+10*I.s=a+18*I.s by omega]
  exact h

theorem check_route (hn : 15≤n) (ho : n%2=1) (c : Coherent n I)
    (hz : z.valid n) (f : HighSpot n I x u X i j) (g : HighSpot n I y v Y a b)
    (route : Route n X Y z) (par : (u ^^^ v)%2=z.ground.toNat%2) (band_eq : u/4=v/4) :
    Checked I z i j a b u v := by
  cases z <;> simp only [Route] at route <;> try contradiction
  case M => obtain ⟨h,rfl⟩ := route;exact verify_M f g h par
  case L e => obtain ⟨h,rfl⟩ := route;exact verify_L f g h par
  case O => obtain ⟨h,rfl⟩ := route;exact verify_O f g h par
  case Y k => obtain ⟨h,rfl⟩ := route;exact verify_Y f g h par
  case E0 e =>
    rcases route with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact verify_E0 f g
    · exact (verify_E0 g f).exchange
  case K k l =>
    rcases route with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨d,rfl,rfl,_⟩
    · exact verify_K hz f g
    · exact (verify_K hz g f).exchange
    · rw [f.band_eq,g.band_eq] at band_eq;simp [band] at band_eq
  all_goals obtain ⟨rfl,rfl⟩ := route
  case phase2 c => cases c;exact verify_phase2 f g;exact verify_FF f g
  case phase c => cases c;exact verify_phase f g;exact verify_F f g
  case X => exact verify_X f g
  case J => exact verify_J f g
  case I => exact verify_I f g
  case W => exact verify_W f g
  case WW => exact verify_WW f g
  case A => exact verify_A f g
  case P => exact verify_P f g
  case E => exact verify_E f g
  case UV => exact verify_UV f g
  case RR => exact verify_RR f g
  case U => exact verify_U f g par
  case T => exact verify_T f g (par.trans (by simp [Mark.ground]))
  case Z => exact verify_Z f g par
  case B => exact verify_B f g
  case S => exact verify_S hn ho c f g
  case R => exact verify_R c f g

theorem check_contact (hn : 15≤n) (ho : n%2=1) (c : Coherent n I)
    (hz : z.valid n) (f : HighSpot n I x u X i j) (g : HighSpot n I y v Y a b)
    (h : Contact n X Y z) (par : (u ^^^ v)%2=z.ground.toNat%2) (band_eq : u/4=v/4) :
    Checked I z i j a b u v := by
  rcases h with r|r
  · exact check_route hn ho c hz f g r par band_eq
  rw [Nat.xor_comm] at par
  exact (check_route hn ho c hz g f r par band_eq.symm).exchange

end Moving.AddressBook
