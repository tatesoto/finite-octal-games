import MovingStrokeCut

/-! All high-high child pairs at proposed high positions.  The
exceptional X+terminal contact is allowed; its XOR is not a low band. -/
namespace Moving.AddressBook
open Moving.Addr Moving.Addr.Demand Moving.Early Moving.Catalogue
variable {n x y z i j a b l m k u v w s : Nat} {X Y dest : Mark} {I : Ink} {G : Int → Prop}

def band : Mark → Nat
  | .O | .A | .E | .RR => 3
  | .X _ | .Y _ | .T _ | .U _ | .B _ _ | .J | .I | .E0 _ | .UV => 2
  | .S _ | .R _ => 4
  | _ => 1

set_option maxHeartbeats 800000 in
theorem role_band (n : Nat) (X : Mark) : label (role n X)/4=band X := by
  cases X
  all_goals try (rename_i e; cases e <;> simp only [role,band] <;> decide)
  case phase e => cases e <;> simp only [role,catY,band] <;> repeat' first | decide | split
  case phase2 e => cases e <;> simp only [role,catY,band] <;> repeat' first | decide | split
  case pPhase2 e => cases e <;> simp only [role,catY,band] <;> repeat' first | decide | split
  all_goals simp only [role,catX,catY,band];repeat' first | decide | split

set_option maxHeartbeats 600000 in
theorem read_band (a : Role) :
    (info a).labels.all (fun k => decide (k/4=label a/4))=true := by
  cases a <;> decide

theorem HighSpot.band_eq (q : HighSpot n I x v X i j) : v/4=band X := by
  rw [← role_band n]
  exact of_decide_eq_true ((List.all_eq_true.mp (read_band _)) _ q.label.1)

theorem same_group (h : Route n X Y dest) :
    band X=band Y ∧ band X<4 ∨ band X=2 ∧ band Y=4 := by
  cases dest <;> simp only [Route] at h <;> try contradiction
  case K i j =>
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨_,rfl,rfl,_⟩ <;> simp [band]
  case E0 e =>
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [band]
  all_goals first
    | (obtain ⟨rfl,rfl⟩ := h; simp [band])
    | (rcases h with ⟨rfl|rfl,rfl⟩ <;> simp [band])

theorem hit_columns (hn : 15≤n) (ho : n%2=1) (hx : X.valid n) (hy : Y.valid n)
    (hz : dest.valid n) (mx : (x:Int)%R (ell n)=X.addr n%R (ell n))
    (my : (y:Int)%R (ell n)=Y.addr n%R (ell n))
    (mz : (z:Int)%R (ell n)=dest.addr n%R (ell n))
    (e : x+y+(move n+s*span n)=z) : Contact n X Y dest := by
  apply (contact_iff hn ho hx hy hz).mp
  have q : (z:Int)=(x:Int)+y+Addr.split n+(s:Int)*C (ell n) := by
    rw [←e,Int.natCast_add,Int.natCast_add,Int.natCast_add,Int.natCast_mul,split_eq,
      span_eq,Int.add_assoc]
    omega
  have eq : (z:Int)%R (ell n)=((x:Int)+y+Addr.split n)%R (ell n) := by
    rw [q,(formula (ell n)).2,←Int.mul_assoc,Int.add_mul_emod_self_right]
  rw [←mz,eq,Int.add_emod,Int.add_emod (X.addr n),←mx,←my,
    ←Int.add_emod (x:Int),←Int.add_emod]

theorem HighSpot.pairs (hn : 15≤n) (ho : n%2=1)
    (p : HighSpot n I x u X i j) (q : HighSpot n I y v Y a b)
    (r : HighSpot n I z w dest l m) (e : x+y+(move n+s*span n)=z) :
    Bands.Contact u v := by
  have hx := p.band_eq
  have hy := q.band_eq
  have h := hit_columns hn ho p.valid q.valid r.valid (p.column hn) (q.column hn) (r.column hn) e
  unfold Bands.Contact
  rcases h with h|h <;> have := same_group h <;> omega

theorem split_direct (hn : 15≤n) (ho : n%2=1) (ha : Awake I)
    (z : Nat) (hz : 4≤render n G I z) (_ : render n G I z<16)
    (x y : Nat) (_ : 0<x) (_ : 0<y) (_ : 0<move n+s*span n)
    (e : x+y+(move n+s*span n)=z) (hx : 4≤render n G I x) (hy : 4≤render n G I y) :
    Bands.Contact (render n G I x) (render n G I y) := by
  obtain ⟨_,_,_,p⟩ := high_spot hn ho ha hx
  obtain ⟨_,_,_,q⟩ := high_spot hn ho ha hy
  obtain ⟨_,_,_,r⟩ := high_spot hn ho ha hz
  exact p.pairs hn ho q r e

end Moving.AddressBook
