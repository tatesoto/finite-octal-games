import MovingTide

/-! Slots are indexed by an absolute integer page in their column. -/
namespace Moving.AddressBook
open Moving.Addr Moving.Early
variable {n x i j k l a b : Nat} {p q : Int} {z : Mark} {I : Ink} {G : Int → Prop}

def pitch (n : Nat) : Int := depth n+1
def bar (n i j : Nat) : Int := (i:Int)*pitch n-j
def onPage (n : Nat) (p : Int) (S : Nat → Nat → Prop) := ∃ i j, p=bar n i j ∧ S i j
def inset (I : Ink) (z : Mark) (i j : Nat) :=
  ∃ u v, paired z=some (u,v) ∧ u*I.s<i ∧ j=1

theorem pitch_large (n : Nat) : 6≤pitch n := by unfold pitch;have := slope n;omega
theorem pitch_even (n : Nat) : pitch n%2=0 := by unfold pitch;have := odd n;omega

theorem bar_parity (n i j : Nat) : bar n i j%2=j%2 := by
  rw [bar,Int.sub_emod,Int.mul_emod,pitch_even,Int.mul_zero]
  omega

theorem bar_unique (ej : j≤2) (el : l≤2) (he : bar n i j=bar n k l) :
    i=k ∧ j=l := by
  have ht (i k : Nat) (h : i<k) : (i:Int)*pitch n+6≤(k:Int)*pitch n := by
    have hb := pitch_large n
    have := Int.mul_le_mul_of_nonneg_right (show (i:Int)+1≤k by omega) (show 0≤pitch n by omega)
    rw [Int.add_mul,Int.one_mul] at this
    omega
  unfold bar at he
  rcases Nat.lt_trichotomy i k with w|w|w
  · have := ht _ _ w;omega
  · subst k;omega
  · have := ht _ _ w;omega

theorem Page.coords (hn : 15≤n) (hz : z.valid n) (e : Page n z x p) :
    x+j*radix n=loc n z+i*span n ↔ p=bar n i j :=
  Page.at_coords hn hz e

theorem Page.concrete (hn : 15≤n) (hz : z.valid n) (zn : z≠.N) (zq : z≠.Q)
    (e : Page n z x p) (hj : j≤2) (h : p=bar n i j) (G : Int → Prop) (I : Ink) :
    render n G I x=I.stripe z i j (underlay n G x) := by
  have f : (⟨z,i,j⟩ : Stone).At n x := ⟨⟨hz,zn,zq,hj⟩,(e.coords hn hz).mpr h⟩
  exact stroke hn f

theorem Page.lookup (hn : 15≤n) (hz : z.valid n) (zn : z≠.N)
    (e : Page n z x p) {c : Stone} (f : c.At n x) :
    z=c.root ∧ p=bar n c.row c.shift := by
  have hr := (same_column hn hz f.1.1 zn f.1.2.1).mp
    ((e.natural hn hz).symm.trans f.mod_radix)
  subst z
  exact ⟨rfl,(e.coords hn hz).mp f.2⟩

theorem Page.raised (hn : 15≤n) (hz : z.valid n) (zn : z≠.N) (zq : z≠.Q)
    (e : Page n z x p) (hx : 0<x) :
    4≤render n G I x ↔ onPage n p (active I z) := by
  constructor
  · intro h
    by_cases hs : ∃ c : Stone, c.At n x
    · obtain ⟨c,f⟩ := hs
      obtain ⟨rfl,u⟩ := e.lookup hn hz zn f
      rw [stroke hn f] at h
      exact ⟨c.row,c.shift,u,(stripe_fires _ _ _ _ f.1.2.2.2 (brightness n G x).1).mp h⟩
    · rw [render_misc hx (e.not_tower hn hz zq zn) hs] at h
      have := (brightness n G x).1
      omega
  · rintro ⟨i,j,h,a⟩
    have hj : j≤2 := by have := a.index;omega
    rw [e.concrete hn hz zn zq hj h]
    exact (stripe_fires _ _ _ _ hj (brightness n G x).1).mpr a

theorem Page.center (hn : 15≤n) (hz : z.valid n) (zn : z≠.N) (zq : z≠.Q)
    (e : Page n z x p) (h : onPage n p (inset I z)) :
    render n G I x=z.ground.toNat := by
  obtain ⟨i,j,r,u,v,q,t,rfl⟩ := h
  rw [e.concrete hn hz zn zq (by decide : 1≤2) r]
  simp only [Ink.stripe,q]
  unfold Ink.pairInk
  rw [ite_eq_right (by decide),ite_eq_left t,ite_eq_left rfl]

theorem Page.background (hn : 15≤n) (hz : z.valid n) (zn : z≠.N) (zq : z≠.Q)
    (e : Page n z x p) (hx : 0<x) (a : ¬onPage n p (active I z)) (d : ¬onPage n p (inset I z)) :
    render n G I x=underlay n G x := by
  by_cases hs : ∃ c : Stone, c.At n x
  · obtain ⟨c,f⟩ := hs
    obtain ⟨rfl,u⟩ := e.lookup hn hz zn f
    have h : render n G I x<4 := Nat.lt_of_not_ge (fun b => a ((e.raised hn hz zn zq hx).mp b))
    rw [stroke hn f] at h ⊢
    rcases stripe_low _ _ _ _ _ h with r|⟨r,_⟩
    · exact r
    rw [r]
    rw [r] at u
    unfold Ink.stripe
    split
    · rename_i v w q
      have ht : ¬v*I.s<c.row := fun ht => d ⟨c.row,1,u,v,w,q,ht,rfl⟩
      unfold Ink.pairInk
      rw [ite_eq_right (by decide),ite_eq_right ht]
    · split <;> simp
  exact render_misc hx (e.not_tower hn hz zq zn) hs

end Moving.AddressBook
