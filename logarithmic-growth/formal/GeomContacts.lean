import GeomFill

namespace StopOctal.One17.Geo.Space
open Atom Lane
variable {A B : Type} [DecidableEq A] {c : Space A B}
  {x y z u v : Lane A B} {i j k l n m t p q : Nat}

/-- A wire from y to x with a delay of l blocks and j scalar positions. -/
structure Route (c : Space A B) (y x : Lane A B) (l j : Nat) : Prop where
  endpoints : y≠x
  positive : 0<j
  address : j+c.dist x=l*c.M+c.dist y

theorem routable (hx : y≠x) (he : l=0 → c.dist x<c.dist y) :
    ∃ j, c.Route y x l j := by
  have h : c.dist x<l*c.M+c.dist y := by
    by_cases hl : l=0
    · rw [hl,Nat.zero_mul,Nat.zero_add];exact he hl
    have := Nat.mul_le_mul_right c.M (by omega : 1≤l)
    rw [Nat.one_mul] at this
    have := c.range x;omega
  exact ⟨_,hx,Nat.sub_pos_of_lt h,Nat.sub_add_cancel (Nat.le_of_lt h)⟩

theorem Route.bound (h : c.Route y x l j) (hl : l<16) : j<16*c.M := by
  have := Nat.mul_le_mul_right c.M (by omega : l≤15)
  have := c.range y;have := h.address;omega

theorem Route.mod (h : c.Route y x l j) : EqM c.M (j+c.dist x) (c.dist y) :=
  ⟨0,l,by rw [h.address,Nat.zero_mul,Nat.add_zero,Nat.add_comm]⟩

theorem Route.forward (h : c.Route y x l j) (hb : c.At y i n) :
    c.At x (i+l) (n+j) := by
  have := hb.1;have := hb.2;have := h.address
  exact ⟨by omega,by rw [Nat.add_mul];omega⟩

theorem actual (ha : c.At x i m) (hb : c.At y k n) (he : m=n+j) :
    EqM c.M (j+c.dist x) (c.dist y) := by
  exact ⟨k,i,by have := ha.2;have := hb.2;omega⟩

theorem Free.no (hf : c.Free j) (ha : c.At x i m) (hb : c.At y k n) (he : m=n+j) :
    False := hf x y (actual ha hb he)

theorem sum_label (ha : c.At x i m) (hb : c.At y k n) (hz : c.At z l (m+n)) :
    c.dist x+c.dist y=c.dist z := by
  have h : EqM c.M (c.dist x+c.dist y) (c.dist z) :=
    ⟨l,i+k,by have := ha.2;have := hb.2;have := hz.2;rw [Nat.add_mul];omega⟩
  have := c.range x;have := c.range y;have := c.range z
  exact h.small (by omega) (by omega)

theorem At.sum (ha : c.At x i m) (hb : c.At y k n)
    (hz : c.dist x+c.dist y=c.dist z) : c.At z (i+k) (m+n) := by
  have := ha.1;have := ha.2;have := hb.2
  exact ⟨by omega,by rw [Nat.add_mul];omega⟩

theorem mask_address (hx : x≠norm c.f) :
    ∃ j, c.Route (norm c.f) x 0 j ∧ 2≤j ∧ j<c.M := by
  obtain ⟨j,hj⟩ := routable (c:=c) hx.symm (l:=0) (fun _ => by have := c.first x hx;omega)
  have hu := hj.address
  rw [Nat.zero_mul,Nat.zero_add] at hu
  have := c.first x hx;have := c.range (norm c.f)
  exact ⟨j,hj,by omega,by omega⟩

variable [DecidableEq B]

theorem Route.matching (h : c.Route y x l j)
    (ha : c.At u i m) (hb : c.At v k n) (he : m=n+j) :
    u=x ∧ v=y ∧ i=k+l := by
  have hh := h.mod.cross (actual ha hb he)
  have := c.range x;have := c.range v;have := c.range u;have := c.range y
  rcases sidon (hh.small (by omega) (by omega)) with ⟨rfl,rfl⟩|⟨he',_⟩
  · exact ⟨rfl,rfl,(ha.unique (he.symm ▸ h.forward hb)).2⟩
  · exact (h.endpoints he'.symm).elim

theorem sum_iff (ha : c.At x i m) (hb : c.At y k n) (hz : c.At z l (m+n)) :
    l=i+k ∧ ∃ b, z=.twin b ∧
      ((x=jack b false ∧ y=jack b true) ∨ (x=jack b true ∧ y=jack b false)) := by
  have he := sum_label ha hb hz
  exact ⟨(hz.unique (ha.sum hb he)).2,sum_shape he⟩

/-- Simultaneous arrivals from two masks need not land on an active
lane, or even on any lane. This exclusion also covers outside residues. -/
theorem same_mask (ha : c.At x i m) (hb : c.At y k n)
    (hu : c.Route z u 0 p) (hv : c.Route z v 0 q) (he : m+p=n+q) :
    (x=y ∧ u=v) ∨ (x=v ∧ u=y) := by
  have ht := hu.address;have hs := hv.address
  simp only [Nat.zero_mul,Nat.zero_add] at ht hs
  have hh : EqM c.M (c.dist x+c.dist u) (c.dist y+c.dist v) :=
    ⟨k,i,by have := ha.2;have := hb.2;omega⟩
  have := c.range x;have := c.range y;have := c.range u;have := c.range v
  exact sidon (hh.small (by omega) (by omega))

end StopOctal.One17.Geo.Space
