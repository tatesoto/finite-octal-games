import MovingRibbonPatterns

/-! The last conditions are now a signed pair of tests: every needed
ignition must have an actual witness and any other same-parity
ignition must be one of the harmless allowed ones. -/
namespace Moving.AddressBook
open StopOctal Moving.Addr Moving.Early
variable {n x i j k l a b : Nat} {p q : Int} {z : Mark} {I : Ink} {G : Int → Prop}
  {F : Rules}

def Witness (n : Nat) (F : Rules) (I : Ink) (z : Mark) (x : Nat) (p : Int) :=
  needed n I z p →
  Bands.Hook F (render n (Demand.J n) I) (move n+I.s*span n) x z.ground.toNat

def Filtered (n : Nat) (F : Rules) (I : Ink) (z : Mark) (x : Nat) (p : Int) :=
  ∀ u, u%2=x%2 → Bands.Hook F (render n (Demand.J n) I) (move n+I.s*span n) x u →
    u=z.ground.toNat ∧ validHit n I z p

theorem Page.clear (hn : 15≤n) (ho : n%2=1) (ha : Awake I) (hz : z.valid n)
    (h : Page n z x p) : Bands.Clear (render n G I) (move n+I.s*span n) x := by
  intro y w _ _ _ eq t
  by_cases v : render n G I w<16
  · exact v
  have t₀ : 4≤render n G I y := by omega
  have v₀ : 4≤render n G I w := by omega
  obtain ⟨_,_,_,u⟩ := high_spot hn ho ha t₀
  obtain ⟨_,_,_,s⟩ := high_spot hn ho ha v₀
  have c := hit_columns hn ho u.valid s.valid hz (u.column hn) (s.column hn) h.column eq
  have := u.band_eq;have := s.band_eq
  rcases c with c|c <;> have := same_group c <;> omega

theorem fired_window (hn : 15≤n) (ho : n%2=1) (ha : Awake I)
    (g : Bands.Grid F (render n (Demand.J n) I) (radix n) (depth n*radix n) (move n+I.s*span n))
    (hz : z.valid n) (zn : z≠.N) (zq : z≠.Q) (h : Page n z x p)
    (hx : depth n*radix n<x) (w : Witness n F I z x p) (f : Filtered n F I z x p) :
    Bands.Window F (render n (Demand.J n) I) (radix n) (depth n*radix n)
      (move n+I.s*span n) x := by
  have t := base_low hn hz h
  have b := Demand.book hn ho
  obtain ⟨J,e,u,l⟩ := pointwise w (fun v => (f _ t.parity v).2)
  have ht := Bands.marked g (h.clear hn ho ha hz) e.symm (b:=(2+2*(z.ground%2)-z.ground).toNat)
    (fun q => t.apart (f _ t.other q).1.symm)
  have := g.far
  exact .column (designed u l) hx t ht
    (h.cell hn b I hz zn zq (by omega))
    ((h.left (by omega)).cell hn b I hz zn zq (by omega))
    ((h.previous (Nat.le_of_lt hx)).cell hn b I hz zn zq (by omega)) (fun e => mid_small e)

end Moving.AddressBook
