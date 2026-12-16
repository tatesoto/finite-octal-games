import MovingWindow
/-! A rank-independent contact checklist for the finite painting.
No high-label check is needed for either even unary step, and the
only nontrivial exclusions use equal bands. -/
namespace Moving.Bands
open StopOctal
variable {R : Rules} {f : Nat → Nat} {r M d n a b x y z : Nat}

def Wire (R : Rules) (f : Nat → Nat) (n z : Nat) :=
  ∃ k, allow R 1 k ∧ k<n ∧ f (n-k)=z

def Feed (f : Nat → Nat) (d n z : Nat) :=
  ∃ x, 0<x ∧ 0<d ∧ x+d<n ∧ f x/4=z/4 ∧ f (n-(x+d))=(f x ^^^ z)

/-- At a nonterminal high target two high children are in
the same nonterminal group of four, or exactly one is terminal. -/
def Contact (x y : Nat) :=
  (x<16 ∧ y<16 ∧ x/4=y/4) ∨ (x<16 ∧ 16≤y) ∨ (16≤x ∧ y<16)

structure Shell (R : Rules) (f : Nat → Nat) (r M d : Nat) : Prop where
  cap : ∀n, f n≤17
  grid : Grid R f r M d
  start : Start R f r
  window : ∀ n, 2*r<n → Window R f r M d n
  supply : ∀ n z, 4≤z → z<16 → z<f n → Wire R f n z ∨ Feed f d n z
  odd : ∀ n, 4≤f n → f n<16 → ∀ k, allow R 1 k → k<n → k%2=1 →
    4≤f (n-k) → f n≠f (n-k)
  pairs : ∀ n, 4≤f n → f n<16 → ∀ x y, 0<x → 0<y → 0<d → x+y+d=n →
    4≤f x → 4≤f y → Contact (f x) (f y)
  guard : ∀ n, 4≤f n → f n<16 → ∀ x, 0<x → 0<d → x+d<n →
    f x/4=f n/4 → (f x ^^^ f n)%2=(n-(x+d))%2 →
    4≤f (n-(x+d)) ∨ f (n-(x+d))=((f x ^^^ f n) ^^^ 2)

theorem Feed.value (g : Grid R f r M d) (h : Feed f d n z) (hz : z<16) :
    Cheap R f n z := by
  obtain ⟨x,hx,hd,hn,hb,he⟩ := h
  have hl : (f x ^^^ z)<4 := (same_band 2 _ _).mpr hb
  exact .inr (.inr ⟨d,x,n-(x+d),(g.split _).mpr ⟨hd,rfl⟩,hx,by omega,by omega,
    by omega,by omega,by rw [he,←Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]⟩)

theorem Contact.safe (h : Contact x y) (ha : 4≤z) (hb : z<16) : z≠(x ^^^ y) := by
  intro h0
  have he := (same_band 4 x y).mp (h0 ▸ hb)
  change x/16=y/16 at he
  have h1 : x/4≠y/4 := fun eq => by
    have h2 : (x ^^^ y)<4 := (same_band 2 _ _).mpr eq
    omega
  unfold Contact at h
  omega

theorem no_flip (x : Nat) : x≠(x ^^^ 2) := by
  intro he
  have ht := congrArg (x ^^^ ·) he
  rw [←Nat.xor_assoc,Nat.xor_self,Nat.zero_xor] at ht
  omega

theorem Shell.paint (g : Shell R f r M d) : Paint R f r M d where
  cap := fun n => by have := g.cap n;omega
  grid := g.grid
  start := g.start
  avoid := fun n hn => ((g.window n hn).check g.grid hn).1
  furnish := fun n hn => ((g.window n hn).check g.grid hn).2
  fill := by
    intro n z h hl hz
    rcases g.supply _ _ h hl hz with ⟨k,hk,hn,he⟩|hx
    · exact .inr (.inl ⟨k,hk,hn,he.symm⟩)
    · exact hx.value g.grid hl
  direct := by
    intro n hn hu k hk ht he
    rcases (show k%2=0 ∨ k%2=1 by omega) with he'|he'
    · have hv : 2*r<n := Nat.lt_of_not_ge fun h =>
        Nat.not_lt_of_ge hn (g.start.small g.grid h)
      have hx := (g.window n hv).apart hn
      rcases g.grid.leaps k hk he' with rfl|rfl <;> omega
    · exact g.odd n hn hu k hk ht he' (by omega) he
  disjoint := by
    intro n hn hu x y hx hy hd hr hl
    apply Nat.lt_of_not_ge
    intro hh
    have := g.pairs n hn hu x y hx hy hd hr (by omega) (by omega)
    unfold Contact at this
    omega
  high := fun n hn hu x y hx hy hd hr hl ht =>
    (g.pairs n hn hu x y hx hy hd hr hl ht).safe hn hu
  mixed := by
    intro n hn hu x y hx hy hd hr hb hl he
    have hp := g.grid.parity y hl
    have h := g.guard n hn hu x hx hd (by omega) hb (by omega)
    rw [show n-(x+d)=y by omega,←he] at h
    exact no_flip _ (h.resolve_left (by omega))


/-- On mark columns there is never a split with two terminal
children. Thus even the lower witnesses may be tested using the
capped labels, without testing membership in rank levels. -/
def Clear (f : Nat → Nat) (d n : Nat) :=
  ∀ x y, 0<x → 0<y → 0<d → x+y+d=n → 16≤f x → f y<16

theorem Hook.real (g : Grid R f r M d) (clr : Clear f d n) (h : Hook R f d n z) :
    Cheap R f n z := by
  rcases h with h|⟨x,y,hx,hy,hd,he,_,_,hb,hz⟩
  · exact .inl h
  · have hl := clr _ _ hx hy hd he
    exact .inr (.inr ⟨d,x,y,(g.split d).mpr ⟨hd,rfl⟩,hx,hy,he,by omega,by omega,hz⟩)

theorem marked {P : Prop} (g : Grid R f r M d) (clr : Clear f d n)
    (ha : Hook R f d n a ↔ P) (hb : ¬Hook R f d n b) :
    Trigger R f d n a b P := ⟨ha.mp,hb,fun h => (ha.mpr h).real g clr⟩

theorem plain_no_split (R : Rules) (f : Nat → Nat) (n z : Nat) :
    Hook R f 0 n z ↔ allow R 0 n ∧ z=0 := by
  constructor
  · rintro (h|⟨_,_,_,_,h,_⟩)
    · exact h
    · omega
  · exact Or.inl


end Moving.Bands
