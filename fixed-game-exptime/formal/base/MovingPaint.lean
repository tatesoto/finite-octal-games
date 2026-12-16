import MovingFloor
/-! Finite labels and four low residues. All board tests refer only
to the supplied capped candidate f, not the unknown nim-sequence.
Only the last part of the split ledger uses the cap. -/
namespace Moving.Bands
open StopOctal
variable {R : Rules} {f g : Nat → Nat} {r M d n z x y : Nat}

def Shade (f g : Nat → Nat) := ∀ n,
  f n<16 ∧ g n=f n ∨ 16≤f n ∧ 16≤g n ∧ f n%4=g n%4
def Cheap (R : Rules) (f : Nat → Nat) (n z : Nat) :=
  (allow R 0 n ∧ z=0) ∨
  (∃ k, allow R 1 k ∧ k<n ∧ z=f (n-k)) ∨
  (∃ k x y, allow R 2 k ∧ 0<x ∧ 0<y ∧ x+y+k=n ∧
    f x<16 ∧ f y<16 ∧ z=(f x ^^^ f y))

/-- Only whole moves, low witnesses, and split contacts in the
nonterminal bands are needed in the coverage tests. -/
structure Paint (R : Rules) (f : Nat → Nat) (r M d : Nat) : Prop where
  cap : ∀ n, f n<20
  grid : Grid R f r M d
  start : Start R f r
  avoid : ∀ n, 2*r<n → f n<4 → ¬Low R f r M d n (f n)
  furnish : ∀ n, 2*r<n → ∀ z, z<4 → z<f n → z%2=n%2 → Cheap R f n z
  fill : ∀ n z, 4≤z → z<16 → z<f n → Cheap R f n z
  direct : ∀ n, 4≤f n → f n<16 → ∀ k, allow R 1 k → k<n → f n≠f (n-k)
  disjoint : ∀ n, 4≤f n → f n<16 → ∀ x y, 0<x → 0<y → 0<d → x+y+d=n →
    16≤f x → f y<16
  high : ∀ n, 4≤f n → f n<16 → ∀ x y, 0<x → 0<y → 0<d → x+y+d=n →
    4≤f x → 4≤f y → f n≠(f x ^^^ f y)
  mixed : ∀ n, 4≤f n → f n<16 → ∀ x y, 0<x → 0<y → 0<d → x+y+d=n →
    f x/4=f n/4 → f y<4 → f y≠(f x ^^^ f n)

theorem Shade.refl (f : Nat → Nat) : Shade f f := by
  intro n
  rcases Nat.lt_or_ge (f n) 16 with h|h
  · exact .inl ⟨h,rfl⟩
  · exact .inr ⟨h,h,rfl⟩

theorem Shade.fixed (e : Shade f g) (h : f n<16) : g n=f n := by
  rcases e n with h|h <;> omega
theorem Shade.small (e : Shade f g) (h : g n<16) : g n=f n := by
  rcases e n with h|h <;> omega
theorem Shade.rem (e : Shade f g) (n : Nat) : g n%4=f n%4 := by
  rcases e n with h|h <;> omega

theorem Cheap.offer (e : Shade f g) (h : Cheap R f n z) (hz : z<16) :
    MoveValue R g n z := by
  rcases h with h|⟨k,hk,hx,rfl⟩|⟨k,x,y,hk,hx,hy,hn,ha,hb,rfl⟩
  · exact .inl h
  · exact .inr (.inl ⟨k,hk,hx,(e.fixed hz).symm⟩)
  · exact .inr (.inr ⟨k,x,y,hk,hx,hy,hn,by rw [e.fixed ha,e.fixed hb]⟩)

theorem Shade.grid (e : Shade f g) (p : Grid R f r M d) : Grid R g r M d where
  wide := p.wide
  far := p.far
  even := p.even
  far_even := p.far_even
  odd := p.odd
  split := p.split
  short := p.short
  leaps := p.leaps
  step1 := p.step1
  step2 := p.step2
  parity := by
    intro n h
    rw [e.small (by omega : g n<16)] at *
    exact p.parity n h
  p1 := by
    intro j
    have h:=p.p1 j
    rw [e.fixed (n:=1+j*r) (by omega),h]
  p2 := by
    intro j
    have h:=p.p2 j
    rw [e.fixed (n:=2+j*r) (by omega),h]

theorem Shade.start (e : Shade f g) (p : Grid R f r M d) (a : Start R f r) :
    Start R g r := by
  have same (n : Nat) (h : n≤2*r) : g n=f n := e.fixed (by have := a.small p h;omega)
  constructor
  · rw [same 0 (by omega),a.origin]
  · intro n h hn ho;rw [same n (by omega)];exact a.odd _ h hn ho
  · intro n h hn he;rw [same n (by omega)];exact a.even _ h hn he
  · rw [same 4 (by have := p.wide;omega),a.four]
  · intro n h hn;rw [same n hn,same (n-r) (by omega)];exact a.next _ h hn

theorem Shade.low (e : Shade f g) (h : Low R g r M d n z) (hz : z<4)
    (cap : ∀ n, f n<20) : Low R f r M d n z := by
  rcases h with (h|⟨x,y,hx,hy,hd,hn,ha,hb,he,hz'⟩)|⟨h,rfl⟩|⟨h,rfl⟩
  · exact .inl (.inl h)
  · have a := cap x
    have b := cap y
    have h1 := e x
    have h2 := e y
    have hb' : f x/4=f y/4 := by omega
    have hu : (f x ^^^ f y)<4 := (same_band 2 _ _).mpr hb'
    have hv : (f x ^^^ f y)%4=(g x ^^^ g y)%4 := by
      change (f x ^^^ f y)%2^2=(g x ^^^ g y)%2^2
      rw [Nat.xor_mod_two_pow,Nat.xor_mod_two_pow,show 2^2=4 by decide,e.rem,e.rem]
    exact .inl (.inr ⟨x,y,hx,hy,hd,hn,by omega,by omega,hb',by omega⟩)
  · exact .inr (.inl ⟨h,e.small (by omega)⟩)
  · exact .inr (.inr ⟨h,e.small (by omega)⟩)

theorem Paint.foundation (b : Paint R f r M d) (e : Shade f g) (n : Nat) :
    Bottom R g n := by
  refine bottom (e.start b.grid b.start) (e.grid b.grid) ?_ n
  intro t ht
  constructor
  · intro hz h
    have he := e.small (show g t<16 by omega)
    have hh := e.low h hz b.cap
    rw [he] at hh
    exact b.avoid _ ht (by omega) hh
  · intro z hz hu hv
    have hk : z<f t := by have := e t;omega
    exact (same (e.grid b.grid) hz hv).mp ((b.furnish _ ht z hz hk hv).offer e (by omega))

theorem Paint.under (b : Paint R f r M d) (e : Shade f g) (hz : z<16) (hu : z<g n) :
    MoveValue R g n z := by
  rcases Nat.lt_or_ge z 4 with h|h
  · exact (b.foundation e n).below _ h hu
  · exact (b.fill n z h hz (by have := e n;omega)).offer e hz

theorem Paint.join (b : Paint R f r M d) (h : 4≤f n) (hu : f n<16)
    (hx : 0<x) (hy : 0<y) (hd : 0<d) (he : x+y+d=n) (hh : f y<4) :
    f n≠(f x ^^^ f y) := by
  intro hz
  have hs : f y=(f x ^^^ f n) := by
    rw [hz,←Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]
  exact b.mixed _ h hu _ _ hx hy hd he ((same_band 2 _ _).mp (hs ▸ hh)) hh hs

theorem Paint.nonterminal (b : Paint R f r M d) (e : Shade f g) (hn : f n<16) :
    IsMex (MoveValue R g n) (g n) := by
  have hm := e.fixed hn
  refine ⟨?_,fun z hz => b.under e (by omega) hz⟩
  rcases Nat.lt_or_ge (f n) 4 with h|h
  · exact (b.foundation e n).missing (by omega)
  rw [hm]
  rintro (⟨_,hz⟩|⟨k,hk,ht,hz⟩|⟨k,x,y,hk,hx,hy,ht,hz⟩)
  · omega
  · exact b.direct _ h hn _ hk ht (hz.trans (e.small (by omega)))
  · obtain ⟨hd,rfl⟩ := (b.grid.split k).mp hk
    have he := (same_band 4 (g x) (g y)).mp (hz ▸ hn)
    change g x/16=g y/16 at he
    have lx := e x
    have ly := e y
    have hu : f x<16 := Nat.lt_of_not_ge fun hf => by
      have := b.disjoint _ h hn x y hx hy hd ht hf
      omega
    rw [e.fixed hu,e.fixed (n:=y) (by omega)] at hz
    rcases Nat.lt_or_ge (f y) 4 with h1|h1
    · exact b.join h hn hx hy hd ht h1 hz
    rcases Nat.lt_or_ge (f x) 4 with h2|h2
    · exact b.join h hn hy hx hd (by omega) h2 (hz.trans (Nat.xor_comm _ _))
    · exact b.high _ h hn _ _ hx hy hd ht h2 h1 hz

theorem Paint.bounded (b : Paint R f r M d) (h : ∀ n, f n<16) : f=game R :=
  funext (game_unique R f (fun n => b.nonterminal (Shade.refl _) (h n)))


end Moving.Bands
