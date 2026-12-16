import MovingDye
import MovingArms
import MovingRows
import MovingInert
/-! The finite candidate uses direct evaluations of the intended
logical wires, not tests of the actual SG word. Recover all six
switch ledgers and the deletion and record interfaces. -/
namespace Moving.Bands
open StopOctal Moving.Early Moving.Switch Moving.Terminal
variable {ι : Type} {V : ι → Sig} {N : Program ι} {p : Places ι}
variable {f g : Nat → Nat} {R : Rules} {Z r s β a w c h n M : Nat}
variable {i j d₀ : ι} {P : Prop} {u : Bool} {l : Layout} {sel : Bool → ι}

def Ink (v c h : Nat) (P : Prop) := (P → v=h) ∧ (¬P → v=c)

structure Face (V : ι → Sig) (p : Places ι) (s Z : Nat) (d₀ : ι) (f : Nat → Nat) : Prop where
  y : ∀ u i t, 5*s≤t → Ink (f (p.atRow (p.Y u i) t)) 11 8 (V i (t+22*s))
  u : ∀ u i t, 5*s≤t → Ink (f (p.atRow (p.U u i) (t+4*s))) 1 8 (V i (t+22*s))
  x : ∀ u i t, 5*s≤t → Ink (f (p.atRow (p.X u i) (t+4*s))) 8 11 (V i (t+22*s))
  t : ∀ u i t, 13*s≤t →
    Ink (f (p.atRow (p.T u i) t)) 2 (if u then 11 else 8) (V i (t+14*s))
  k : ∀ i j t, Ink (f (p.atRow (p.K i j) t)) 3 4 (both (V i) (V j) (t+27*s))
  b : ∀ i j t, Ink (f (p.atRow (p.B i j) (t+13*s))) 2 8 (both (V i) (V j) (t+27*s))
  z : ∀ t, 5*s≤t → Ink (f (p.atRow Z (t+3*s))) 0 4 (V d₀ (t+22*s))

theorem Ink.lift (e : Shade f g) (hc : c<16) (hh : h<16) (a : Ink (f n) c h P) :
    Ink (g n) c h P := by
  exact ⟨fun t => (e.fixed (by rw [a.1 t];exact hh)).trans (a.1 t),
    fun t => (e.fixed (by rw [a.2 t];exact hc)).trans (a.2 t)⟩

theorem Ink.event {x : Nat} (a : Ink x c h P) (hc : c≠h) : x=h ↔ P :=
  ⟨fun he => Classical.byContradiction (fun hp => hc ((a.2 hp).symm.trans he)),a.1⟩

theorem Ink.port {D : Prop} (a : Ink (game R n) c h D) (hc : c<h) (he : P ↔ D) :
    Port R n c h P := by
  have m := game_spec R n
  have ht : c≤game R n := by
    by_cases hp : D
    · rw [a.1 hp];omega
    · rw [a.2 hp];omega
  refine ⟨hc,fun z hz => m.2 z (by omega),?_,?_,?_⟩
  · constructor
    · intro hz
      apply he.mpr
      exact Classical.byContradiction fun hp => m.1 (by rw [a.2 hp];exact hz)
    · intro hp;exact m.2 c (by rw [a.1 (he.mp hp)];exact hc)
  · intro hp z _ hz;exact m.2 z (by rw [a.1 (he.mp hp)];exact hz)
  · intro hp;rw [←a.1 (he.mp hp)];exact m.1

theorem Ink.inv {x : Nat} (a : Ink x c h P) : Ink x h c (¬P) :=
  ⟨a.2,fun hp => a.1 (Classical.not_not.mp hp)⟩

theorem Face.lift (h : Face V p s Z d₀ f) (e : Shade f g) : Face V p s Z d₀ g where
  y := fun b i t ht => (h.y b i t ht).lift e (by decide) (by decide)
  u := fun b i t ht => (h.u b i t ht).lift e (by decide) (by decide)
  x := fun b i t ht => (h.x b i t ht).lift e (by decide) (by decide)
  t := fun b i t ht => (h.t b i t ht).lift e (by decide) (by cases b <;> decide)
  k := fun i j t => (h.k i j t).lift e (by decide) (by decide)
  b := fun i j t => (h.b i j t).lift e (by decide) (by decide)
  z := fun t ht => (h.z t ht).lift e (by decide) (by decide)

theorem Ink.test {x : Nat} (a : Ink x c h P) (ρ : Nat → Prop)
    (hc : ¬ρ c) (hh : ρ h) : ρ x ↔ P := by
  by_cases hx : P
  · rw [a.1 hx,iff_of_true hh hx]
  · rw [a.2 hx,iff_of_false hc hx]

namespace Face
variable (H : Face V p s Z d₀ (game R)) (S : Solves (27*s) (8*(s+β)) N V)
include H

theorem symbol (x : Source ι) (ht : 13*s≤a) :
    game R (p.atRow (p.source x) a)=8 ↔ read V x (a+14*s) := by
  cases x with
  | one i => exact (H.t false i a ht).event (by decide)
  | sum i j =>
    have h := H.b i j (a-13*s)
    rw [Nat.sub_add_cancel ht,show a-13*s+27*s=a+14*s by omega] at h
    exact h.event (by decide)

theorem inputs (hx : 13*s≤a) {b : Nat} (hy : 13*s≤b) :
    (game R (p.atRow (p.T false i) a) ^^^ game R (p.atRow (p.T true j) b))=3 ↔
      V i (a+14*s) ∧ V j (b+14*s) := by
  have x := H.t false i a hx
  have y := H.t true j b hy
  by_cases h1 : V i (a+14*s)
  · rw [x.1 h1,and_iff_right h1]
    exact y.test (fun z => (8 ^^^ z)=3) (by decide) (by decide)
  · rw [x.2 h1]
    by_cases h2 : V j (b+14*s)
    · rw [y.1 h2];exact iff_of_false (by decide) fun h => h1 h.1
    · rw [y.2 h2];exact iff_of_false (by decide) fun h => h1 h.1

include S

theorem together (i j : ι) (a : Nat) :
    p.meet R s i j a ↔ both (V i) (V j) (a+27*s) := by
  constructor
  · rintro ⟨x,y,hx,hy,he,hv⟩
    obtain ⟨h0,h1⟩ := (H.inputs hx hy).mp hv
    exact ⟨_,_,h0,h1,by omega⟩
  · rintro ⟨x,y,hx,hy,he⟩
    have h0 := ((S _ _).mp hx).1
    have h1 := ((S _ _).mp hy).1
    refine ⟨x-14*s,y-14*s,by omega,by omega,by omega,?_⟩
    rw [H.inputs (by omega) (by omega),Nat.sub_add_cancel (by omega),Nat.sub_add_cancel (by omega)]
    exact ⟨hx,hy⟩

omit H in
theorem lower (x : Source ι) (h : read V x w) : 27*s≤w := by
  cases x with
  | one i => exact ((S _ _).mp h).1
  | sum i j =>
    obtain ⟨u,v,hu,hv,he⟩ := h
    have := ((S _ _).mp hu).1
    omega

theorem negative (i : ι) (ha : 5*s≤a) :
    p.direct R s β N i a ↔ ¬V i (a+22*s) := by
  rw [S i _,and_iff_right (show 27*s≤a+22*s by omega),Classical.not_not]
  constructor
  · rintro ⟨x,d,hx,t,ht,ht',hv⟩
    exact ⟨x,d,hx,t+14*s,(H.symbol x ht).mp hv,by omega⟩
  · rintro ⟨x,d,hx,w,hw,he⟩
    have hr := lower S x hw
    refine ⟨x,d,hx,w-14*s,by omega,by omega,?_⟩
    rw [H.symbol _ (by omega),Nat.sub_add_cancel (by omega)]
    exact hw

theorem ledger : Switch.Ledger p R s β N where
  y := fun u i a ha => (H.y u i a ha).inv.port (by decide) (H.negative S i ha)
  u := fun u i a ha => (H.u u i a ha).port (by decide)
    ((H.y u i a ha).test (fun x => (x ^^^ 9)=1) (by decide) (by decide))
  x := fun u i a ha => (H.x u i a ha).port (by decide) ((H.u u i a ha).event (by decide))
  t := by
    intro u i a ha
    have h := H.t u i (a+8*s) (by omega)
    rw [show a+8*s+14*s=a+22*s by omega] at h
    exact h.port (by cases u <;> decide)
      ((H.x u i a ha).test (fun x => (x ^^^ 9)=2) (by decide) (by decide))
  k := fun i j a => (H.k i j a).port (by decide) (H.together S _ _ _)
  b := fun i j a => (H.b i j a).port (by decide)
    ((H.k i j a).test (fun x => (x ^^^ 6)=2) (by decide) (by decide))

omit S in
theorem eraser : Eraser p R s Z d₀ :=
  fun a ha => (H.z a ha).port (by decide)
    ((H.y false d₀ a ha).test (fun x => (x ^^^ 8)=0) (by decide) (by decide))

theorem armed (h : N (sel false)=N (sel true)) (a u : Bool) (w : Nat) :
    arm p R s sel a u w ↔ V (sel false) w := by
  rw [synchrony (H.ledger S) h,Places.primary]
  by_cases hx : 27*s≤w
  · rw [and_iff_right hx]
    have he := (H.t false (sel false) (w-14*s) (by omega)).event (by decide)
    rw [Nat.sub_add_cancel (by omega)] at he
    exact he
  · exact iff_of_false (fun h => hx h.1) (fun h => hx ((S _ _).mp h).1)

end Face

namespace Rails
variable (rail : Rails l s (V (sel false)) f R) (b : Paint R f r M (l.d+s*l.C))
    (H : Face V p s Z d₀ f) (S : Solves (27*s) (8*(s+β)) N V)
    (copies : N (sel false)=N (sel true))
include rail b H S copies

theorem slots : Slots p l R s sel := by
  have A := (H.lift (rail.shadow b)).armed S copies
  constructor
  · intro n hn
    have := rail.shadow b n
    obtain ⟨t,ht,a,u,he⟩ := rail.outside n (by omega)
    exact ⟨t,a,u,(A _ _ _).mpr ht,he⟩
  · intro w a u he z
    simp only [A]
    exact rail.options (rail.shadow b) b ((A _ _ _).mp he) a u z

theorem off (F : Fixed p Z s l (V (sel false)) f) : Off p Z s l R sel := by
  have A := (H.lift (rail.shadow b)).armed S copies
  unfold Off
  simp only [A]
  intro j hj
  rcases F j hj with ⟨t,d,hd⟩|hm
  · refine .inl ⟨t,d,?_⟩
    intro n hn he
    have hi : f (j+n*p.C)<16 := by
      apply Nat.lt_of_not_ge
      intro hx
      obtain ⟨w,hw,a,u,copies'⟩ := rail.outside _ (by omega : 14<f (j+n*p.C))
      exact he ⟨w,a,u,hw,copies'⟩
    exact ((rail.shadow b).fixed hi).trans (hd n hn he)
  · exact .inr hm

end Rails

theorem Shade.background {a : Parameters} {T : Sig} (e : Shade f g)
    (B : Background a s f T) : Background a s g T := by
  refine ⟨B.base,B.mark,B.zero,?_⟩
  intro n hn hm
  rw [←B.outside n hn hm]
  unfold Loss
  have := e n
  omega

def Swatches (f : Nat → Nat) := ∀ z, 4≤z → z<16 →
  ((∃ n, f n=z) ↔ z∈[4,5,6,8,9,11,12,14])

theorem Paint.rows {d : Nat} (b : Paint R f r M d) (e : Shade f (game R))
    (W : Swatches f) : Rows.low R := by
  intro z hz
  have he : Rows.occurs R z ↔ ∃ n, f n=z :=
    ⟨fun ⟨n,h0⟩ => ⟨n,by have := e n;omega⟩,fun ⟨n,h0⟩ => ⟨n,by have := e n;omega⟩⟩
  rw [he]
  rcases Nat.lt_or_ge z 4 with h0|h0
  · have h1 := b.grid.p1 0
    have h3 := b.grid.p1 1
    simp only [Nat.zero_mul,Nat.add_zero,Nat.one_mul] at h1 h3
    rcases (show z=0 ∨ z=1 ∨ z=2 ∨ z=3 by omega) with rfl|rfl|rfl|rfl
    · exact iff_of_true ⟨0,b.start.origin⟩ (by decide)
    · exact iff_of_true ⟨1,h1⟩ (by decide)
    · exact iff_of_true ⟨4,b.start.four⟩ (by decide)
    · exact iff_of_true ⟨1+r,h3⟩ (by decide)
  · rw [W z h0 hz]
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    omega

def Shade.transfer {d : Nat} (e : Shade f g) (D : Inert.Isolated f d) :
    Inert.Isolated g d where
  R := D.R
  d := D.d
  H := D.H
  odd := D.odd
  phase := D.phase
  parity := by
    intro n hu
    rw [e.small (show g n<16 by omega)] at *
    exact D.parity n hu
  marked := fun n hn => D.marked n (by have := e n;omega)
  apart := D.apart


end Moving.Bands
