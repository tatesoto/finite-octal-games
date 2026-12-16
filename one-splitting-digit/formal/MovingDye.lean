import MovingPaint
import MovingTerminal
/-! Decoupling terminal ranks from the finite board. A candidate painting f
uses only 16 and 17 in terminal positions. Layout supplies the legality
cutoff y+s<t. Even unbounded actual labels require no additional
avoidance tests. -/
namespace Moving.Bands
open StopOctal Moving.Terminal
variable {R : Rules} {f g : Nat → Nat} {r M d n z x y t s : Nat} {l : Layout} {E : Nat → Prop}

def Tagged (l : Layout) (s : Nat) (E : Nat → Prop) (n t : Nat) :=
  E t ∧ ∃ a b, n=l.site s t a b

structure Dye (l : Layout) (s : Nat) (E : Nat → Prop) (f : Nat → Nat) : Prop where
  positive : 0<s
  start : ∀ t,E t → 27*s≤t
  color : ∀ t,E t → ∀ a b, f (l.site s t a b)=16+offset b
  outside : ∀ n, 14<f n → ∃ t,Tagged l s E n t

theorem later (h : 27*s≤t) (h' : 27*s≤y) (q : y<t) (a b c u : Bool) :
    l.site s y c u<l.site s t a b := by
  have hc := l.room
  have h1 := l.bounds a b
  have h2 := l.bounds c u
  have hx := Nat.mul_le_mul_right l.C (show y-10*s+1≤t-10*s by omega)
  rw [Nat.add_mul,Nat.one_mul] at hx
  unfold Layout.site
  omega

namespace Dye

noncomputable def expand (l : Layout) (s : Nat) (E : Nat → Prop) (f : Nat → Nat)
    (n : Nat) := by
  classical
  exact if h : ∃ t,Tagged l s E n t then f n+4*capacity s E (Classical.choose h) else f n

theorem unique (P : Dye l s E f) (ht : Tagged l s E n t) (hy : Tagged l s E n y) :
    y=t := by
  obtain ⟨he,a,b,hn⟩ := ht
  obtain ⟨he',c,u,hn'⟩ := hy
  rcases Nat.lt_trichotomy y t with h|h|h
  · have := later (l:=l) (P.start _ he) (P.start _ he') h a b c u
    omega
  · exact h
  · have := later (l:=l) (P.start _ he') (P.start _ he) h c u a b
    omega

theorem shade (P : Dye l s E f) : Shade f (expand l s E f) := by
  intro n
  unfold expand
  split
  · rename_i h
    obtain ⟨he,a,b,hn⟩ := Classical.choose_spec h
    have hu : f n=16+offset b := hn.symm ▸ P.color _ he a b
    right;omega
  · rename_i h
    left
    exact ⟨Nat.lt_of_not_ge (fun hh => h (P.outside n (by omega))),rfl⟩

theorem exact (P : Dye l s E f) (he : E t) (a b : Bool) :
    expand l s E f (l.site s t a b)=word (rank s E t) b := by
  have ht : Tagged l s E (l.site s t a b) t := ⟨he,a,b,rfl⟩
  unfold expand
  split
  · rename_i h
    rw [P.unique ht (Classical.choose_spec h),P.color t he a b]
    unfold word rank
    omega
  · rename_i h;exact (h ⟨t,ht⟩).elim
end Dye

/-- Direct links into the upper two positions. Split checks require
only the two possible colors of the remaining child, not any ranks. -/
structure Rails (l : Layout) (s : Nat) (E : Nat → Prop) (f : Nat → Nat) (R : Rules) : Prop
    extends Dye l s E f where
  cross : ∀ t, E t → ∀ a, ∃ k, allow R 1 k ∧ k<l.site s t a true ∧
    l.site s t a true-k=l.site s t (!a) false
  only : ∀ t, E t → ∀ a b k, allow R 1 k → k<l.site s t a b →
    16≤f (l.site s t a b-k) → b=true ∧ l.site s t a b-k=l.site s t (!a) false
  partner : ∀ t, E t → ∀ a b y, E y → ∀ q v,
    l.site s y q v+l.d+s*l.C<l.site s t a b →
    f (l.site s t a b-(l.site s y q v+l.d+s*l.C))=(if q=a then 1 else 2)

def Expansion (l : Layout) (s : Nat) (E : Nat → Prop) (g : Nat → Nat)
    (t : Nat) (a b : Bool) (z : Nat) :=
   z<16 ∨ (b=true ∧ z=g (l.site s t (!a) false)) ∨
    ∃ y q v, E y ∧ l.site s y q v+l.d+s*l.C < l.site s t a b ∧
      z=(g (l.site s y q v) ^^^ if q=a then 1 else 2)

namespace Rails
variable (P : Rails l s E f R) (e : Shade f g)
include P e

theorem contact {a b : Bool} (ht : E t)
    (hp : 0<y) (hd : x+y+(l.d+s*l.C)=l.site s t a b) (hx : 16≤g x) :
    Expansion l s E g t a b (g x ^^^ g y) := by
  have ha := e x
  obtain ⟨u,hu,q,v,hx'⟩ := P.outside x (by omega)
  have he : l.site s u q v+l.d+s*l.C<l.site s t a b := by omega
  have hh := P.partner t ht a b u hu q v he
  rw [show l.site s t a b-(l.site s u q v+l.d+s*l.C)=y by omega] at hh
  have hm : f y<16 := by rw [hh];split <;> decide
  exact .inr (.inr ⟨u,q,v,hu,he,by rw [e.fixed hm,hh,hx']⟩)

theorem sound (b : Paint R f r M (l.d+s*l.C)) (ht : E t) (a u : Bool) :
    MoveValue R g (l.site s t a u) z → Expansion l s E g t a u z := by
  by_cases hz : z<16
  · exact fun _ => .inl hz
  rintro (⟨_,rfl⟩|⟨k,hk,hn,rfl⟩|⟨k,x,y,hk,hx,hy,hd,rfl⟩)
  · omega
  · have he := e (l.site s t a u-k)
    obtain ⟨h1,h2⟩ := P.only t ht a u k hk hn (by omega)
    exact .inr (.inl ⟨h1,congrArg g h2⟩)
  · obtain ⟨_,rfl⟩ := (b.grid.split k).mp hk
    have hh : g x/16≠g y/16 := fun h => hz ((same_band 4 _ _).mpr h)
    rcases Nat.lt_or_ge (g x) 16 with h|h
    · rw [Nat.xor_comm]
      exact P.contact e ht hx (by omega) (by omega)
    · exact P.contact e ht hy hd h

theorem complete (b : Paint R f r M (l.d+s*l.C)) (ht : E t) (a u : Bool) :
    Expansion l s E g t a u z → MoveValue R g (l.site s t a u) z := by
  rintro (hz|⟨rfl,rfl⟩|⟨y,q,v,hy,he,rfl⟩)
  · have hh := e (l.site s t a u)
    have h1 := P.color t ht a u
    exact b.under e hz (by omega)
  · obtain ⟨k,hk,hn,he⟩ := P.cross _ ht a
    exact .inr (.inl ⟨k,hk,hn,congrArg g he.symm⟩)
  · have hv := l.past (P.start y hy) q v
    have hw := P.start y hy
    have hs := P.positive
    have hh := P.partner t ht a u y hy q v he
    have hc : 0<l.d+s*l.C := by have := l.span;have := l.order;omega
    have hl : f (l.site s t a u-(l.site s y q v+l.d+s*l.C))<16 := by
      rw [hh];split <;> decide
    exact .inr (.inr ⟨l.d+s*l.C,l.site s y q v,l.site s t a u-(l.site s y q v+l.d+s*l.C),
      (b.grid.split _).mpr ⟨hc,rfl⟩,by omega,by omega,by omega,
      by rw [e.fixed hl,hh]⟩)

theorem options (b : Paint R f r M (l.d+s*l.C)) (ht : E t) (a u : Bool) (z : Nat) :
    MoveValue R g (l.site s t a u) z ↔ Expansion l s E g t a u z :=
  ⟨P.sound e b ht a u,P.complete e b ht a u⟩
end Rails

namespace Dye
theorem packet (P : Dye l s E f) (ht : E t) (a b : Bool) :
    (∃ y q v, E y ∧ l.site s y q v+l.d+s*l.C < l.site s t a b ∧
          z=(expand l s E f (l.site s y q v) ^^^ if q=a then 1 else 2)) ↔
      16≤z ∧ z<4*rank s E t := by
  constructor
  · rintro ⟨y,q,v,hy,hd,hz⟩
    have he : eligible s E t y :=
      ⟨hy,(l.present (P.start y hy) (P.start t ht) _ _ _ _).mp hd⟩
    rw [P.exact hy q v] at hz
    have hb := (block (rank s E y) a z).mp ⟨q,v,hz⟩
    have hu := grows he
    unfold rank at *
    omega
  · intro hz
    unfold rank at hz
    have he : z/4-4<capacity s E t := by omega
    obtain ⟨y,hy,hc⟩ := below.mp he
    obtain ⟨q,v,hv⟩ := (block (rank s E y) a z).mpr (by unfold rank;omega)
    refine ⟨y,q,v,hy.1,(l.present (P.start y hy.1) (P.start t ht) _ _ _ _).mpr hy.2,?_⟩
    rw [P.exact hy.1 q v];exact hv

theorem initial_segment (P : Dye l s E f) (ht : E t) (a b : Bool) :
    Expansion l s E (expand l s E f) t a b z ↔
      z < expand l s E f (l.site s t a b) := by
  unfold Expansion
  rw [P.packet ht a b,P.exact ht,P.exact ht]
  cases b <;> simp [word,offset,rank] <;> omega
end Dye

namespace Rails
variable (P : Rails l s E f R) (b : Paint R f r M (l.d+s*l.C))
include P b

theorem resolve : Dye.expand l s E f=game R := by
  apply funext
  apply game_unique
  intro n
  rcases Nat.lt_or_ge (f n) 16 with h|h
  · exact b.nonterminal P.shade h
  · obtain ⟨t,ht,a,u,rfl⟩ := P.outside n (by omega)
    have h1 (z) := (P.options P.shade b ht a u z).trans (P.initial_segment ht a u)
    exact ⟨fun hz => Nat.lt_irrefl _ ((h1 _).mp hz),fun _ hz => (h1 _).mpr hz⟩

theorem shadow : Shade f (game R) := by rw [←P.resolve b];exact P.shade

theorem value (ht : E t) (a u : Bool) :
    game R (l.site s t a u)=word (rank s E t) u := by
  rw [←P.resolve b];exact P.exact ht a u

theorem realize (hE : E (27*s)) : Ledger l s E R where
  start := P.start
  first := hE
  outside := by
    intro n hn
    have := P.shadow b n
    obtain ⟨t,ht,a,u,he⟩ := P.outside n (by omega)
    exact ⟨t,a,u,ht,he⟩
  contacts := fun _ ht a u z => P.options (P.shadow b) b ht a u z

end Rails

end Moving.Bands
