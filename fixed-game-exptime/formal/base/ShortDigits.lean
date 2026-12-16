import ShortWhole
import ShortInstalled
import XStart
import MovingFloor

/-! Realization as ordinary finite octal digits. The exposed interface takes
a subset of legitimate circuits' wire lengths and a selectable terminal
clock line. The terminal and the split can be deleted independently. -/
namespace Octal.Binary.Short.Board.Literal
open Timing Timing.Numerical StopOctal FixedOctal

structure Clock (w : Nat) where
  target : Port w
  tick : Nat
  proper : target≠.key .master
  late : 32≤tick

namespace Clock
variable {w : Nat} (c : Clock w)

def delay : Nat := (c.tick-1)*(origin w).toNat
def terminal := selector w c.target c.tick

theorem delay_cast : (c.delay:Int)=((c.tick:Int)-1)*origin w := by
  have := c.late
  have q := origin_size w
  rw [delay,Int.natCast_mul,Int.ofNat_sub (by omega),Int.toNat_of_nonneg (by omega)]
  rfl

theorem distance :
    c.terminal=fireWire w (.key .master) c.target c.delay := by
  rw [delay_cast];rfl

theorem bounds : 3*(origin w*(layout w).C)<c.terminal ∧ c.terminal%2=1 :=
  selector_bounds w c.target c.tick c.proper c.late

def spare (w : Nat) : Clock w := ⟨.key .final,32,(by intro h;cases h),by decide⟩

end Clock

structure Wires (w : Nat) where
  fixed : Int → Prop
  ok : ∀ d, fixed d → Installed w d
  clock : Clock w := Clock.spare w
  enabled : Bool := false

namespace Wires
variable {w : Nat} (W : Wires w)

def active (k : Int) : Prop := W.fixed k ∨ W.enabled=true ∧ k=W.clock.terminal

def Unary (n : Nat) : Prop :=
    (0<n ∧ (n:Int)<2*(layout w).R ∧ n%2=1) ∨
    (n:Int)=(layout w).R ∨ (n:Int)=periodIndex w*(layout w).R ∨ W.fixed n

theorem bounds {d : Int} (h : W.active d) :
    removal w<d ∧ d≤W.clock.terminal ∧ d%2=1 := by
  have b := W.clock.bounds
  rcases h with h|⟨_,rfl⟩
  · obtain ⟨s,t,u⟩ := installed_bounds w d (W.ok d h)
    exact ⟨s,by omega,u⟩
  · have := split_bounds w
    have := width w
    have := origin_span w
    exact ⟨by omega,Int.le_refl _,b.2⟩

theorem unary_range {n : Nat} (h : W.Unary n) :
    0<n ∧ (n:Int)≠removal w ∧ (n:Int)<3*(origin w*(layout w).C) := by
  have := width w
  have := split_bounds w
  have := origin_span w
  rcases h with ⟨_,_,_⟩|_|_|h
  · omega
  · omega
  · omega
  · have b := installed_bounds w _ (W.ok _ h)
    unfold BoundedWire at b
    omega

noncomputable def asBit (P : Nat → Prop) (n : Nat) : Bool := by
  classical
  exact decide (P n)

theorem bit_iff (P : Nat → Prop) (n : Nat) : asBit P n=true ↔ P n := by
  classical
  simp [asBit]

private theorem limits {u : Int} (lo : 3*(origin w*(layout w).C)<u) :
    0<removal w ∧ removal w<u ∧ 0<origin w*(layout w).C := by
  have := width w
  have := split_bounds w
  have := origin_span w
  omega

/-- The largest wire can optionally be switched on as a single digit. -/
noncomputable def build (u : Int) (lo : 3*(origin w*(layout w).C)<u) : Edits where
  split := (removal w).toNat
  terminal := u.toNat
  whole := asBit (Whole w)
  unary := asBit W.Unary
  split_pos := by have := limits lo;omega
  split_lt := by have := limits lo;omega
  whole_zero := by
    apply Bool.eq_false_iff.mpr
    intro h
    rw [bit_iff] at h
    have := whole_range w h
    have := limits lo
    omega
  unary_zero := by
    apply Bool.eq_false_iff.mpr
    intro h
    rw [bit_iff] at h
    have := W.unary_range h
    have := limits lo
    omega
  whole_end := by
    apply Bool.eq_false_iff.mpr
    intro h
    rw [bit_iff] at h
    have := whole_range w h
    have := limits lo
    omega
  unary_end := by
    apply Bool.eq_false_iff.mpr
    intro h
    rw [bit_iff] at h
    have := W.unary_range h
    omega

theorem build_whole {u : Int} (lo : 3*(origin w*(layout w).C)<u) (b s : Bool) (n : Nat) :
    allow ((W.build u lo).rules b s) 0 n ↔ Whole w n := by
  rw [Edits.whole_iff]
  change 0<n ∧ n≤u.toNat ∧ asBit (Whole w) n=true ↔ Whole w n
  rw [bit_iff]
  exact ⟨fun h => h.2.2,fun h => by
    have := limits lo
    have := whole_range w h
    exact ⟨by omega,by omega,h⟩⟩

theorem build_unary {u : Int} (lo : 3*(origin w*(layout w).C)<u) (b s : Bool) (n : Nat) :
    allow ((W.build u lo).rules b s) 1 n ↔ W.Unary n ∨ (b=true ∧ (n:Int)=u) := by
  rw [Edits.unary_iff]
  change 0<n ∧ n≤u.toNat ∧ (asBit W.Unary n=true ∨ b=true ∧ n=u.toNat) ↔ _
  rw [bit_iff]
  have := limits lo
  constructor
  · rintro ⟨_,_,h|⟨hb,hn⟩⟩
    · exact Or.inl h
    · exact Or.inr ⟨hb,by omega⟩
  · rintro (h|⟨hb,hn⟩)
    · have := W.unary_range h
      exact ⟨by omega,by omega,.inl h⟩
    · exact ⟨by omega,by omega,.inr ⟨hb,by omega⟩⟩

theorem build_split {u : Int} (lo : 3*(origin w*(layout w).C)<u) (b s : Bool) (n : Nat) :
    allow ((W.build u lo).rules b s) 2 n ↔ s=true ∧ (n:Int)=removal w := by
  rw [Edits.split_iff]
  change s=true ∧ n=(removal w).toNat ↔ _
  have := limits lo
  exact and_congr_right fun _ => by omega

noncomputable def edits := W.build W.clock.terminal W.clock.bounds.1
noncomputable def rules (s : Bool) : Rules := W.edits.rules W.enabled s

theorem whole_iff (s : Bool) (n : Nat) : allow (W.rules s) 0 n ↔ Whole w n :=
  W.build_whole W.clock.bounds.1 W.enabled s n

theorem unary_iff (s : Bool) (n : Nat) : allow (W.rules s) 1 n ↔
    (0<n ∧ (n:Int)<2*(layout w).R ∧ n%2=1) ∨
    (n:Int)=(layout w).R ∨ (n:Int)=periodIndex w*(layout w).R ∨ W.active n := by
  unfold rules edits
  rw [W.build_unary]
  simp only [Unary,active,or_assoc]

theorem split_iff (s : Bool) (n : Nat) :
    allow (W.rules s) 2 n ↔ s=true ∧ (n:Int)=removal w :=
  W.build_split W.clock.bounds.1 W.enabled s n

theorem pure_digit : (W.rules true).digit (removal w).toNat=4 :=
  W.edits.split_digit W.enabled

theorem split_erased : (W.rules false).digit (removal w).toNat=0 :=
  W.edits.erased_split W.enabled

theorem caps (s : Bool) : FixedOctal.Start.Caps (W.rules s) (layout w).R.toNat (mask w) := by
  have h := width w
  have e := (layout w).r_even
  have d := split_bounds w
  obtain ⟨z,f,u⟩ := mask_fields w
  refine ⟨by omega,by omega,u,z,f,?_,?_,?_⟩
  · intro k hk
    rw [W.whole_iff]
    constructor
    · rintro (⟨p,b,h⟩|l)
      · exact ⟨p,by omega,h⟩
      · have := late_range w l
        omega
    · exact fun ⟨p,_,v⟩ => .inl ⟨p,by omega,v⟩
  · intro k hk
    rw [W.unary_iff]
    constructor
    · rintro (⟨p,b,h⟩|a|a|a)
      · exact .inl ⟨p,by omega,h⟩
      · exact .inr (by omega)
      · omega
      · have := (W.bounds a).1
        omega
    · rintro (⟨p,b,h⟩|a)
      · exact .inl ⟨p,by omega,h⟩
      · exact .inr (.inl (by omega))
  · intro k hk
    rw [W.split_iff]
    rintro ⟨_,ht⟩
    omega

theorem ordinary_start (s : Bool) {n : Nat} (hn : n≤2*(layout w).R.toNat) :
    game (W.rules s) n = FixedOctal.Start.chart (layout w).R.toNat (mask w) n :=
  (W.caps s).ordinary_start n hn

def radius (w : Nat) : Nat := (layout w).R.toNat
def long (w : Nat) : Nat := (periodIndex w*(layout w).R).toNat
def splitAmount (w : Nat) (s : Bool) : Nat := if s then (removal w).toNat else 0

theorem grid (s : Bool) (f : Nat → Nat)
    (parity : ∀n, f n<4 → f n%2=n%2)
    (p1 : ∀j, f (1+j*(layout w).R.toNat)=1+2*(j%2))
    (p2 : ∀j, f (2+j*(layout w).R.toNat)=2*(j%2)) :
    Moving.Bands.Grid (W.rules s) f (layout w).R.toNat
      (periodIndex w*(layout w).R).toNat (if s then (removal w).toNat else 0) := by
  have h := width w
  have e := (layout w).r_even
  have d := split_bounds w
  have el : (periodIndex w*(layout w).R)%2=0 := by
    rw [Int.mul_emod,e];simp
  refine ⟨by omega,by omega,by omega,by omega,?_,?_,?_,?_,?_,?_,parity,p1,p2⟩
  · cases s <;> simp <;> omega
  · intro k
    rw [W.split_iff]
    cases s <;> simp <;> omega
  · intro k hk he
    exact (W.unary_iff s k).mpr (.inl ⟨by omega,by omega,he⟩)
  · intro k hk he
    rw [W.unary_iff] at hk
    rcases hk with a|a|a|a
    · omega
    · omega
    · omega
    · have := (W.bounds a).2.2
      omega
  · exact (W.unary_iff s _).mpr (.inr (.inl (by omega)))
  · exact (W.unary_iff s _).mpr (.inr (.inr (.inl (by omega))))

theorem split_on (s : Bool) :
    0<splitAmount w s ↔ s=true := by
  have := split_bounds w
  have := width w
  cases s <;> simp [splitAmount] <;> omega

theorem split_cast {s : Bool} (hs : 0<splitAmount w s) :
    (splitAmount w s : Int)=removal w := by
  have := (split_on (w:=w) s).mp hs
  have := split_bounds w
  have := width w
  subst s
  simp [splitAmount]
  omega

theorem rules_whole_at (s : Bool) {n : Nat} (hn : (layout w).R<(n:Int))
    (a : Site w) (ha : legal a) (hc : col w n=col w (addr w a)) :
    allow (W.rules s) 0 n ↔ WholeAt w a.tag ((n:Int)-addr w a) :=
  (W.whole_iff s n).trans (whole_iff_at w hn a ha hc)

end Wires
end Octal.Binary.Short.Board.Literal

