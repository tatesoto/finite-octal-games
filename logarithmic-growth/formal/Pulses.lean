import Local

/-! Derive low-hole consequences from the actual five-site pulse shape. -/
namespace StopOctal.Short

structure Pulse (g : Nat → Nat) (x : Nat) : Prop where
  col : x%64=5
  phase : (x/64)%H + 2*(A/64) < H
  main : S ≤ g x
  d : g (x+A) = background x
  e : g (x+2*A) = background (x+A)
  u : S ≤ g (x+P+8)
  w : S ≤ g (x+P+8+A)
  after : g (x+3*A) = background (x+3*A)

structure PulseLayout (g : Nat → Nat) : Prop where
  column : ∀ m, 2*P ≤ m → g m ≠ background m → Usable m
  unique : ∀ m y, 2*P ≤ m → 2*P ≤ y → g m ≠ background m →
           g y ≠ background y → m/64=y/64 → m=y
  low : ∀ m, 2*P ≤ m → g m ≠ background m → g m < S → m%64=5
  explain : ∀ m, 2*P ≤ m → g m ≠ background m → m%64=5 →
            ∃ x, Pulse g x ∧ (m=x ∨ m=x+A ∨ m=x+2*A)

theorem pulse_order {g : Nat → Nat} {x : Nat} (p : Pulse g x) :
    background x < background (x+A) ∧
    background (x+A) < background (x+2*A) ∧
    background (x+3*A) < background (x+2*A) := by
  have hp := p.phase
  unfold background H A at *
  omega

theorem earlier_cause {g : Nat → Nat} (w : PulseLayout g) {m : Nat}
    (hm : 2*P ≤ m) (he : g m ≠ background m) (hl : g m < S) :
    ∃ y, y%64=5 ∧ m=y+A ∧ g m=background y ∧ g y ≠ background y ∧
         S ≤ g (y+P+8) := by
  obtain ⟨x,hx,h|h|h⟩ := w.explain m hm he (w.low m hm he hl)
  · subst m; have := hx.main; exfalso; omega
  · subst m
    refine ⟨x,hx.col,rfl,hx.d,?_,hx.u⟩
    have h1 := hx.main
    have h2 := bg_small x
    omega
  · subst m
    refine ⟨x+A,?_,by omega,hx.e,?_,?_⟩
    · have := hx.col; unfold A; omega
    · rw [hx.d]; exact Nat.ne_of_lt (pulse_order hx).1
    · rw [show x+A+P+8=x+P+8+A by omega]
      exact hx.w

theorem changes {g : Nat → Nat} (w : PulseLayout g) : LowChanges g where
  column := w.column
  unique := w.unique
  lowered m hm he hl := by
    obtain ⟨x,hc,he',hb,_⟩ := earlier_cause w hm he hl
    exact ⟨x,hc,he',hb⟩

theorem erased_above {g : Nat → Nat} (w : PulseLayout g)
    {n z : Nat} (hn : 3*P ≤ n) (he : Erased g n z) :
    g n ≤ z := by
  obtain ⟨m,hc,hm,rfl,rfl⟩ := he
  have hb : 2*P ≤ m := by unfold P A at *; omega
  obtain ⟨x,hx,h|h|h⟩ := w.explain m hb hm hc
  · subst m; rw [hx.d]; exact Nat.le_refl _
  · subst m; rw [show x+A+A=x+2*A by omega,hx.e]
    exact Nat.le_refl _
  · subst m; rw [show x+2*A+A=x+3*A by omega,hx.after]
    exact Nat.le_of_lt (pulse_order hx).2.2

theorem inserted_high {g : Nat → Nat} (w : PulseLayout g)
    {n z : Nat} (hn : 3*P ≤ n) (he : Inserted g n z) :
    S ≤ g n := by
  obtain ⟨x,hc,hx,rfl,rfl⟩ := he
  have hlarge : 2*P ≤ x+A := by unfold P A at *; omega
  have hsmall : g (x+A) < S := hx.symm ▸ bg_small x
  have hne : g (x+A) ≠ background (x+A) := by
    rw [hx]
    exact distinct (by unfold A; omega) (by rw [Nat.add_sub_cancel_left]; decide)
  obtain ⟨y,_,hy,_,_,hh⟩ := earlier_cause w hlarge hne hsmall
  rw [show x=y by omega]; exact hh

theorem low_miss {g : Nat → Nat} (w : PulseLayout g)
    {n : Nat} (hn : 3*P ≤ n) (hl : g n < S) : ¬Value g n (g n) := by
  rw [low_holes (changes w) hn hl]
  by_cases he : g n = background n
  · exact .inl ⟨he,fun h => Nat.not_le_of_gt hl (inserted_high w hn h)⟩
  obtain ⟨y,hc,hy,hb,he',_⟩ := earlier_cause w (by omega : 2*P≤n) he hl
  exact .inr ⟨y,hc,he',hy,hb⟩

theorem lower_present {g : Nat → Nat} (w : PulseLayout g)
    {n z : Nat} (hn : 3*P ≤ n) (hz : z<S) (hlt : z < g n)
    (hne : z ≠ background n) : Value g n z :=
  (short_low_iff (changes w) hn hz).mpr (.inl
    ⟨hne,fun h => Nat.not_le_of_gt hlt (erased_above w hn h)⟩)

theorem low_le_bg {g : Nat → Nat} (w : PulseLayout g)
    {n : Nat} (hn : 3*P ≤ n) (hl : g n < S) : g n ≤ background n := by
  by_cases he : g n = background n
  · exact Nat.le_of_eq he
  have hm : 2*P≤n := by omega
  obtain ⟨x,hx,h|h|h⟩ := w.explain n hm he (w.low n hm he hl)
  · subst n; have := hx.main; omega
  · subst n; rw [hx.d]; exact Nat.le_of_lt (pulse_order hx).1
  · subst n; rw [hx.e]; exact Nat.le_of_lt (pulse_order hx).2.1

end StopOctal.Short
