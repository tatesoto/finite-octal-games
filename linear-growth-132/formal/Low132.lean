import Sites132
/-! Low moves. No truncation of the split parts is used. -/
namespace Linear132
open StopOctal
set_option maxHeartbeats 5000000
set_option maxRecDepth 30000
variable {k n x y z : Nat}

theorem xor_zero : (x ^^^ y)=0 ↔ x=y := by
  constructor
  · intro e
    have := congrArg (· ^^^ y) e
    simpa only [Nat.xor_assoc,Nat.xor_self,Nat.xor_zero,Nat.zero_xor] using this
  · rintro rfl; exact Nat.xor_self _

theorem same_band : (x ^^^ y)<4 ↔ x/4=y/4 := by
  change (x ^^^ y)<2^2 ↔ x/2^2=y/2^2
  rw [←xor_zero,←Nat.xor_div_two_pow,Nat.div_eq_zero_iff,or_iff_right (Nat.ne_of_gt (Nat.two_pow_pos 2))]

theorem parity (x y : Nat) : (x ^^^ y)%2=(x+y)%2 := by
  have e := Nat.xor_mod_two_pow (a:=x) (b:=y) (n:=1)
  change (x ^^^ y)%2=(x%2 ^^^ y%2) at e
  rw [e,Nat.add_mod]
  rcases (show x%2=0 ∨ x%2=1 by omega) with hx|hx <;>
    rcases (show y%2=0 ∨ y%2=1 by omega) with hy|hy <;> rw [hx,hy] <;> decide

theorem mod4 (x y : Nat) : (x ^^^ y)%4=(x%4 ^^^ y%4) := Nat.xor_mod_two_pow (n:=2)
theorem div4 (x y : Nat) : (x ^^^ y)/4=(x/4 ^^^ y/4) := Nat.xor_div_two_pow (n:=2)

theorem direct_clip (k n : Nat) (hz : z<4) :
    Direct (g k) n z ↔ Direct h n z := by
  constructor
  · rintro (w|⟨d,e,b,f⟩)
    · exact .inl w
    · exact .inr ⟨d,e,b, by have := clip k (n-d); omega⟩
  · rintro (w|⟨d,e,b,f⟩)
    · exact .inl w
    · exact .inr ⟨d,e,b, by have := clip k (n-d); omega⟩

theorem direct_cover (k n : Nat) (hz : z<4) (hlt : z<g k n) :
    Direct (g k) n z :=
  (direct_clip k n hz).mpr ((h_mex n).2 z (by have := clip k n; omega))

theorem direct_avoid (hk : 0<k) (n : Nat) : ¬Direct (g k) n (g k n) := by
  intro e
  by_cases hl : g k n<4
  · have t := (direct_clip k n hl).mp e
    rw [low_eq k (g_low.mp hl)] at t
    exact (h_mex n).1 t
  have hn : 4≤h n := (g_hi (k:=k)).mp (by omega)
  rcases e with ⟨_,v⟩|⟨d,hd,hdn,he⟩
  · omega
  have hv : 4≤h (n-d) := (g_hi (k:=k)).mp (by omega)
  have := (site hn).even
  have := (site hv).even
  have := (step_bounds hd).2.2 (by omega)
  have a := (g_exact hk hn).2.2.2.2
  have b := (g_exact hk hv).2.2.2.2
  rw [he] at a
  unfold row at a b
  omega

theorem child_three (hk : 0<k) (hy : 0<y) (he : 3+y+D k=n) :
    h n≠h y := by
  have e : n=y+132+216*(k-1) := by unfold D P at *; omega
  by_cases hw : 4≤y
  · intro hny
    apply (h_mex n).1
    right
    refine ⟨132,by decide +kernel,by omega,?_⟩
    rw [hny,show n-132=y+216*(k-1) by omega,h_shift hw]
  · have t : ∀ a ∈ List.range 4, 0<a → h (a+132)≠h a := by decide +kernel
    rw [e,h_shift (by omega)]
    exact t y (List.mem_range.mpr (by omega)) hy

theorem high_parent (hk : 0<k) (a : Site x) (b : Site y)
    (he : x+y+D k=n) : h n=1+2*((row x+row y)%2) := by
  have := a.cols
  have := b.cols
  have := a.lo
  have := b.lo
  have := split_bounds hk
  have c : col n=5 ∨ col n=7 ∨ col n=9 := by unfold col; omega
  have r : row n%2=(row x+row y)%2 := by unfold row; omega
  rw [h,ite_eq_right (by omega),ite_eq_right (by unfold special; omega),
    ordinary,ite_eq_right (by omega)]
  omega

theorem high_low_hole (hk : 0<k) (hx : 4≤h x) (hy : 4≤h y)
    (he : x+y+D k=n) (hl : h n<4) : g k n ≠ (g k x ^^^ g k y) := by
  intro e
  have f := congrArg (· % 4) e
  rw [mod4,low_eq k hl,Nat.mod_eq_of_lt hl,high_parent hk (site hx) (site hy) he] at f
  have t : ∀ i ∈ List.range 3, ∀ j ∈ List.range 3,
      1+2*(((if i=0 then 1 else 0)+(if j=0 then 1 else 0))%2)≠(i ^^^ j) := by decide +kernel
  have u (m : Nat) (hm : 4≤h m) :
      g k m%4∈List.range 3 ∧ (if g k m%4=0 then 1 else 0)=row m%2 := by
    obtain ⟨a,b⟩ := (g_exact hk hm).2.2.2
    rw [List.mem_range]
    split <;> omega
  have w := t _ (u x hx).1 _ (u y hy).1
  rw [(u x hx).2,(u y hy).2] at w
  omega

theorem low_split_avoid (hk : 0<k) (hx : 0<x) (hy : 0<y)
    (he : x+y+D k=n) (hl : h n<4) : g k n ≠ (g k x ^^^ g k y) := by
  intro e
  have hl' : (g k x ^^^ g k y)<4 := by rw [←e]; exact g_low.mpr hl
  have same := same_band.mp hl'
  by_cases hX : 4≤g k x
  · exact high_low_hole hk (g_hi.mp hX) ((g_hi (k:=k)).mp (by omega)) he hl e
  have tx := (g_low (k:=k) (n:=x)).mp (by omega)
  have ty := (g_low (k:=k) (n:=y)).mp (by omega)
  rw [low_eq k hl,low_eq k tx,low_eq k ty] at e
  by_cases h3 : x=3
  · subst x
    rw [show h 3=0 by decide +kernel,Nat.zero_xor] at e
    exact child_three hk hy he e
  by_cases h4 : y=3
  · subst y
    rw [show h 3=0 by decide +kernel,Nat.xor_zero] at e
    exact child_three hk hx (by omega) e
  have := split_bounds hk
  have p := h_even (n:=n) (by omega) hl
  rw [e,parity] at p
  have := h_even h3 tx
  have := h_even h4 ty
  omega

end Linear132
