import Low132
/-! A current-band split with a high donor cannot hit the predicted mex. -/
namespace Linear132
open StopOctal
set_option maxHeartbeats 5000000
set_option maxRecDepth 30000
variable {k n x y : Nat}

theorem late_left (hk : 0<k) (hn : 4≤h n) (hx : 4≤h x)
    (hx' : x+D k<n) (he : band k x=band k n) :
    h x=4 ∧ (h n=4 ∨ (h n=5 ∧ extra k n=1)) := by
  have b := place hk hx
  have s := b.start
  have d := b.five
  rw [he] at s d
  have := (place hk hn).finish
  have vx := (site hx).values
  have bd := split_bounds hk
  constructor
  · apply Classical.byContradiction
    intro e
    have := d (by omega)
    omega
  rcases (site hn).values with e|e
  · exact .inl e
  right
  refine ⟨e,?_⟩
  have f := ((place hk hn).five e).2
  rcases s with l|⟨k0,w⟩
  · omega
  rw [k0,Nat.mul_zero] at f
  have := (site hn).later e
  unfold extra
  split <;> omega

theorem one_high_hole (hk : 0<k) (hx : 4≤h x) (hy : 0<y)
    (he : x+y+D k=n) (hn : 4≤h n) : g k n ≠ (g k x ^^^ g k y) := by
  intro e
  have bd := split_bounds hk
  have := (site hx).even
  have := (site hn).even
  have yo : y%2=1 := by omega
  have ly : h y<4 := by
    apply Classical.byContradiction
    intro w
    have := (site (n:=y) (by omega)).even
    omega
  rw [low_eq k ly] at e
  have v := congrArg (· /4) e
  rw [div4,show h y/4=0 by omega,Nat.xor_zero,(g_exact hk hn).2.1,(g_exact hk hx).2.1] at v
  obtain ⟨x4,q⟩ := late_left hk hn hx (by omega) (by omega)
  have tx := (g_exact hk hx).1
  have tn := (g_exact hk hn).1
  have ux := no_extra hk (n:=x) (by omega)
  by_cases yh : y=3
  · have y0 : h y=0 := by rw [yh]; decide +kernel
    rw [y0,Nat.xor_zero] at e
    have := child_three hk (n:=n) (y:=x) (by have := (site hx).lo; omega) (by omega)
    omega
  have y1 := h_even yh ly
  have ew := congrArg (· %2) e
  rw [parity] at ew
  rcases q with n4|h5
  · have := no_extra hk (n:=n) (by omega)
    omega
  · omega

theorem split_avoid (hk : 0<k) (hx : 0<x) (hy : 0<y) (he : x+y+D k=n) :
    g k n ≠ (g k x ^^^ g k y) := by
  by_cases hl : h n<4
  · exact low_split_avoid hk hx hy he hl
  by_cases hx' : 4≤h x
  · exact one_high_hole hk hx' hy he (by omega)
  by_cases hy' : 4≤h y
  · rw [Nat.xor_comm]
    exact one_high_hole hk hy' hx (by omega) (by omega)
  have a : g k x<4 := g_low.mpr (by omega)
  have b : g k y<4 := g_low.mpr (by omega)
  have c : (g k x ^^^ g k y)<4 := same_band.mpr (by omega)
  have d : 4≤g k n := g_hi.mpr (by omega)
  omega

end Linear132
