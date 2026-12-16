import High132
import Donors132
/-! The exact normal-play sequence, for every positive k and every heap size. -/
namespace Linear132
open StopOctal
set_option maxHeartbeats 5000000
set_option maxRecDepth 30000
variable {k n z : Nat}

theorem present_zero (hk : 0<k) (h5 : h n=5) :
    MoveValue (rules k) (g k) n (4*(band k n+1)) := by
  have t := (place hk (n:=n) (by omega)).five h5
  have e := before_five h5
  have b : band k (n-12)=band k n := band_of hk (by omega) (by omega)
  apply (move _ _ _ _).mpr
  left; right
  refine ⟨12,by decide +kernel,by omega,?_⟩
  rw [g,ite_eq_right (by omega),b,no_extra hk (n:=n-12) (by omega),e]
  omega

theorem early_donor (hk : 0<k) (a : n=46 ∨ n=48) : g k n=4 := by
  have b := split_bounds hk
  have e : h n=4 := by rcases a with rfl|rfl <;> decide +kernel
  rw [g,ite_eq_right (by omega),first_band hk (by omega),no_extra hk (n:=n) (by omega),e]

theorem present_one (hk : 0<k) (e : n+14=P k ∨ n+12=P k) :
    MoveValue (rules k) (g k) n 5 := by
  have b := split_bounds hk
  have h5 := exceptional hk e
  have t := pair (x:=46) (w:=4) hk (n:=n) (by omega) (by decide) (by decide)
    (by omega) (early_donor hk (.inl rfl)) (early_donor hk (.inr rfl))
  exact t.1

theorem cover (hk : 0<k) (hz : z<g k n) : MoveValue (rules k) (g k) n z := by
  by_cases hlow : z<4
  · exact (move _ _ _ _).mpr (.inl (direct_cover _ _ hlow hz))
  have high : 4≤h n := (g_hi (k:=k)).mp (by omega)
  have t := (g_exact hk high).1
  have p := (g_exact hk high).2.1
  by_cases lt : z<4*(band k n+1)
  · exact earlier hk high (i:=z/4-1) (by omega) (by omega) (by omega)
  have v := (site high).values
  by_cases e : n+14=P k ∨ n+12=P k
  · have h5 := exceptional hk e
    have := first_band hk (n:=n) (by omega)
    rw [extra,ite_eq_left e] at t
    rcases (show z=4*(band k n+1) ∨ z=5 by omega) with a|a
    · rw [a]; exact present_zero hk h5
    · rw [a]; exact present_one hk e
  rw [extra,ite_eq_right e] at t
  rw [show z=4*(band k n+1) by omega]
  exact present_zero hk (by omega)

theorem predicted_mex (hk : 0<k) (n : Nat) :
    IsMex (MoveValue (rules k) (g k) n) (g k n) := by
  refine ⟨?_,fun z hz => cover hk hz⟩
  rw [move]
  rintro (e|⟨_,x,y,hx,hy,eq,v⟩)
  · exact direct_avoid hk n e
  · exact split_avoid hk hx hy eq v

theorem exact_word (hk : 0<k) (n : Nat) : game (rules k) n=g k n :=
  (game_unique _ _ (predicted_mex hk) n).symm

theorem family_formula (hk : 0<k) (n : Nat) :
    game (rules k) n = h n +
      (if 4≤h n then 4*((n-94)/(216*k)) else 0) +
      (if n+14=216*k ∨ n+12=216*k then 1 else 0) := by
  rw [exact_word hk,g]
  by_cases hv : h n<4
  · have hv' := no_extra hk (n:=n) (by omega)
    unfold extra P at hv'
    rw [ite_eq_left hv,ite_eq_right (by omega),hv']
    omega
  · rw [ite_eq_right hv,ite_eq_left (by omega)]
    rfl

theorem formula132 (n : Nat) :
    game (rules 1) n = h n +
      (if 4≤h n then 4*((n-94)/216) else 0) +
      (if n=202 ∨ n=204 then 1 else 0) := by
  rw [family_formula (by decide : 0<1)]
  have he : (n+14=216*1 ∨ n+12=216*1) ↔ (n=202 ∨ n=204) := by omega
  simp only [he,Nat.mul_one]

theorem clipped (k n : Nat) :
    min (game (rules k) n) 4=min (game (rules 0) n) 4 := by
  by_cases w : k=0
  · rw [w]
  · rw [exact_word (by omega : 0<k),control,clip]

end Linear132
