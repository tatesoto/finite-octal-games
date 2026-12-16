import Control132
/-! Local arithmetic of the period table and the band decomposition. -/
namespace Linear132
open StopOctal
set_option maxHeartbeats 4000000
set_option maxRecDepth 30000
variable {n k i m x y : Nat}

theorem reduce (n : Nat) :
    ∃ a s, a<220 ∧ n=a+216*s ∧ (s=0 ∨ 4≤a) ∧ h n=h a := by
  by_cases hn : n<4
  · exact ⟨n,0,by omega,by omega,.inl rfl,rfl⟩
  let a := (n-4)%216+4
  let s := (n-4)/216
  have he : n=a+216*s := by unfold a s; omega
  have ha : 4≤a := by unfold a; omega
  exact ⟨a,s,by unfold a; omega,he,.inr ha,by rw [he,h_shift ha]⟩

theorem h_bound (n : Nat) : h n≤5 := by
  obtain ⟨a,s,h1,_,_,h2⟩ := reduce n
  have h3 : ∀ y ∈ List.range 220, h y≤5 := by decide +kernel
  exact h2.symm ▸ h3 a (List.mem_range.mpr h1)

theorem h_even (hn : n≠3) (hlo : h n<4) : h n%2=n%2 := by
  obtain ⟨a,s,h1,h2,h3,h4⟩ := reduce n
  have h5 : ∀ y ∈ List.range 220, y≠3 → h y<4 → h y%2=y%2 := by decide +kernel
  have := h5 a (List.mem_range.mpr h1) (by omega) (by omega)
  omega

structure Site (n : Nat) : Prop where
  lo : 46≤n
  cols : n%12=10 ∨ n%12=0
  values : h n=4 ∨ h n=5
  tag : h n=4 ↔ row n%2=1
  limits : n%216=0 ∨ n%216=46 ∨ n%216=48 ∨ 94≤n%216
  later : h n=5 → n%216=154 ∨ n%216=156 ∨ n%216=202 ∨ n%216=204

theorem site (hn : 4≤h n) : Site n := by
  obtain ⟨a,s,h1,h2,_,h4⟩ := reduce n
  have tab : ∀ y ∈ List.range 220, 4≤h y →
      46≤y ∧ (y%12=10 ∨ y%12=0) ∧ (h y=4 ∨ h y=5) ∧
      (h y=4 ↔ row y%2=1) ∧
      (y%216=0 ∨ y%216=46 ∨ y%216=48 ∨ 94≤y%216) ∧
      (h y=5 → y%216=154 ∨ y%216=156 ∨ y%216=202 ∨ y%216=204) := by decide +kernel
  obtain ⟨u,v,w,r,t,l⟩ := tab a (List.mem_range.mpr h1) (by omega)
  have c : n%216=a%216 := by omega
  have f : n%12=a%12 := by omega
  have g1 : row n%2=row a%2 := by unfold row; omega
  exact ⟨by omega,f.symm ▸ v,by omega,by omega,by rw [c]; exact t,
    by rw [c,h4]; exact l⟩

theorem Site.even (s : Site n) : n%2=0 := by have := s.cols; omega

theorem before_five (hv : h n=5) : h (n-12)=4 := by
  obtain ⟨a,s,h1,h2,_,h4⟩ := reduce n
  have t : ∀ y ∈ List.range 220, h y=5 → 16≤y ∧ h (y-12)=4 := by decide +kernel
  obtain ⟨ha,hb⟩ := t a (List.mem_range.mpr h1) (by omega)
  rw [show n-12=a-12+216*s by omega,h_shift (by omega),hb]

theorem clip (k n : Nat) : min (g k n) 4=min (h n) 4 := by unfold g; split <;> omega

theorem low_eq (k : Nat) (hn : h n<4) : g k n=h n := by rw [g,ite_eq_left hn]

theorem g_low : g k n<4 ↔ h n<4 := by have := clip k n; omega

theorem g_hi : 4≤g k n ↔ 4≤h n := by have := clip k n; omega

theorem exceptional (hk : 0<k) (he : n+14=P k ∨ n+12=P k) : h n=5 := by
  have := split_bounds hk
  rcases he with he|he
  · rw [show n=202+216*(k-1) by unfold P at *; omega,h_shift (by decide)]
    decide +kernel
  · rw [show n=204+216*(k-1) by unfold P at *; omega,h_shift (by decide)]
    decide +kernel

theorem no_extra (hk : 0<k) (hn : h n≠5) : extra k n=0 :=
  ite_eq_right (fun he => hn (exceptional hk he))

theorem g_exact (hk : 0<k) (hn : 4≤h n) :
    g k n=4*(band k n+1)+(h n-4+extra k n) ∧
    g k n/4=band k n+1 ∧ g k n%4=h n-4+extra k n ∧
    g k n%4≤2 ∧ (g k n%4=0 ↔ row n%2=1) := by
  have t := site hn
  have := t.values
  have := t.tag
  rw [g,ite_eq_right (by omega)]
  by_cases he : n+14=P k ∨ n+12=P k
  · have := exceptional hk he
    rw [extra,ite_eq_left he]
    omega
  · rw [extra,ite_eq_right he]; omega

theorem base_mod (k i : Nat) : P k*i%216=0 := by
  unfold P
  rw [Nat.mul_assoc]
  omega

theorem band_of (hk : 0<k) (hl : P k*i+94≤n) (hu : n<P k*i+P k+94) :
    band k n=i := by
  have := split_bounds hk
  apply Nat.le_antisymm
  · apply Nat.le_of_lt_succ
    rw [band,Nat.div_lt_iff_lt_mul (by omega),Nat.succ_mul,Nat.mul_comm i]
    omega
  · rw [band,Nat.le_div_iff_mul_le (by omega),Nat.mul_comm i]; omega

theorem first_band (hk : 0<k) (hn : n<P k+94) : band k n=0 :=
  Nat.div_eq_of_lt (by have := split_bounds hk; omega)

structure Place (k n : Nat) : Prop where
  start : P k*band k n+94≤n ∨ (band k n=0 ∧ (n=46 ∨ n=48))
  finish : n≤P k*band k n+P k+48
  five : h n=5 → P k*band k n+154≤n ∧ n+12≤P k*band k n+P k

theorem place (hk : 0<k) (hn : 4≤h n) : Place k n := by
  have t := site hn
  have l := t.limits
  have := t.lo
  have pb := split_bounds hk
  have mb := base_mod k (band k n)
  have hd : P k*band k n≤n-94 := Nat.mul_div_le _ _
  have hm := Nat.mod_lt (n-94) (show 0<P k by omega)
  have he : P k*band k n+(n-94)%P k=n-94 := Nat.div_add_mod _ _
  constructor
  · by_cases h1 : n<94
    · have := first_band hk (n:=n) (by omega); omega
    · left; omega
  · omega
  · intro hn5
    have := t.later hn5
    omega

end Linear132
