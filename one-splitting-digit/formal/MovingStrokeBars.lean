import MovingStrokeBar

namespace Moving.AddressBook
open Moving.Addr Moving.Early
variable {n x i j k l a b : Nat} {p q : Int} {z : Mark} {I : Ink} {G : Int → Prop}

theorem bar_sub (n i j a : Nat) :
    bar n i j-bar n a 0=((i:Int)-a)*pitch n-j := by
  unfold bar;rw [Int.sub_mul];omega

theorem bar_sum (n i j a : Nat) :
    bar n (a+i) j-bar n a 0=bar n i j := by
  rw [bar_sub,Int.natCast_add];unfold bar;rw [show (a:Int)+i-a=i by omega]

theorem page_multiple (n : Nat) (hp : 0≤p) (hd : pitch n∣p) :
    ∃ i : Nat,p=(i:Int)*pitch n := by
  obtain ⟨k,hk⟩ := hd
  rw [Int.mul_comm] at hk
  have h : 0≤k := ordered_pages' (n:=n) (p:=0) (q:=k) (by rw [Int.zero_mul];omega)
  exact ⟨k.toNat,by rw [Int.toNat_of_nonneg h,hk]⟩
where
  ordered_pages' {n : Nat} {p q : Int} (h : p*pitch n≤q*pitch n) : p≤q := by
    by_cases u : p≤q
    · exact u
    have := Int.mul_lt_mul_of_pos_right (show q<p by omega) (show 0<pitch n by have := pitch_large n;omega)
    omega

theorem bar_difference (n i j a : Nat) (h : a<i) :
    6-(j:Int)≤bar n i j-bar n a 0 := by
  have h₀ := pitch_large n
  have t := Int.mul_le_mul_of_nonneg_right (show (1:Int)≤(i:Int)-a by omega) (show 0≤pitch n by omega)
  rw [Int.one_mul] at t
  rw [bar_sub];omega

theorem bar_le (n i j a : Nat) (h : a≤i) :
    -(j:Int)≤bar n i j-bar n a 0 := by
  by_cases e : a=i
  · subst i;rw [bar_sub,Int.sub_self,Int.zero_mul];omega
  have := bar_difference n i j a (by omega);omega

theorem bar_first (n i j a : Nat) :
    pitch n ∣ bar n i j-bar n a 0+j := by
  rw [bar_sub,Int.sub_add_cancel]
  exact ⟨(i:Int)-a,Int.mul_comm _ _⟩

theorem bar_choice (n a j : Nat) (hp : 0≤p-bar n a 0) (hd : pitch n ∣ p-bar n a 0+j) :
    ∃ i, p=bar n i j ∧ a≤i ∧ (0<j → a<i) := by
  obtain ⟨k,hk⟩ := page_multiple n (by omega) hd
  have hm := bar_sum n k j a
  unfold bar at hm
  have t : 0<j → 0<k := by
    intro h
    by_cases q : k=0
    · apply False.elim
      rw [q,Int.natCast_zero,Int.zero_mul] at hk;omega
    · omega
  exact ⟨a+k,by unfold bar at *;omega,by omega,by intro h;have := t h;omega⟩

theorem bars_live (n a : Nat) (p : Int) :
    onPage n p (Live a) ↔ Bands.ends (depth n) (p-bar n a 0) := by
  constructor
  · rintro ⟨i,j,rfl,⟨rfl,h⟩|⟨rfl,h⟩⟩
    · have := bar_le n i 0 a h
      exact ⟨by omega,.inl (by simpa [pitch] using bar_first n i 0 a)⟩
    · have := bar_difference n i 2 a h
      exact ⟨by omega,.inr (bar_first n i 2 a)⟩
  · rintro ⟨hp,h|h⟩
    · obtain ⟨i,he,t,_⟩ := bar_choice n a 0 hp (by simpa [pitch] using h)
      exact ⟨i,0,he,.inl ⟨rfl,t⟩⟩
    · obtain ⟨i,he,_,t⟩ := bar_choice n a 2 hp h
      exact ⟨i,2,he,.inr ⟨rfl,t (by decide)⟩⟩

theorem bars_inset (n a : Nat) (p : Int) :
    onPage n p (fun i j => a<i ∧ j=1) ↔ Bands.center (depth n) (p-bar n a 0) := by
  constructor
  · rintro ⟨i,j,rfl,h,rfl⟩
    have := bar_difference n i 1 a h
    exact ⟨by omega,bar_first n i 1 a⟩
  · rintro ⟨hp,h⟩
    obtain ⟨i,he,_,t⟩ := bar_choice n a 1 hp h
    exact ⟨i,1,he,t (by decide),rfl⟩

end Moving.AddressBook
