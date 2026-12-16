import Low132
/-! Two pairs of donors suffice to reach every offset of any earlier band. -/
namespace Linear132
open StopOctal
set_option maxHeartbeats 5000000
set_option maxRecDepth 30000
variable {k n x y i z w : Nat}

theorem of_split (hk : 0<k) (hx : 0<x) (hy : 0<y) (he : x+y+D k=n)
    (hz : z=(g k x ^^^ g k y)) : MoveValue (rules k) (g k) n z :=
  (move k n z _).mpr (.inr ⟨hk,x,y,hx,hy,he,hz⟩)

theorem donor (hk : 0<k) (i : Nat) (ha : x=94 ∨ x=96 ∨ x=154 ∨ x=156) :
    g k (P k*i+x)=4*(i+1)+(if x<100 then 0 else 1) := by
  have mb := base_mod k i
  have hp := split_bounds hk
  have e : h (P k*i+x)=h x := by
    rw [Nat.add_comm,P,Nat.mul_assoc,h_shift (by omega)]
  have a : h x=4+(if x<100 then 0 else 1) := by
    rcases ha with rfl|rfl|rfl|rfl <;> decide +kernel
  have b := band_of hk (i:=i) (n:=P k*i+x) (by omega) (by omega)
  have c : extra k (P k*i+x)=0 := by
    unfold extra
    split <;> omega
  rw [g,ite_eq_right (by omega),b,c,e,a]
  omega

theorem partners (k : Nat) (hy : 25≤y) (hc : y%12=3 ∨ y%12=5) :
    (g k y=1 ∧ g k (y-2)=3) ∨ (g k y=3 ∧ g k (y-2)=1) := by
  have q : (h y=1 ∧ h (y-2)=3) ∨ (h y=3 ∧ h (y-2)=1) := by
    have p : col y=3 ∨ col y=5 := by unfold col; omega
    have t : col (y-2)+2=col y := by unfold col; omega
    have a : row (y-2)=row y := by unfold row; omega
    rw [h,h,ite_eq_right (by omega),ite_eq_right (show ¬special y by unfold special; omega),
      ite_eq_right (by omega),ite_eq_right (show ¬special (y-2) by unfold special; omega)]
    unfold ordinary
    split <;> split <;> omega
  rw [low_eq k (n:=y) (by omega),low_eq k (n:=y-2) (by omega)]
  exact q

theorem pair (hk : 0<k) (hn : 4≤h n) (hx : 0<x)
    (hc : x%12=10) (hg : x+D k+25≤n)
    (h0 : g k x=w) (h2 : g k (x+2)=w) :
    MoveValue (rules k) (g k) n (w ^^^ 1) ∧
    MoveValue (rules k) (g k) n (w ^^^ 3) := by
  let y := n-x-D k
  have hp := split_bounds hk
  have hy : 25≤y := by unfold y; omega
  have he : x+y+D k=n := by unfold y; omega
  have c := (site hn).cols
  have b := partners k hy (by omega)
  have l : MoveValue (rules k) (g k) n (w ^^^ g k y) :=
    of_split hk hx (by omega : 0<y) he (by rw [h0])
  have r : MoveValue (rules k) (g k) n (w ^^^ g k (y-2)) :=
    of_split hk (by omega : 0<x+2) (by omega : 0<y-2) (by omega) (by rw [h2])
  rcases b with ⟨a,b⟩|⟨a,b⟩ <;> rw [a] at l <;> rw [b] at r
  · exact ⟨l,r⟩
  · exact ⟨r,l⟩

theorem xor_small (w : Nat) (hx : x<4) (hy : y<4) :
    ((4*w+x) ^^^ y)=4*w+(x ^^^ y) := by
  have a := mod4 (4*w+x) y
  have b := div4 (4*w+x) y
  rw [show (4*w+x)%4=x by omega,show y%4=y by omega] at a
  rw [show (4*w+x)/4=w by omega,show y/4=0 by omega,Nat.xor_zero] at b
  omega

theorem earlier (hk : 0<k) (hn : 4≤h n) (hi : i<band k n)
    (hz : 4*(i+1)≤z) (hu : z<4*(i+1)+4) :
    MoveValue (rules k) (g k) n z := by
  have a : P k*i+P k≤P k*band k n := by
    rw [←Nat.mul_succ]
    exact Nat.mul_le_mul_left _ hi
  have s := (place hk hn).start
  have p := split_bounds hk
  have m := base_mod k i
  have e := pair (x:=P k*i+94) (w:=4*(i+1)+0) hk hn (by omega) (by omega)
    (by omega) (donor hk i (.inl rfl))
    (by rw [Nat.add_assoc]; exact donor hk i (.inr (.inl rfl)))
  have f := pair (x:=P k*i+154) (w:=4*(i+1)+1) hk hn (by omega) (by omega)
    (by omega) (donor hk i (.inr (.inr (.inl rfl))))
    (by rw [Nat.add_assoc]; exact donor hk i (.inr (.inr (.inr rfl))))
  rw [xor_small _ (by decide) (by decide),xor_small _ (by decide) (by decide)] at e f
  rcases (show z=4*(i+1)+0 ∨ z=4*(i+1)+1 ∨ z=4*(i+1)+2 ∨ z=4*(i+1)+3 by omega)
    with rfl|rfl|rfl|rfl
  · exact f.1
  · exact e.1
  · exact f.2
  · exact e.2

end Linear132
