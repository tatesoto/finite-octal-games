import Power132
/-! Two atoms suffice for the upper bound needed to encode a product.
An exact square is obtained for powers of two, but soundness only needs
the upper estimate. -/
namespace Linear132.Arithmetic
set_option maxHeartbeats 5000000
set_option maxRecDepth 30000
variable {k n a b p q A r : Nat}

theorem truncated_step (hk : 0<k) (ha : T k a (a+k) (a+a+k+k)) :
    IsPow (a/k+2) := by
  have z := ((read _ _ _ _).mp ha).2
  unfold F at z
  rw [Nat.add_div_right _ hk,Nat.add_div_right _ hk,Nat.add_div_right _ hk] at z
  have b := parity (a/k+1) (a/k+1+1)
  have q0 := Nat.div_add_mod a k
  have r0 := Nat.mod_lt a hk
  have u : a/k+a/k≤(a+a)/k := by
    rw [Nat.le_div_iff_mul_le hk,Nat.add_mul,Nat.mul_comm (a/k)]
    omega
  have v : (a+a)/k<a/k+a/k+2 := by
    rw [Nat.div_lt_iff_lt_mul hk,Nat.add_mul,Nat.add_mul,Nat.mul_comm (a/k)]
    omega
  have e : (a+a)/k=a/k+a/k := by omega
  apply (xor_mask (by omega)).mp
  rw [show a/k+2-1=a/k+1 by omega,show a/k+2=a/k+1+1 by omega]
  omega

theorem cap_estimate (hp : 2≤p) (ha : 2≤A) (hr : r<p-1)
    (pA : IsPow A) (pq : IsPow q) (eq : q=p+(p-1)*A+r) : q≤p*p := by
  have step : (p-1)*A+A=p*A := by
    rw [Nat.sub_mul,Nat.one_mul,Nat.sub_add_cancel (Nat.le_mul_of_pos_left _ (by omega))]
  by_cases al : A<p
  · have u := Nat.mul_le_mul_left (p-1) (show A+1≤p by omega)
    rw [Nat.mul_succ,show (p-1)*p=p*p-p by rw [Nat.sub_mul,Nat.one_mul]] at u
    omega
  obtain ⟨i,hi⟩ := pA
  obtain ⟨j,hj⟩ := pq
  have lt : A<q := by
    have := Nat.le_mul_of_pos_left A (show 0<p-1 by omega)
    omega
  have d : A∣q := by
    rw [hi,hj]
    exact Nat.pow_dvd_pow 2 (Nat.le_of_lt ((Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp
      (by omega)))
  have e : A∣p+r := by
    rw [Nat.dvd_add_iff_left (Nat.dvd_mul_left A (p-1)),show p+r+(p-1)*A=q by omega]
    exact d
  obtain ⟨u,hu⟩ := e
  have z : p+r=A := by
    by_cases t : 2≤u
    · have := Nat.mul_le_mul_left A t; omega
    rcases (show u=0 ∨ u=1 by omega) with h|h
    · rw [h,Nat.mul_zero] at hu; omega
    · rw [h,Nat.mul_one] at hu; omega
  have y : q=p*A := by omega
  by_cases h : A=p
  · rw [y,h]
    exact Nat.le_refl _
  have v : q<A*A := by rw [y]; exact Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
  have w : A*A<2*q := by
    rw [y,←Nat.mul_assoc]
    exact Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
  have a1 : j<i+i := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp
    (by rw [Nat.pow_add,←hi,←hj]; exact v)
  have a2 : i+i<j+1 := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp
    (by rw [Nat.pow_add,Nat.pow_succ,←hi,←hj,Nat.mul_comm q]; exact w)
  omega

def Cap (b q : Nat) :=
  ∃ k a, b=k+1 ∧ Pow q ∧ q=a+k+k+k+1 ∧ T k a (a+k) (a+a+k+k)

theorem cap_sound (h : Cap b q) : 2≤b ∧ q≤b*b := by
  obtain ⟨k,a,e,p,f,t⟩ := h
  have hk := t.1
  have ho : 2≤b := by omega
  have nn := Nat.zero_le (a/k)
  refine ⟨ho,cap_estimate ho (A:=a/k+2) (r:=a%k) (by omega)
    (by have := Nat.mod_lt a hk; omega) (truncated_step hk t) ((power_iff _).mp p).2 ?_⟩
  have := Nat.div_add_mod a k
  rw [show b-1=k by omega,Nat.mul_add]
  omega

theorem cap_complete (hb : 2≤b) (pb : IsPow b) : Cap b (b*b) := by
  obtain ⟨k,a,e,_,q,v,_,t⟩ := (sq_iff b (b*b)).mpr ⟨hb,pb,rfl⟩
  exact ⟨k,a,e,q,v,t⟩

end Linear132.Arithmetic
