import Power132
import Periods132
/-! Two-heap decision in terms of addition and divisibility, and a
nonperiodic affine slice of the three-heap relation for every fixed k. -/
namespace Linear132.Arithmetic
open StopOctal StopOctal.NormalPlay
set_option maxHeartbeats 5000000
set_option maxRecDepth 30000
variable {k x y a u v : Nat}

def Bucket (k x u : Nat) :=
  216*k∣u ∧ u≤x-94 ∧ x-94<u+216*k

def Match (k x y u v : Nat) :=
  (h x<4 ∧ h y<4 ∧ h x=h y) ∨
  (4≤h x ∧ 4≤h y ∧ u=v ∧ h x+extra k x=h y+extra k y)

theorem bucket_iff (hk : 0<k) : Bucket k x u ↔ u=P k*band k x := by
  constructor
  · rintro ⟨⟨a,rfl⟩,h1,h2⟩
    have t : band k x=a := by
      unfold band P
      apply Nat.div_eq_of_lt_le
      · rwa [Nat.mul_comm]
      · rwa [Nat.succ_mul,Nat.mul_comm a]
    rw [t]
    rfl
  · rintro rfl
    have hp : 0<P k := by unfold P; omega
    have t := Nat.mod_lt (x-94) hp
    have e : P k*band k x+(x-94)%P k=x-94 := Nat.div_add_mod _ _
    change P k∣_ ∧ _ ∧ _<P k*band k x+P k
    exact ⟨Nat.dvd_mul_right _ _,by omega,by omega⟩

theorem pair_test (hk : 0<k) (hx : Bucket k x u) (hy : Bucket k y v) :
    losing (rules k) [x,y] ↔ Match k x y u v := by
  rw [zero_iff]
  simp only [value,Nat.xor_zero,xor_zero,exact_word hk]
  rw [(bucket_iff hk).mp hx,(bucket_iff hk).mp hy,Match,
    Nat.mul_left_cancel_iff (show 0<P k by unfold P; omega)]
  have cx := clip k x
  have cy := clip k y
  by_cases lx : h x<4
  · by_cases ly : h y<4
    · rw [low_eq k lx,low_eq k ly]; omega
    · omega
  by_cases ly : h y<4
  · omega
  have a := (g_exact hk (n:=x) (by omega))
  have b := (g_exact hk (n:=y) (by omega))
  omega

theorem pair_yes (hk : 0<k) (x y : Nat) :
    losing (rules k) [x,y] ↔ ∃u v, Bucket k x u ∧ Bucket k y v ∧ Match k x y u v := by
  constructor
  · intro h0
    have a := (bucket_iff hk (x:=x)).mpr rfl
    have b := (bucket_iff hk (x:=y)).mpr rfl
    exact ⟨_,_,a,b,(pair_test hk a b).mp h0⟩
  · rintro ⟨u,v,a,b,c⟩; exact (pair_test hk a b).mpr c

theorem pair_no (hk : 0<k) (x y : Nat) :
    (¬losing (rules k) [x,y]) ↔ ∃u v, Bucket k x u ∧ Bucket k y v ∧ ¬ Match k x y u v := by
  constructor
  · intro h0
    have a := (bucket_iff hk (x:=x)).mpr rfl
    have b := (bucket_iff hk (x:=y)).mpr rfl
    exact ⟨_,_,a,b,fun e => h0 ((pair_test hk a b).mpr e)⟩
  · rintro ⟨u,v,a,b,c⟩ e; exact c ((pair_test hk a b).mp e)

def slice (k a : Nat) := T k (k*a) (k*(a+1)) (k*(a+a+2))

theorem slice_iff (hk : 0<k) (a : Nat) : slice k a ↔ IsPow (a+2) := by
  rw [slice,on_multiples hk]
  have t : T 1 a (a+1) (a+a+2) ↔ IsPow (a+2) := by
    simpa only [Nat.one_mul] using step_power (by decide : 0<1) a
  exact t

theorem slice_nonperiodic (hk : 0<k) (N p : Nat) (hp : 0<p) :
    ¬Tail (slice k) N p := by
  intro t
  let i := N+p+2
  have b : N+p+2<2^i := Nat.lt_two_pow_self
  have s := t (2^i-2) (by omega)
  rw [slice_iff hk,slice_iff hk,show 2^i-2+2=2^i by omega] at s
  obtain ⟨r,hr⟩ := s.mp ⟨i,rfl⟩
  have u : i<r := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp (by omega)
  have v : r<i+1 := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp
    (by rw [Nat.pow_succ]; omega)
  omega

end Linear132.Arithmetic
