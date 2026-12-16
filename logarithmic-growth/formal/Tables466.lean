import Prefix466

/-! Small integer identities. A table offset t in this development
    is 13 more than the signed offset used in the paper. -/
namespace Small466
open StopOctal
set_option maxHeartbeats 4000000
set_option maxRecDepth 30000

def C (j : Nat) : Nat := 672 * 2^j
def V : List Nat := [0,1,2,5,6,9,13]
def f (t : Nat) : Nat := if t=13 then 2 else if t ∈ [1,6,9] then 1 else 0
def pairA : List Nat := [32,215]
def pairB : List Nat := [96,225]

theorem Ubd : ∀ i ∈ U, 233 ≤ i ∧ i ≤ 401 ∧ u i < 4 := by decide +kernel
theorem Vbd : ∀ i ∈ V, i ≤ 13 ∧ f i < 4 := by decide +kernel
theorem Dbd : ∀ d ∈ shift, d ≤ 4 ∧ d%2=0 := by decide +kernel
theorem Obd : ∀ h ∈ one, 0<h ∧ h ≤ 96 := by decide +kernel
theorem CAbd : ∀ h ∈ pairA, 0<h ∧ h ≤ 225 := by decide +kernel
theorem CBbd : ∀ h ∈ pairB, 0<h ∧ h ≤ 225 := by decide +kernel
theorem gapV : ∀ h ∈ pairA, ∀ l ∈ pairB, ∀ i ∈ V, ∀ j ∈ V,
    i+h≠j+l := by decide +kernel
theorem gapU : ∀ h ∈ pairA, ∀ l ∈ pairB, ∀ i ∈ U, ∀ j ∈ U,
    i+h=j+l → i+h<425 := by decide +kernel

theorem Bcongr {n m : Nat} (e : n%64=m%64) : B n = B m := by
  unfold B; congr 1; omega
theorem Bmod (n : Nat) : B n = B (n%64) := Bcongr (by omega)
theorem Bbd (m : Nat) : B m < 4 ∧ B m%2 = (m+1)%2 := by
  have t : ∀ r ∈ List.range 64, B r < 4 ∧ B r%2=(r+1)%2 := by decide +kernel
  have e := t (m%64) (List.mem_range.mpr (by omega))
  rw [Bmod m]
  omega
theorem lowbd (m : Nat) : low m < 4 ∧ low m%2 = (m+1)%2 := by
  have := Bbd m
  unfold low; split <;> omega
theorem low_eq {m : Nat} (h : 209 < m) : low m = B m :=
  ite_eq_right (by omega : ¬(m=201 ∨ m=205 ∨ m=209))

theorem avoidTable : ∀ r ∈ List.range 64, ∀ h ∈ one,
    B (r+256-h) ≠ B r := by decide +kernel
/-- A unary option or a split using an auxiliary heap in the low prefix. -/
abbrev donor (r z h : Nat) : Prop :=
  (h ∈ one ∧ B (r+256-h)=z) ∨
  ∃ d ∈ shift, 200 ≤ h-d ∧ h-d ≤ 225 ∧ (B (r+256-h) ^^^ low (h-d))=z

theorem earlyOnly : ∀ i ∈ U, ∀ j ∈ U, ∀ d ∈ shift,
    (u i ^^^ u j) = B (i+j+d) → ∃ t ∈ V, i+j+d+13=672+t := by decide +kernel
theorem wholeOnly : ∀ n ∈ allOut, 225<n → ∃ t ∈ V, n+199+13=672+t := by decide +kernel
theorem earlyHit : ∀ t ∈ V,
    (672+t-212 ∈ allOut ∧ B (672+t-13)=0) ∨
    ∃ i ∈ U, ∃ j ∈ U, ∃ d ∈ shift, i+j+d+13=672+t ∧ (u i ^^^ u j) = B (i+j+d) :=
  by decide +kernel
theorem nextOnly : ∀ i ∈ V, ∀ j ∈ V, ∀ d ∈ shift,
    (f i ^^^ f j) = B (i+j+d+38) → ∃ t ∈ V, i+j+d=13+t := by decide +kernel
theorem nextHit : ∀ t ∈ V, ∃ i ∈ V, ∃ j ∈ V, ∃ d ∈ shift,
    i+j+d=13+t ∧ (f i ^^^ f j)=B (i+j+d+38) := by decide +kernel

theorem coverU : ∀ r ∈ [0,32], ∀ t ∈ V, ∀ z ∈ List.range 4,
    ∃ i ∈ U, ∃ d ∈ shift, 672+t-13-i-d ∉ U ∧ (u i ^^^ B (704+r+t-13-i-d))=z :=
  by decide +kernel
theorem coverV : ∀ r ∈ [0,32], ∀ t ∈ V, ∀ z ∈ List.range 4,
    ∃ i ∈ V, ∃ d ∈ shift, (∀ j ∈ V, t+13 ≠ i+d+j) ∧ (f i ^^^ B (t+64+r-i-d))=z :=
  by decide +kernel
theorem localTable : ∀ t ∈ V, (∀ h ∈ one, ∀ i ∈ V, i+h=t → f i≠f t) ∧
    (∀ z ∈ List.range (f t), ∃ h ∈ one, ∃ i ∈ V, i+h=t ∧ f i=z) := by decide +kernel

theorem xhi (x y : Nat) : (x ^^^ y)/4 = x/4 ^^^ y/4 := by
  rw [show 4=2*2 by rfl,←Nat.div_div_eq_div_mul,←Nat.div_div_eq_div_mul,
      ←Nat.div_div_eq_div_mul,Nat.xor_div_two,Nat.xor_div_two]
theorem xlo (x y : Nat) : (x ^^^ y)%4 = x%4 ^^^ y%4 := Nat.xor_mod_two_pow (n:=2)
theorem xpar (x y : Nat) : (x ^^^ y)%2 = x%2 ^^^ y%2 := Nat.xor_mod_two_pow (n:=1)
theorem xzero {x y : Nat} (h : x ^^^ y = 0) : x=y := by
  have := congrArg (fun n => n ^^^ y) h
  simpa only [Nat.xor_assoc,Nat.xor_self,Nat.zero_xor,Nat.xor_zero] using this
theorem xeq {x y k i j : Nat} (hx : x=4*k+i) (hy : y=4*k+j) (hi : i<4) (hj : j<4) :
    x ^^^ y = i ^^^ j := by
  have t := xhi x y
  have u := xlo x y
  rw [show x/4=k by omega,show y/4=k by omega,Nat.xor_self] at t
  rw [show x%4=i by omega,show y%4=j by omega] at u
  omega

theorem xmix {x y k i : Nat} (hx : x=4*k+i) (hi : i<4) (hy : y<4) :
    x ^^^ y = 4*k+(i ^^^ y) := by
  have t := xhi x y
  have u := xlo x y
  rw [show x/4=k by omega,show y/4=0 by omega,Nat.xor_zero] at t
  rw [show x%4=i by omega,show y%4=y by omega] at u
  omega

end Small466
