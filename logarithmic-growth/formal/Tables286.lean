import Prefix286

/-! Small integer identities. A table offset t in this development
    is 17 more than the signed offset used in the paper. -/
namespace Small286
open StopOctal
set_option maxHeartbeats 4000000
set_option maxRecDepth 30000

def V : List Nat := [0,5,6,9,10,13]
def f (t : Nat) : Nat := if t ∈ [6,10,13] then 1 else 0
def pairA : List Nat := [20,117]
def pairB : List Nat := [60,119]

theorem Ubd : ∀ i ∈ U, 135 ≤ i ∧ i ≤ 239 ∧ u i < 4 := by decide +kernel
theorem Vbd : ∀ i ∈ V, i ≤ 13 ∧ f i < 4 := by decide +kernel
theorem Dbd : ∀ d ∈ shift, d ≤ 8 ∧ d%2=0 := by decide +kernel
theorem Obd : ∀ h ∈ one, 0<h ∧ h ≤ 60 := by decide +kernel
theorem CAbd : ∀ h ∈ pairA, 0<h ∧ h ≤ 119 := by decide +kernel
theorem CBbd : ∀ h ∈ pairB, 0<h ∧ h ≤ 119 := by decide +kernel
theorem gapV : ∀ h ∈ pairA, ∀ l ∈ pairB, ∀ i ∈ V, ∀ j ∈ V,
    i+h ≠ j+l := by decide +kernel
theorem gapU : ∀ h ∈ pairA, ∀ l ∈ pairB, ∀ i ∈ U, ∀ j ∈ U,
    i+h=j+l → i+h < 240 := by decide +kernel

theorem Bcongr {n m : Nat} (e : n%40=m%40) : B n = B m := by
  unfold B; congr 1; omega
theorem Bmod (n : Nat) : B n = B (n%40) := Bcongr (by omega)
theorem Bbd (m : Nat) : B m < 4 ∧ B m%2 = (m+1)%2 := by
  have t : ∀ r ∈ List.range 40, B r < 4 ∧ B r%2=(r+1)%2 := by decide +kernel
  have e := t (m%40) (List.mem_range.mpr (by omega))
  rw [Bmod m]
  omega
theorem lowbd (m : Nat) : low m < 4 ∧ low m%2 = (m+1)%2 := by
  have := Bbd m
  unfold low; split <;> omega
theorem low_eq {m : Nat} (h : 119 < m) : low m = B m :=
  ite_eq_right (by omega : ¬(m=115 ∨ m=119))

theorem avoidTable : ∀ r ∈ List.range 40, ∀ h ∈ one,
    B (r+120-h) ≠ B r := by decide +kernel

/-- A donor is either a direct subtraction (20 or 60) or a common long
    remainder (lag 117 or 119) with an auxiliary heap in the low prefix. -/
abbrev donor (r z h : Nat) : Prop :=
  (h ∈ one ∧ B (r+120-h)=z) ∨
  ∃ d ∈ shift, 108 ≤ h-d ∧ h-d ≤ 119 ∧ (B (r+120-h) ^^^ low (h-d))=z

theorem backupTable : ∀ r ∈ List.range 40, ∀ z ∈ List.range 4, z≠B r →
    (∃ h ∈ pairA, donor r z h) ∧ (∃ l ∈ pairB, donor r z l) := by decide +kernel

theorem earlyOnly : ∀ i ∈ U, ∀ j ∈ U, ∀ d ∈ shift,
    (u i ^^^ u j) = B (i+j+d) → ∃ t ∈ V, i+j+d+17=400+t := by decide +kernel
theorem wholeOnly : ∀ n ∈ allOut, 132<n → ∃ t ∈ V, n+107+17=400+t := by decide +kernel
theorem earlyHit : ∀ t ∈ V,
    (400+t-124 ∈ allOut ∧ B (400+t-17)=0) ∨
    ∃ i ∈ U, ∃ j ∈ U, ∃ d ∈ shift, i+j+d+17=400+t ∧ (u i ^^^ u j) = B (i+j+d) :=
  by decide +kernel
theorem nextOnly : ∀ i ∈ V, ∀ j ∈ V, ∀ d ∈ shift,
    (f i ^^^ f j) = B (i+j+d+46) → ∃ t ∈ V, i+j+d=17+t := by decide +kernel
theorem nextHit : ∀ t ∈ V, ∃ i ∈ V, ∃ j ∈ V, ∃ d ∈ shift,
    i+j+d=17+t ∧ (f i ^^^ f j)=B (i+j+d+46) := by decide +kernel

theorem coverU : ∀ t ∈ V, ∀ z ∈ List.range 4,
    ∃ i ∈ U, ∃ d ∈ shift, 400+t-17-i-d ∉ U ∧ (u i ^^^ B (400+t-17-i-d))=z :=
  by decide +kernel
theorem coverV : ∀ t ∈ V, ∀ z ∈ List.range 4,
    ∃ i ∈ V, ∃ d ∈ shift, (∀ j ∈ V, t+17 ≠ i+d+j) ∧ (f i ^^^ B (t+40-i-d))=z :=
  by decide +kernel
theorem localTable : ∀ t ∈ V, (∀ h ∈ one, ∀ i ∈ V, i+h=t → f i≠f t) ∧
    (∀ z ∈ List.range (f t), ∃ h ∈ one, ∃ i ∈ V, i+h=t ∧ f i=z) := by decide +kernel

end Small286
