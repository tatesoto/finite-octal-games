import Outcome

/-! Analytic normal-start certificate for the actual short-removal rules.
There are no simulation cutoffs or affine-interval data in the proof.
All amounts use the constants of the standalone stopping construction. -/
namespace StopOctal.Short

def Take (n : Nat) : Prop :=
  n=1 ∨ (n%64=0 ∧ 1 ≤ n/64 ∧ n/64 < H) ∨ (n%64=60 ∧ n/64 ≤ H)

/-- d=64*t+u. The two missing central even shifts are intentional.
Using bounds on d itself also handles the negative offsets. -/
def Shift (d : Nat) : Prop :=
  ((d%64=1 ∨ d%64=3) ∧ d<P) ∨
  (d%64=0 ∧ 64 ≤ d ∧ d<P ∧ d ≠ P-A) ∨
  (d%64=2 ∧ 130 ≤ d ∧ d ≤ P-126 ∧ d ≠ A+2 ∧ d ≠ P-A+2) ∨
  d=P-A-8 ∨ d=P-A-10 ∨ d=68 ∨ d=P-66 ∨ d=A+8 ∨ d=P-A+8

instance (n : Nat) : Decidable (Take n) := by unfold Take; infer_instance
instance (d : Nat) : Decidable (Shift d) := by unfold Shift; infer_instance

theorem shift_bounds {d : Nat} (h : Shift d) : 0 < d ∧ d < P := by
  unfold Shift P A at *
  omega

theorem take_positive {n : Nat} (h : Take n) : 0 < n ∧ n ≤ P+60 := by
  unfold Take H P at *
  omega

theorem take_not_zero {n : Nat} (h : Take n) : startup n ≠ 0 := by
  intro hh
  have := (startup_zero n).mp hh
  unfold Loss Take H P at *
  omega

theorem shift_odd_or_forward {n m : Nat} (hm : m < n) (hs : Shift (n-m)) :
    n%2 ≠ m%2 ∨ (m/64 < n/64 ∧ n/64 < m/64+H) := by
  unfold Shift H P A at *
  omega

theorem shift_c60 {n m : Nat} (_hm : m < n) (hs : Shift (n-m))
    (hm60 : m%64=60) (he : n%2=m%2) (hq : n/64=m/64+1) :
    n%64=60 := by
  unfold Shift P A at *
  omega

theorem avoid {n m : Nat} (hm : m < n) (hs : Shift (n-m)) :
    startup m ≠ startup n := by
  have h := shift_odd_or_forward hm hs
  have hc := shift_c60 hm hs
  unfold startup background
  repeat' split
  all_goals simp only [H,S] at *
  all_goals omega

end StopOctal.Short
