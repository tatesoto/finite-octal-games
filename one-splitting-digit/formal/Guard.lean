import Pulses
import Gates

/-! A simple numerical margin protects every physical translate of an even
long wire. This also covers early +2 anomalies against lowered targets. -/
namespace StopOctal.Short
open Gates

def Far (d : Nat) : Prop := 128 ≤ d%P ∧ d%P ≤ P-128

def Safe (d : Nat) : Prop := A ≤ d ∧ Far d ∧ Far (d-A) ∧ Far (d+A)

def Margin (r : Nat) : Prop := Far r ∧ Far (P+r-A) ∧ Far (r+A)

instance (d : Nat) : Decidable (Far d) := by unfold Far; infer_instance
instance (r : Nat) : Decidable (Margin r) := by unfold Margin; infer_instance

theorem safe_of_margin {d : Nat} (hbig : A≤d) (h : Margin (d%P)) :
    Safe d := by
  unfold Safe Margin Far P A at *
  omega

def inputResidue : Source → Nat
  | .ga => 64*955167+47
  | .gb => 64*171702+33
  | .gc => 64*1529975+19
  | .rx => 64*955167+35
  | .ry => 64*955167+27

def outputResidue : Target → Nat
  | .ga => 64*955167+47
  | .gb => 64*171702+33
  | .gc => 64*1529975+19
  | .gh => 64*955167+9

theorem margins (i : Source) (t : Target) :
    i.color ≠ t.color → Margin ((P+outputResidue t-inputResidue i)%P) := by
  cases i <;> cases t <;> decide

theorem wired {d : Nat} (i : Source) (t : Target) (he : i.color ≠ t.color)
    (hd : A≤d) (hr : d%P = (P+outputResidue t-inputResidue i)%P) :
    Safe d := safe_of_margin hd (by rw [hr]; exact margins i t he)

theorem far_difference {d n : Nat} (h : Far d) :
    background (n+d) ≠ background n ∧ background (n+d) ≠ background n + 2 := by
  unfold Far background H P at *
  omega

structure LowForm (g : Nat → Nat)  : Prop extends PulseLayout g where
  initial : ∀ n, n < 3*P → g n = startup n

theorem low_shape {g : Nat → Nat} (w : LowForm g) {n : Nat} (hl : g n<S) :
    g n=background n ∨ g n=background n+2 ∨
    ∃ y, n=y+A ∧ g n=background y := by
  by_cases hn : n<3*P
  · rw [w.initial n hn] at hl ⊢
    unfold startup at hl ⊢
    split
    · split
      · right; left; unfold background H at *; omega
      · exfalso; split at hl <;> omega
    · left; rfl
  by_cases he : g n=background n
  · exact .inl he
  obtain ⟨y,_,hy,hb,_⟩ := earlier_cause w.toPulseLayout (by omega : 2*P≤n) he hl
  exact .inr (.inr ⟨y,hy,hb⟩)

theorem low_parity {g : Nat → Nat} (w : LowForm g) {n : Nat} (hl : g n<S) :
    g n%2=n%2 := by
  rcases low_shape w hl with h | h | ⟨y,rfl,h⟩
  all_goals unfold background at h; try omega
  unfold A at *; omega

theorem late_shape {g : Nat → Nat} (w : LowForm g) {n : Nat}
    (hn : 3*P≤n) (hl : g n<S) :
    g n=background n ∨ ∃ y, n=y+A ∧ g n=background y := by
  by_cases he : g n=background n
  · exact .inl he
  obtain ⟨y,_,hy,hb,_⟩ := earlier_cause w.toPulseLayout (by omega : 2*P≤n) he hl
  exact .inr ⟨y,hy,hb⟩

theorem long_safe {g : Nat → Nat} (w : LowForm g) {n m d : Nat}
    (hn : 3*P ≤ n) (hl : g n < S)
    (he : n=m+d) (hd : d%2=1 ∨ Safe d) : g m ≠ g n := by
  intro e
  have hlm : g m < S := by rw [e]; exact hl
  rcases hd with hodd | ⟨hbig,h0,h1,h2⟩
  · have hp := low_parity w hl
    have hp' := low_parity w hlm
    omega
  rcases late_shape w hn hl with ht | ⟨y,hy,ht⟩
  · conv at ht => rhs; rw [he]
    rcases low_shape w hlm with hu | hu | ⟨x,hx,hu⟩
    · exact (far_difference (n:=m) h0).1 (ht.symm.trans (e.symm.trans hu))
    · exact (far_difference (n:=m) h0).2 (ht.symm.trans (e.symm.trans hu))
    · conv at ht => rhs; rw [show m+d=x+(d+A) by omega]
      exact (far_difference (n:=x) h2).1 (ht.symm.trans (e.symm.trans hu))
  · rcases low_shape w hlm with hu | hu | ⟨x,hx,hu⟩
    · rw [show y=m+(d-A) by omega] at ht
      exact (far_difference (n:=m) h1).1 (ht.symm.trans (e.symm.trans hu))
    · rw [show y=m+(d-A) by omega] at ht
      exact (far_difference (n:=m) h1).2 (ht.symm.trans (e.symm.trans hu))
    · rw [show y=x+d by omega] at ht
      exact (far_difference (n:=x) h0).1 (ht.symm.trans (e.symm.trans hu))

end StopOctal.Short
