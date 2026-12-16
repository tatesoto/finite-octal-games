import MovingLandmark
import MovingInert
import MovingPaint

/-! The terminal 4/5/6/7 invariance uses just parity of *formal*
expressions: assigning one to every atom makes each mark odd,
but a mark plus the split has even value. This is separate from
parity of physical heap sizes. -/
namespace Moving.AddressBook
open StopOctal Moving.Addr
variable {n j s : Nat} {z w : Mark}

theorem charge (n : Nat) (z : Mark) : (z.recipe n).eval (fun _ => 1)%2=1 := by
  cases z <;> try rfl
  all_goals rename_i b;cases b <;> rfl

theorem shift_disjoint (h : 15≤n) (hz : z.valid n) (hw : w.valid n) :
    (z.addr n-w.addr n)%R (ell n) ≠ Addr.split n%R (ell n) := by
  intro e
  have h₁ : (z.recipe n-w.recipe n).valid n := ⟨z.good h hz,w.good h hw⟩
  have h₂ : Term.valid n (.point .split) := trivial
  have hs : (z.recipe n-w.recipe n).size≤31 := by
    change (z.recipe n).size+(w.recipe n).size≤31
    have := z.small n;have := w.small n;omega
  have c := (Term.column h h₁ h₂ hs (of_decide_eq_true rfl)).mp e
  have eq := Term.same_eval h h₁ h₂ c (fun _ => 1)
  change (z.recipe n).eval (fun _ => 1)-(w.recipe n).eval (fun _ => 1)=1 at eq
  have := charge n z;have := charge n w
  omega

def marked (n j : Nat) := ∃ z : Mark, z.valid n ∧ j=loc n z%radix n

theorem no_shift (h : 15≤n) (m : marked n j) :
    ¬marked n ((j+move n)%radix n) := by
  obtain ⟨w,hw,rfl⟩ := m
  rintro ⟨z,hz,e⟩
  rw [Nat.mod_add_mod] at e
  have a := congrArg (fun r : Nat => (r:Int)) e
  change (↑((loc n w+move n)%radix n):Int) = ↑(loc n z%radix n) at a
  rw [Int.natCast_emod,Int.natCast_emod,Int.natCast_add,loc_ok h hw,loc_ok h hz,radix_eq,
      split_eq] at a
  apply shift_disjoint h hz hw
  rw [Int.sub_emod,←a,←Int.sub_emod,show w.addr n+Addr.split n-w.addr n=Addr.split n by omega]

def close_columns (n : Nat) (f : Nat → Nat) :=
  ∀ x, 4≤f x → marked n (x%radix n)

theorem appended_odd (n s : Nat) : (move n+s*span n)%2=1 := by
  have h : span n%2=0 := by rw [span,Nat.mul_mod,even];simp
  rw [Nat.add_mod,Nat.mul_mod s,h,(move_range n).2.2]
  simp

def isolate {f : Nat → Nat} (h : 15≤n) (s : Nat)
    (p : ∀ x, f x<4 → f x%2=x%2) (m : close_columns n f) :
    Inert.Isolated f (move n+s*span n) where
  R := radix n
  d := move n
  H := marked n
  odd := appended_odd n s
  phase := by rw [span,←Nat.mul_assoc s,Nat.add_mul_mod_self_right]
  parity := p
  marked := m
  apart _ := no_shift h

end Moving.AddressBook
