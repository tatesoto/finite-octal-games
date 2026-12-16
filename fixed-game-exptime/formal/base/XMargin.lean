import Std.Tactic

/-! Uniform time margin with a prescribed exact two-adic valuation.
No real logs or per-input choice of the stride are used. -/
namespace FixedOctal.ClockMargin

def exactTwo (e c : Nat) : Prop := 2^e∣c ∧ ¬2^(e+1)∣c

theorem edge (n : Nat) : n+1≤2^n := by
  induction n with
  | zero => decide
  | succ n h => rw [Nat.two_pow_succ];omega

theorem sq (s : Nat) (h : 4≤s) : s*s≤2^s := by
  induction s with
  | zero => omega
  | succ s ih =>
    by_cases e : s=3
    · subst s;decide
    have hs : 4≤s := by omega
    have g := ih hs
    have z := Nat.mul_le_mul_right s (show 3≤s by omega)
    rw [Nat.succ_mul,Nat.mul_succ,Nat.two_pow_succ]
    omega

theorem exact_choice {e s : Nat} (hs : e<s) : exactTwo e (2^s+2^e) := by
  let r := s-e-1
  have h : s=e+(r+1) := by dsimp [r];omega
  rw [h,Nat.pow_add,←Nat.mul_add_one]
  refine ⟨⟨_,rfl⟩,?_⟩
  rintro ⟨a,ha⟩
  rw [Nat.pow_succ 2 e,Nat.mul_assoc] at ha
  have hp : 0<2^e := Nat.pow_pos (by decide)
  have u := Nat.eq_of_mul_eq_mul_left hp ha
  rw [Nat.two_pow_succ] at u
  omega

theorem one_bound (A b d s m : Nat) (hs : A+4*b+d+8≤s) :
    A*( (2^s+2^s)*(m+3)+2^(d*(m+1)))^b ≤ 2^(s*s*(m+1)) := by
  let p := s+4+d
  let c := 2^s+2^s
  have h₁ : c*(m+3)≤2^(s+1+(m+2)) := by
    rw [Nat.pow_add,Nat.two_pow_succ]
    exact Nat.mul_le_mul_left c (edge (m+2))
  let a₁ := s+1+(m+2)
  let a₂ := d*(m+1)
  have z : c*(m+3)+2^a₂≤2^(a₁+a₂+1) := by
    have pp := Nat.pow_pos (a:=2) (n:=a₁) (by decide)
    have qq := Nat.pow_pos (a:=2) (n:=a₂) (by decide)
    have h₂ := Nat.le_mul_of_pos_right (2^a₁) qq
    have h₃ := Nat.le_mul_of_pos_left (2^a₂) pp
    rw [Nat.pow_succ,Nat.pow_add]
    change c*(m+3)≤2^a₁ at h₁
    omega
  have W : a₁+a₂+1≤p*(m+1) := by
    have h₄ := Nat.mul_le_mul_right m (show d+1≤p by dsimp [p];omega)
    dsimp [a₁,a₂,p] at *
    rw [Nat.add_mul _ _ m,Nat.one_mul] at h₄
    rw [Nat.mul_add d,Nat.mul_one,Nat.mul_add _ m,Nat.mul_one]
    omega
  have z' : c*(m+3)+2^a₂≤2^(p*(m+1)) :=
    Nat.le_trans z (Nat.pow_le_pow_right (by decide) W)
  have A0 : A≤2^A := Nat.le_trans (Nat.le_succ A) (edge A)
  have v : A*(c*(m+3)+2^a₂)^b≤2^(A+(p*(m+1))*b) := by
    have e : 2^(A+p*(m+1)*b)=2^A*(2^(p*(m+1)))^b := by
      rw [Nat.pow_add,Nat.pow_mul 2 (p*(m+1)) b]
    rw [e]
    exact Nat.mul_le_mul A0 (Nat.pow_le_pow_left z' _)
  have t₁ : b*p≤(2*b)*s := by
    have pp : p≤2*s := by dsimp [p];omega
    have hq := Nat.mul_le_mul_left b pp
    simpa [Nat.mul_assoc,Nat.mul_left_comm] using hq
  have t₂ : A+b*p≤s*s := by
    have hq := Nat.mul_le_mul_right s (show 2*b+1≤s by omega)
    rw [Nat.add_mul,Nat.one_mul] at hq
    omega
  have t₃ := Nat.mul_le_mul_right (m+1) t₂
  have t₄ := Nat.le_mul_of_pos_right A (by omega : 0<m+1)
  rw [Nat.add_mul] at t₃
  have hfinal : A+p*(m+1)*b≤s*s*(m+1) := by
    rw [show p*(m+1)*b=b*p*(m+1) by ac_rfl]
    omega
  exact Nat.le_trans v (Nat.pow_le_pow_right (by decide) hfinal)

theorem uniform_clock (A b d e lower : Nat) :
    ∃ c,lower≤c ∧ 3≤c ∧ exactTwo e c ∧
      ∀ m,A*(c*(m+3)+2^(d*(m+1)))^b<2^(c*(m+2)) := by
  let s := A+4*b+d+e+lower+8
  let c := 2^s+2^e
  have hs : A+4*b+d+8≤s := by dsimp [s];omega
  have he : e<s := by dsimp [s];omega
  have pp := edge s
  have cf : 2^s≤c := Nat.le_add_right _ _
  have q : lower≤c ∧ 3≤c :=
    ⟨Nat.le_trans (by dsimp [s];omega) (Nat.le_trans pp cf),
     Nat.le_trans (by dsimp [s];omega) (Nat.le_trans pp cf)⟩
  refine ⟨c,q.1,q.2,exact_choice he,?_⟩
  intro m
  have cb : c≤2^s+2^s := Nat.add_le_add_left (Nat.pow_le_pow_right (by decide) (by omega : e≤s)) _
  have hl : A*(c*(m+3)+2^(d*(m+1)))^b≤A*((2^s+2^s)*(m+3)+2^(d*(m+1)))^b :=
    Nat.mul_le_mul_left A (Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.mul_le_mul_right _ cb) _) _)
  have sq' := sq s (by omega)
  have cp : s*s≤c := Nat.le_trans sq' (Nat.le_add_right _ _)
  have a := Nat.mul_le_mul_right (m+1) cp
  have b' := Nat.mul_lt_mul_of_pos_left (show m+1<m+2 by omega) (show 0<c by omega)
  exact Nat.lt_of_le_of_lt (Nat.le_trans hl (one_bound A b d s m hs))
    (Nat.pow_lt_pow_right (by decide) (Nat.lt_of_le_of_lt a b'))


theorem stride_clock (A b d e Z J q L : Nat) :
    ∃ c,L≤c ∧ 3≤c ∧ exactTwo e c ∧
      Z<2^(6*c) ∧ 65*J<2^(6*c) ∧ q≤6*c ∧
      ∀ m,A*(c*(m+3)+2^(d*(m+1)))^b<2^(c*(m+2)) := by
  obtain ⟨c,p,r,t,g⟩ := uniform_clock A b d e (L+Z+65*J+q)
  have h := edge (6*c)
  exact ⟨c,by omega,r,t,by omega,by omega,by omega,g⟩

end FixedOctal.ClockMargin
