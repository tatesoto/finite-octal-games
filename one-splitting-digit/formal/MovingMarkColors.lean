import MovingSignature
import MovingPhase

/-! Simultaneously solve every prescribed mark colour in Appendix A.2.
This sublist omits additional witness and partner requests from Appendix C. -/
namespace Moving.Addr
variable {n : Nat}

def Mark.ground : Mark → Int
  | .T _ | .B _ _ | .P | .S _ => 2
  | .K _ _ | .R _ => 3
  | .E0 _ | .O | .M | .Y _ | .L _ | .U _ | .UV | .RR => 1
  | _ => 0

theorem Mark.ground_range (z : Mark) : 0≤z.ground ∧ z.ground≤3 := by
  cases z <;> simp [Mark.ground]

theorem Mark.ground_parity (n : Nat) (z : Mark) : z.parity n=z.ground%2 := by
  cases z <;> try rfl
  all_goals rename_i b;cases b <;> rfl

theorem Mark.ground_phase (n : Nat) (z : Mark) (h : z.ground%2=1) :
    10000*(z.ground/2)<z.lowPhase n%20000 ∧ z.lowPhase n%20000<10000*(z.ground/2+1) := by
  cases z <;> simp only [Mark.ground] at h ⊢ <;> try contradiction
  case E0 e => cases e <;> exact of_decide_eq_true rfl
  case O => exact of_decide_eq_true rfl
  case M => exact of_decide_eq_true rfl
  case L e => cases e <;> exact of_decide_eq_true rfl
  case UV => exact of_decide_eq_true rfl
  case RR => exact of_decide_eq_true rfl
  case Y i =>
    change 0<Atom.phase n (.Y i)%20000 ∧ Atom.phase n (.Y i)%20000<10000
    rw [Atom.phase];split <;> decide
  case U i =>
    change 0<(Atom.phase n (.Y i)+9674+15000)%20000 ∧ (Atom.phase n (.Y i)+9674+15000)%20000<10000
    rw [Atom.phase];split <;> decide
  case K i j =>
    change 10000<(Atom.phase n (.X i)+9674+15000+(Atom.phase n (.X j)+9674+15000)+15000)%20000 ∧
      (Atom.phase n (.X i)+9674+15000+(Atom.phase n (.X j)+9674+15000)+15000)%20000<20000
    rw [Atom.phase,Atom.phase];split <;> split <;> decide
  case R j =>
    change 10000<(Atom.phase n (.Y (chosen n j))+9674+15000+(2710+9674+15000)+15000)%20000 ∧
      (Atom.phase n (.Y (chosen n j))+9674+15000+(2710+9674+15000)+15000)%20000<20000
    have e : chosen n j=n-3 ∨ chosen n j=n-1 := by cases j <;> simp [chosen]
    rw [Atom.phase,ite_eq_left e]
    decide

def asks (n : Nat) (v : List Int) (c : Int) := ∃ z : Mark,
    z.valid n ∧ coords n (z.recipe n)=v ∧ z.ground=c

theorem Mark.constant (z : Mark) : (regular z).ground=z.ground := by
  cases z <;> rfl

theorem mark_goals (h : 15≤n) : Goals (board n) (ell n) (asks n) where
  len := by
    rintro _ _ ⟨z,hz,rfl,_⟩
    exact (Term.coords_bound h (z.good h hz)).1
  small := by
    rintro _ _ ⟨z,hz,rfl,_⟩
    exact Nat.le_trans (Term.coords_bound h (z.good h hz)).2 (Nat.le_trans (z.small n) (by decide))
  nonzero := by
    rintro _ _ ⟨z,hz,rfl,_⟩ e
    have t := dot_of_null e (deck n (Atom.time n))
    rw [Term.dot_eval h (z.good h hz)] at t
    change z.time n=0 at t
    have := z.clock_bounds h hz
    omega
  range := by
    rintro _ _ ⟨z,_,_,rfl⟩
    exact z.ground_range
  sign := by
    rintro _ _ ⟨z,hz,rfl,rfl⟩
    change dot _ (deck n Atom.parity)%2=_
    rw [Term.dot_eval h (z.good h hz)]
    exact z.ground_parity n
  phase := by
    rintro _ _ ⟨z,hz,rfl,rfl⟩ hy
    change 10000*(z.ground/2)<dot _ (deck n (Atom.phase n))%20000 ∧
      dot _ (deck n (Atom.phase n))%20000<_
    rw [Term.dot_eval h (z.good h hz)]
    exact z.ground_phase n hy
  consistent := by
    rintro _ _ _ ⟨z,hz,rfl,rfl⟩ ⟨w,hw,e,rfl⟩
    rw [←z.constant,←w.constant,Mark.inject h w z hw hz e]

theorem all_marks (h : 15≤n) (z : Mark) (hz : z.valid n) :
    bg (ell n) (flips (board n) (ell n) (asks n)) (z.addr n)=z.ground := by
  have v : asks n (coords n (z.recipe n)) z.ground := ⟨z,hz,rfl,rfl⟩
  have g := (mark_goals h).solve v
  rw [Term.value_eq h (z.good h hz)] at g
  exact g

end Moving.Addr
