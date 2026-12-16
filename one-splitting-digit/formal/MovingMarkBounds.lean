import MovingLayout

/-! Appendix A: positions, times, and small residues of all valid marks. -/
namespace Moving.Addr
open Moving.Catalogue
variable {n m i j : Nat} {x y : Term} {z : Mark} {f : Atom → Int}

theorem Term.add_ok : (x+y).valid n ↔ x.valid n ∧ y.valid n := Iff.rfl
theorem Term.sub_ok : (x-y).valid n ↔ x.valid n ∧ y.valid n := Iff.rfl
theorem Term.add_val : (x+y).eval f = x.eval f + y.eval f := rfl
theorem Term.sub_val : (x-y).eval f = x.eval f - y.eval f := rfl

theorem Mark.good (hn : 15≤n) (z : Mark) (hz : z.valid n) :
    (z.recipe n).valid n := by
  have cb : ∀ b, Branch.valid n b → b.atom.valid n := by
    intro b hb
    cases b with
    | origin => trivial
    | gate i => exact hb
  have ck : ∀ j, chosen n j < n ∧ chosen n j ≠ 1 := by
    intro j; unfold chosen;split <;> omega
  cases z <;> simp only [Mark.valid] at hz
  all_goals simp only [Mark.recipe,Kij,P1,tap,onD,gain,raiseT,precursor,third,
      Term.add_ok,Term.sub_ok,Term.valid,Atom.valid,and_true]
  all_goals first
    | exact hz
    | trivial
    | exact cb _ hz
    | exact ck _
    | exact (ck _).1
    | unfold Primary Auxiliary at hz; omega
    | omega

theorem Mark.par (hn : 15≤n) (z : Mark) (hz : z.valid n) : z.addr n % 2=z.parity n :=
  Term.parity_eq hn (z.good hn hz)

theorem Mark.close (hn : 15≤n) (z : Mark) (hz : z.valid n) :
    -C (ell n) < 10000*(z.addr n-z.time n*Moving.Addr.T (ell n)) ∧
    10000*(z.addr n-z.time n*Moving.Addr.T (ell n)) < C (ell n) := by
  have hv := z.good hn hz
  obtain ⟨hℓ,hw⟩ := Term.coords_bound hn hv
  have hsize := z.small n
  have h := (board n).nominal (v:=coords n (z.recipe n)) (by omega)
  dsimp only at h
  rw [Term.value_eq hn hv,hℓ,show (board n).time=deck n (Atom.time n) from rfl,
     Term.dot_eval hn hv] at h
  exact h

theorem x_times (hn : 15≤n) (hi : i<n) :
    5000≤Atom.time n (.X i) ∧ Atom.time n (.X i)≤10000*(n:Int)+45000 ∧
    (i=n-3 ∨ i=n-1 ∨ Atom.time n (.X i)≤10000*(n:Int)+14000) := by
  simp only [Atom.time,picker]
  split <;> try omega

theorem y_times (hn : 15≤n) (hi : i<n) :
    20000≤Atom.time n (.Y i) ∧ Atom.time n (.Y i)≤10000*(n:Int)+42000 := by
  simp only [Atom.time,picker]
  split <;> try omega

theorem xy_times (hn : 15≤n) (hf : Primary n i ∧ Auxiliary n j) :
    10000≤Atom.time n (.X i)+Atom.time n (.X j) ∧
     Atom.time n (.X i)+Atom.time n (.X j)≤20000*(n:Int)+59000 := by
  unfold Primary Auxiliary at hf
  have hx := x_times (i:=i) hn (by omega)
  have hy := x_times (i:=j) hn (by omega)
  omega

theorem branch_times (hn : 15≤n) (b : Branch) (hb : b.valid n) :
    10000≤Atom.time n b.atom ∧ Atom.time n b.atom≤10000*(n:Int)+42000 := by
  cases b with
  | origin => change (10000:Int)≤10000 ∧ 10000≤_;omega
  | gate i =>
    have h := y_times (i:=i) hn hb.1
    change 10000≤Atom.time n (.Y i) ∧ Atom.time n (.Y i)≤_
    omega

set_option maxHeartbeats 1200000 in
theorem Mark.clock_bounds (hn : 15≤n) (z : Mark) (hz : z.valid n) :
    500 ≤ z.time n ∧ z.time n ≤ 20000*(n:Int)+90000 ∧
      (z.time n=500 → z=.Q ∨ z=.N) := by
  cases z
  case E0 e => cases e <;> simp [Mark.time,Mark.recipe,Term.eval,Atom.time] <;> omega
  case O => rw [show Mark.O.time n = 10000 from rfl]; simp <;> omega
  case W => rw [show Mark.W.time n = 10000 from rfl]; simp <;> omega
  case Q => rw [show Mark.Q.time n = 500 from rfl]; simp <;> omega
  case N => rw [show Mark.N.time n = 500 from rfl]; simp <;> omega
  case M => rw [show Mark.M.time n = 1100 from rfl]; simp <;> omega
  case J => rw [show Mark.J.time n = 2000 from rfl]; simp <;> omega
  case I => rw [show Mark.I.time n = 2100 from rfl]; simp <;> omega
  case X i =>
    have hh := x_times (i:=i) hn hz
    rw [show (Mark.X i).time n = Atom.time n (.X i) from rfl]
    simp only [reduceCtorEq,or_self];omega
  case Y i =>
    have hh := y_times (i:=i) hn hz.1
    rw [show (Mark.Y i).time n = Atom.time n (.Y i) from rfl]
    simp only [reduceCtorEq,or_self];omega
  case L e => cases e <;> simp [Mark.time,Mark.recipe,Term.sub_val,Term.eval,Atom.time] <;> omega
  case pM => rw [show Mark.pM.time n = 590 from rfl]; simp <;> omega
  case pL e => cases e <;> simp [Mark.time,Mark.recipe,Term.sub_val,Term.eval,Atom.time] <;> omega
  case pJ => rw [show Mark.pJ.time n = 600 from rfl]; simp <;> omega
  case pI => rw [show Mark.pI.time n = 700 from rfl]; simp <;> omega
  case pX i =>
    have hh := x_times (i:=i) hn hz
    rw [show (Mark.pX i).time n = Atom.time n (.X i)-2500+1100 from rfl]
    simp only [reduceCtorEq,or_self];omega
  case phase b =>
    have hh := branch_times hn b hz
    rw [show (Mark.phase b).time n = Atom.time n b.atom-500-10 from rfl]
    simp only [reduceCtorEq,or_self];omega
  case phase2 b =>
    have hh := branch_times hn b hz
    rw [show (Mark.phase2 b).time n = Atom.time n b.atom-500-10-2500+1100 from rfl]
    simp only [reduceCtorEq,or_self];omega
  case pPhase2 b =>
    have hh := branch_times hn b hz
    rw [show (Mark.pPhase2 b).time n = Atom.time n b.atom-500-10-2500+1100-2500+1100 from rfl]
    simp only [reduceCtorEq,or_self];omega
  case pW => rw [show Mark.pW.time n = 8100 from rfl]; simp <;> omega
  case WW => rw [show Mark.WW.time n = 11400 from rfl]; simp <;> omega
  case A => rw [show Mark.A.time n = 13300 from rfl]; simp <;> omega
  case E => rw [show Mark.E.time n = 11400 from rfl]; simp <;> omega
  case P => rw [show Mark.P.time n = 23310 from rfl]; simp <;> omega
  case U i =>
    have hh := y_times (i:=i) hn hz.1
    rw [show (Mark.U i).time n = Atom.time n (.Y i)+2500+10 from rfl]
    simp only [reduceCtorEq,or_self];omega
  case T i =>
    have hh := x_times (i:=i) hn hz.1
    rw [show (Mark.T i).time n = Atom.time n (.X i)+2500+10 from rfl]
    simp only [reduceCtorEq,or_self];omega
  case UV => rw [show Mark.UV.time n = 5510 from rfl]; simp <;> omega
  case RR => rw [show Mark.RR.time n = 5010 from rfl]; simp <;> omega
  case Z =>
    have hh := y_times (i:=0) hn (by omega)
    rw [show (Mark.Z).time n = Atom.time n (.Y 0)+2000+10 from rfl]
    simp only [reduceCtorEq,or_self];omega
  case K i j =>
    have hh := xy_times (i:=i) (j:=j) hn hz
    rw [show (Mark.K i j).time n = Atom.time n (.X i)+2500+10 + (Atom.time n (.X j)+2500+10)+10 from rfl]
    simp only [reduceCtorEq,or_self];omega
  case B i j =>
    have hh := xy_times (i:=i) (j:=j) hn hz
    rw [show (Mark.B i j).time n = Atom.time n (.X i)+2500+10 + (Atom.time n (.X j)+2500+10)+10+23310+10 from rfl]
    simp only [reduceCtorEq,or_self];omega
  case S j =>
    have hh := x_times (i:=chosen n j) hn (by unfold chosen;split <;> omega)
    rw [show (Mark.S j).time n = Atom.time n (.X (chosen n j))+2500+10+2500+10 from rfl]
    simp only [reduceCtorEq,or_self];omega
  case R j =>
    have hh := y_times (i:=chosen n j) hn (by unfold chosen;split <;> omega)
    rw [show (Mark.R j).time n = Atom.time n (.Y (chosen n j))+2500+10+5510+10 from rfl]
    simp only [reduceCtorEq,or_self];omega

theorem Mark.range (hn : 15≤n) (z : Mark) (hz : z.valid n) :
    3*C (ell n) < z.addr n ∧ z.addr n < (1000+200*(n:Int))*C (ell n) := by
  have hclose := z.close hn hz
  have hp := (pos (ell n)).2.2.2.2.1
  obtain ⟨a,b,_⟩ := z.clock_bounds hn hz
  have h₀ := Int.mul_le_mul_of_nonneg_right a (Int.le_of_lt hp)
  have h₁ := Int.mul_le_mul_of_nonneg_right b (Int.le_of_lt hp)
  unfold C at hclose ⊢
  rw [Int.add_mul,Int.mul_assoc (200:Int),←Int.mul_assoc (n:Int) 100,
      Int.mul_comm (n:Int) 100,Int.mul_assoc 100 (n:Int)]
  rw [Int.add_mul,Int.mul_assoc 20000] at h₁
  omega

theorem dot_of_null (hx : ∀ x∈v, x=0) (w : List Int) : dot v w=0 := by
  induction v generalizing w with
  | nil => rfl
  | cons x v ih =>
    cases w with
    | nil => rfl
    | cons a w =>
      rw [dot,hx _ List.mem_cons_self,ih (fun y hy => hx y (.tail _ hy))]
      simp

theorem Mark.reserve (hn : 15≤n) (z : Mark) (hz : z.valid n) (i : Int)
    (hi : -4≤i) (hj : i≤4) :
    z.addr n % Moving.Addr.R (ell n) ≠ i % Moving.Addr.R (ell n) := by
  have hv := z.good hn hz
  obtain ⟨hℓ,hw⟩ := Term.coords_bound hn hv
  have hsize := z.small n
  have h : ¬ ∀ a∈coords n (z.recipe n),a=0 := by
    intro e
    have ht := dot_of_null e (deck n (Atom.time n))
    rw [Term.dot_eval hn hv] at ht
    change z.time n=0 at ht
    have := z.clock_bounds hn hz
    omega
  have t := (board n).avoid_reserved (v:=coords n (z.recipe n)) (by omega) h i hi hj
  rw [Term.value_eq hn hv,hℓ] at t
  exact t

theorem Mark.no2 (hn : 15≤n) (z : Mark) (hz : z.valid n) :
    z.addr n % Moving.Addr.R (ell n) ≠ 2 := by
  have hp := (pos (ell n)).2.1
  have hh : 2<Moving.Addr.R (ell n) := by unfold Moving.Addr.R;omega
  have h := z.reserve hn hz 2 (by decide) (by decide)
  rwa [Int.emod_eq_of_lt (by decide) hh] at h

theorem Mark.noQ (hn : 15≤n) (z : Mark) (hz : z.valid n) (hq : z≠.Q) (hu : z≠.N) :
    z.addr n % Moving.Addr.R (ell n) ≠ Mark.Q.addr n % Moving.Addr.R (ell n) := by
  have h₁ := z.good hn hz
  have h₂ := Mark.Q.good hn trivial
  obtain ⟨a,b⟩ := Term.coords_bound hn h₁
  obtain ⟨c,d⟩ := Term.coords_bound hn h₂
  have e := z.small n
  have f := Mark.Q.small n
  have hh := (board n).small_columns (v:=coords n (z.recipe n)) (w:=coords n (Mark.Q.recipe n))
      (by omega) (by omega) (a.trans c.symm)
  rw [a,Term.value_eq hn h₁,Term.value_eq hn h₂] at hh
  intro h
  have h' := congrArg (fun r => dot r (deck n (Atom.time n))) (hh.mp h)
  rw [Term.dot_eval hn h₁,Term.dot_eval hn h₂] at h'
  change z.time n=500 at h'
  exact ((z.clock_bounds hn hz).2.2 h').elim hq hu


end Moving.Addr
