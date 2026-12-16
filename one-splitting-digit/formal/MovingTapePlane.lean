import MovingTapeInput

/-! Local updating on the infinite plane. The right endpoint of an
odd diagonal holds a placeholder blank; it is headless and cannot
change an arrival in the next cell. On the next even diagonal the
reader injects the correct fresh byte into the new rightmost square. -/
namespace Moving.Lattice.Device
open StopOctal.Tape

variable {q a t : Nat} (d : Device q a) (L : Nat)

def Even (t : Nat) : Prop :=
  ∀ i j, i+j=2*t → plane d.update L i j =
    .single (cell (d.run L t) ((i:Int)-t))

def Odd (t : Nat) : Prop :=
  ∀ i j, i+j=2*t+1 → plane d.update L i j =
    .pair (cell (d.run L t) ((i:Int)-t-1))
      (if j=0 then emptyCell d.M else cell (d.run L t) ((i:Int)-t))

theorem first_row : d.Even L 0 := by
  intro i j he
  obtain ⟨rfl,rfl⟩ := (show i=0 ∧ j=0 by omega)
  rw [recurrence]
  simp [left,right,update,cell,run,tape]

theorem pair_step (e : d.Even L t) : d.Odd L t := by
  intro i j he
  rw [recurrence]
  cases i with
  | zero =>
    cases j with
    | zero => omega
    | succ j =>
      simp only [left,right,ite_true,Nat.succ_ne_zero,ite_false,Nat.add_sub_cancel,
        e 0 j (by omega),update]
      rw [d.empty_left L t ((0:Nat)-(t:Int)-1) (by omega)]
  | succ i =>
    cases j with
    | zero =>
      simp only [left,right,ite_true,Nat.succ_ne_zero,ite_false,Nat.add_sub_cancel,
        e i 0 (by omega),update]
      rw [show (i.succ:Int)-t-1=(i:Int)-t by omega]
    | succ j =>
      simp only [left,right,Nat.succ_ne_zero,ite_false,Nat.add_sub_cancel,
        e i (j+1) (by omega),e (i+1) j (by omega),update]
      rw [show (i.succ:Int)-t-1=(i:Int)-t by omega]

theorem next_step (o : d.Odd L t) : d.Even L (t+1) := by
  intro i j he
  rw [recurrence,run,←step_cell]
  cases i with
  | zero =>
    cases j with
    | zero => omega
    | succ j =>
      simp only [left,right,ite_true,Nat.succ_ne_zero,ite_false,Nat.add_sub_cancel,
        o 0 j (by omega),update,ite_eq_right (show j≠0 by omega)]
      rw [d.empty_left L t ((0:Nat)-((t+1:Nat):Int)-1) (by omega),
        show (0:Nat)-((t+1:Nat):Int)=(0:Nat)-(t:Int)-1 by omega,
        show (0:Nat)-(t:Int)-1+1=(0:Nat)-(t:Int) by omega]
  | succ i =>
    cases j with
    | zero =>
      simp only [left,right,ite_true,Nat.succ_ne_zero,ite_false,Nat.add_sub_cancel,
        o i 0 (by omega),update]
      have a : (i.succ:Int)-((t+1:Nat):Int)=(t:Int)+1 := by omega
      have b : (i:Int)-t-1=(t:Int)+1-1 := by omega
      rw [a,b,d.fresh,show site (i+1) 0=site (2*(t+1)) 0 by rw [show i+1=2*(t+1) by omega],
        d.right_blank L t _ _ ((t:Int)+1+1) (by omega)]
    | succ j =>
      simp only [left,right,Nat.succ_ne_zero,ite_false,Nat.add_sub_cancel,
        o i (j+1) (by omega),o (i+1) j (by omega),update]
      rw [show (i.succ:Int)-((t+1:Nat):Int)=(i:Int)-t by omega,
        show (i.succ:Int)-t=(i:Int)-t+1 by omega]
      by_cases hj : j=0
      · rw [ite_eq_left hj,d.right_blank L t _ _ ((i:Int)-t+1) (by omega)]
      · rw [ite_eq_right hj]

theorem diagonal (t : Nat) : d.Even L t ∧ d.Odd L t := by
  induction t with
  | zero => exact ⟨d.first_row L,d.pair_step L (d.first_row L)⟩
  | succ t ih =>
    have a := d.next_step L ih.2
    exact ⟨a,d.pair_step L a⟩

theorem report_plane (u : Fin 3) (i j : Nat) :
    d.flags u (plane d.update L i j) ↔
      ∃ t : Nat, i+j=2*t ∧ (i:Int)-t=(d.run L t).head ∧ d.report L u t=true := by
  let t := (i+j)/2
  by_cases he : i+j=2*t
  · rw [(d.diagonal L t).1 i j he,d.flag_cell]
    constructor
    · exact fun z => ⟨_,he,z⟩
    · rintro ⟨v,hv,h⟩
      have : v=t := by omega
      rwa [←this]
  · rw [(d.diagonal L t).2 i j (by omega)]
    constructor
    · exact False.elim
    · rintro ⟨v,hv,_⟩
      omega

end Moving.Lattice.Device
