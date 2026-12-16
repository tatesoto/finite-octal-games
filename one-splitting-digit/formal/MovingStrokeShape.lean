import MovingResidual

/-! The coarse roles used by the low-background certificate remember
enough of the index of each mark to recover an actual marked target
for every exception, except the parity-incompatible D + X₁. -/
namespace Moving.AddressBook
open Moving.Addr Moving.Addr.Demand Moving.Catalogue
variable {n i j : Nat} {X Y : Mark} {a b : Role}

def shape (n : Nat) (x : Mark) : Role → Prop
  | .C => x=.E0 .C₀
  | .O => x=.O
  | .W => x=.W
  | .V => x=.E0 .V
  | .Q => x=.Q
  | .M => x=.M
  | .D => x=.E0 .D
  | .J => x=.J
  | .Xp | .Xa | .Xs => ∃ i,x=.X i
  | .Yz => x=.Y 0
  | .Yp | .Ys => ∃ i,x=.Y i
  | .pM => x=.pM
  | .LD => x=.L .D
  | .LH => x=.L .H
  | .LV => x=.L .V
  | .LG => x=.L .G
  | .LC => x=.L .C₀
  | .pLD => x=.pL .D
  | .pLH => x=.pL .H
  | .pLG => x=.pL .G
  | .pLV => x=.pL .V
  | .pLC => x=.pL .C₀
  | .pJ => x=.pJ
  | .pI => x=.pI
  | .pXp | .pXa | .pXs => ∃ i,x=.pX i
  | .FYz | .FYp | .FYs => ∃ i,x=.phase (.gate i)
  | .FFYz | .FFYp | .FFYs => ∃ i,x=.phase2 (.gate i)
  | .pFFYz | .pFFYp | .pFFYs => ∃ i,x=.pPhase2 (.gate i)
  | .Tp => ∃ i,x=.T i ∧ Primary n i
  | .Ta => ∃ i,x=.T i ∧ Auxiliary n i
  | .Ts => ∃ u,x=.T (chosen n u) ∧ Auxiliary n (chosen n u)
  | .Us => ∃ u,x=.U (chosen n u)
  | .FO => x=.phase .origin
  | .FFO => x=.phase2 .origin
  | .pFFO => x=.pPhase2 .origin
  | .pW => x=.pW
  | .WW => x=.WW
  | .A => x=.A
  | .P => x=.P
  | .Ka | .Ks => ∃ i j,x=.K i j
  | .UV => x=.UV
  | _ => True

theorem choose_aux (hn : 15≤n) (ho : n%2=1) (u : Bool) : Auxiliary n (chosen n u) := by
  unfold Auxiliary chosen;split <;> omega

theorem shapen (hn : 15≤n) (ho : n%2=1) (hx : X.valid n) : shape n X (role n X) := by
  cases X
  case E0 e => cases e <;> first | rfl | trivial
  case L e => cases e <;> rfl
  case pL e => cases e <;> rfl
  case X i => simp only [role,catX];split <;> first | exact ⟨i,rfl⟩ | (split <;> exact ⟨i,rfl⟩)
  case pX i => simp only [role,catX];split <;> first | exact ⟨i,rfl⟩ | (split <;> exact ⟨i,rfl⟩)
  case Y i =>
    simp only [role,catY];split
    · exact ⟨i,rfl⟩
    · split
      · subst i;rfl
      · exact ⟨i,rfl⟩
  case T i =>
    simp only [role,catX];split
    · rename_i t
      rcases t with rfl|rfl
      · exact ⟨false,rfl,choose_aux hn ho false⟩
      · exact ⟨true,rfl,choose_aux hn ho true⟩
    · have h : i<n ∧ i≠1 := hx
      split
      · exact ⟨i,rfl,by unfold Auxiliary;omega⟩
      · exact ⟨i,rfl,by unfold Primary;omega⟩
  case U i =>
    simp only [role,catY];split
    · rename_i t
      rcases t with rfl|rfl
      · exact ⟨false,rfl⟩
      · exact ⟨true,rfl⟩
    · split <;> trivial
  case K i j => simp only [role];split <;> exact ⟨i,j,rfl⟩
  case B i j => simp only [role];split <;> trivial
  case S b => cases b <;> trivial
  case R b => cases b <;> trivial
  all_goals first | rfl | trivial | (rename_i u;cases u <;> first | rfl |
    (simp only [role,catY];split <;> first | exact ⟨_,rfl⟩ | (split <;> exact ⟨_,rfl⟩)))

def Enters (n : Nat) (X Y : Mark) := ∃ z : Mark,z.valid n ∧ Contact n X Y z

end Moving.AddressBook
