import MovingLabel

namespace Moving.AddressBook
open Moving.Addr Moving.Addr.Demand Moving.Early Moving.Terminal
variable {n i j k l u v : Nat} {z : Mark} {I : Ink}

theorem stamping (n : Nat) (I : Ink) (h : v∈(info (role n z)).labels)
    (t : (info (role n z)).lead*I.s≤i) (d : (info (role n z)).early=false)
    (o : ∀k,z≠.X k) : Stamp n I z i v :=
  ⟨⟨h,fun p => False.elim (o 1 p)⟩,t,fun k p => False.elim (o k p),fun p => by rw [d] at p;contradiction⟩

theorem stamp_pulse (hn : 15≤n) (ho : n%2=1) (a : Awake I)
    (hl : l<4) (h : 4≤I.pulse z i l) : Stamp n I z i (I.pulse z i l) := by
  revert h
  cases z <;> simp only [Ink.pulse] <;> try (intro h;omega)
  all_goals unfold dropInk;split
  all_goals try (intro h;omega)
  case Z.isTrue h =>
    have := a.bit _ _ h
    exact fun _ => stamping n I (List.mem_cons.mpr (.inl rfl)) (by change 8*I.s≤i;omega) rfl (by simp)
  case U.isTrue k h =>
    have := a.bit _ _ h
    intro _
    apply stamping n I _ _ _ (by simp)
    · simp only [role,catY];split <;> first | decide | (split <;> decide)
    · simp only [role,catY];split <;> first | (change 9*I.s≤i;omega) | (split <;> change 9*I.s≤i <;> omega)
    · simp only [role,catY];split <;> first | rfl | (split <;> rfl)
  case T.isTrue k h =>
    have := a.bit _ _ h
    intro _
    apply stamping n I _ _ _ (by simp)
    · simp only [role,catX];split
      · rw [ite_eq_left (by omega)];decide
      · split
        · rw [ite_eq_left (by omega)];decide
        · rw [ite_eq_right (by omega)];decide
    · simp only [role,catX];split <;> first | (change 13*I.s≤i;omega) | (split <;> change 13*I.s≤i <;> omega)
    · simp only [role,catX];split <;> first | rfl | (split <;> rfl)
  case K.isTrue k b h =>
    have := a.sum h
    intro _
    apply stamping n I _ _ _ (by simp)
    · simp only [role];split <;> decide
    · simp only [role];split <;> change 27*I.s≤i <;> omega
    · simp only [role];split <;> rfl
  case B.isTrue k b h =>
    have := a.sum h
    intro _
    apply stamping n I _ _ _ (by simp)
    · simp only [role];split <;> decide
    · simp only [role];split <;> change 40*I.s≤i <;> omega
    · simp only [role];split <;> rfl
  all_goals
    rename_i b h
    have := a.record _ h
    intro _
    cases b <;> exact stamping n I (List.mem_cons.mpr (.inl rfl)) (by change 17*I.s≤i;omega) rfl (by simp)

theorem stamp_render (hn : 15≤n) (ho : n%2=1) (a : Awake I)
    (hl : l<4) (h : 4≤I.stripe z i j l) :
    Stamp n I z i (I.stripe z i j l) ∧ j≠1 := by
  revert h
  rw [Ink.stripe]
  split
  · rename_i u v q
    exact fun h => stamp_pair n a q hl h
  · split
    · rename_i u v q
      split
      · rename_i e
        exact fun _ => ⟨from_single n I q (e.imp And.right And.right),by rcases e with e|e <;> omega⟩
      · omega
    · split
      · exact fun h => ⟨stamp_pulse hn ho a hl h,by omega⟩
      · omega

end Moving.AddressBook
