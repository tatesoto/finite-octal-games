import MovingHighSpot

/-! Static, paired and switched colours imply their symbolic roles,
the time of first occurrence and the exceptional X timing. -/
namespace Moving.AddressBook
open Moving.Addr Moving.Addr.Demand Moving.Early
variable {n i j x y u v l : Nat} {z : Mark} {I : Ink}

theorem from_single (n : Nat) (I : Ink) (q : singles z=some (u,v))
    (e : i=u*I.s ∨ i=1 ∧ ∃ k, z=.pX k) : Stamp n I z i v := by
  cases z <;> simp [singles] at q
  all_goals try (rename_i k; cases k <;> simp at q)
  all_goals obtain ⟨rfl,rfl⟩ := q
  case pX k =>
    have h : i≤1 := by simp at e;omega
    constructor
    · simp only [labelled,role,catX];split
      · exact ⟨List.mem_cons.mpr (.inl rfl),by simp⟩
      · split <;> exact ⟨List.mem_cons.mpr (.inl rfl),by simp⟩
    · simp only [role,catX];split <;> try split
      all_goals change 0*I.s≤i;omega
    · simp
    · simp only [role,catX];split <;> try split
      all_goals intro _;change i≤0*I.s+1;omega
  case L k => cases k <;> simp only [reduceCtorEq,exists_false,and_false,or_false] at e <;> subst i <;> exact ⟨⟨List.mem_cons.mpr (.inl rfl),by simp⟩,Nat.le_refl _,by simp,fun _ => Nat.le_succ _⟩
  case pL k => cases k <;> simp only [reduceCtorEq,exists_false,and_false,or_false] at e <;> subst i <;> exact ⟨⟨List.mem_cons.mpr (.inl rfl),by simp⟩,Nat.le_refl _,by simp,fun _ => Nat.le_succ _⟩
  all_goals
    simp only [reduceCtorEq,exists_false,and_false,or_false] at e
    subst i
    exact ⟨⟨List.mem_cons.mpr (.inl rfl),by simp⟩,Nat.le_refl _,by simp,fun _ => Nat.le_succ _⟩

theorem xtag (n : Nat) (I : Ink) {k : Nat} (h : 2*I.s≤i)
    (e : v=8 ∨ v=11 ∧ k≠1 ∧ 9*I.s≤i) : Stamp n I (.X k) i v := by
  have g : (info (role n (.X k))).labels=[8,11] ∧
      (info (role n (.X k))).lead=2 ∧ (info (role n (.X k))).early=false := by
    simp only [role,catX]
    split <;> first | exact ⟨rfl,rfl,rfl⟩ | (split <;> exact ⟨rfl,rfl,rfl⟩)
  constructor
  · simp [labelled,g.1];omega
  · rw [g.2.1];exact h
  · intro _ _ _;omega
  · rw [g.2.2];simp

theorem ytag (n : Nat) (I : Ink) (k : Nat) (h : 5*I.s≤i)
    (e : v=8 ∨ v=11) : Stamp n I (.Y k) i v := by
  have g : (info (role n (.Y k))).labels=[8,11] ∧
      (info (role n (.Y k))).lead=5 ∧ (info (role n (.Y k))).early=false := by
    simp only [role,catY]
    split <;> first | exact ⟨rfl,rfl,rfl⟩ | (split <;> exact ⟨rfl,rfl,rfl⟩)
  constructor
  · simpa [labelled,g.1] using e
  · rw [g.2.1];exact h
  · simp
  · rw [g.2.2];simp

theorem from_pair (n : Nat) (I : Ink) (q : paired z=some (u,v)) (e : u*I.s≤i) :
    Stamp n I z i v := by
  cases z <;> simp [paired] at q
  case X => obtain ⟨rfl,rfl⟩ := q; exact xtag n I e (.inl rfl)
  case Y k => obtain ⟨rfl,rfl⟩ := q;exact ytag n I k e (.inr rfl)
  all_goals rename_i k; cases k <;> simp at q
  all_goals obtain ⟨rfl,rfl⟩ := q
  all_goals
    constructor
    · simp only [labelled,role,catY];split
      · exact ⟨List.mem_cons.mpr (.inl rfl),by simp⟩
      · split <;> exact ⟨List.mem_cons.mpr (.inl rfl),by simp⟩
    · simp only [role,catY];split <;> first | exact e | (split <;> exact e)
    · simp
    · simp only [role,catY];split <;> first | exact fun h => by contradiction | (split <;> exact fun h => by contradiction)

theorem stamp_pair (n : Nat) (a : Awake I) (q : paired z=some (u,v))
    (hl : l<4) (h : 4≤I.pairInk z u v i j l) :
    Stamp n I z i (I.pairInk z u v i j l) ∧ j≠1 := by
  revert h
  unfold Ink.pairInk
  split
  · rename_i hj
    split
    · rename_i he
      split
      · rename_i k
        simp [paired] at q
        obtain ⟨rfl,rfl⟩ := q
        unfold dropInk
        split
        · rename_i p
          have := a.bit _ _ p.2
          exact fun _ => ⟨xtag n I he (.inr ⟨rfl,p.1,by omega⟩),by omega⟩
        · exact fun _ => ⟨xtag n I he (.inl rfl),by omega⟩
      · rename_i k
        simp [paired] at q
        obtain ⟨rfl,rfl⟩ := q
        unfold dropInk
        split <;> exact fun _ => ⟨ytag n I k he (by omega),by omega⟩
      · exact fun _ => ⟨from_pair n I q he,by omega⟩
    · omega
  · split
    · rename_i he
      split
      · have := z.ground_range;omega
      · exact fun _ => ⟨from_pair n I q (by omega),by omega⟩
    · omega

end Moving.AddressBook
