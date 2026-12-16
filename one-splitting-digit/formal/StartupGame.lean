import Cover

/-! The complete normal initialization now follows from the actual short
moves. Long moves are arbitrary outside the stated prefix. -/
namespace StopOctal.Short

structure InitialDigits (R : Rules) (K : Nat) : Prop where
  take : ∀ n, n < K → (allow R 0 n ↔ Take n)
  one : ∀ d, d < K → (allow R 1 d ↔ Shift d)
  split : ∀ d, d < K → ¬allow R 2 d

theorem move_iff {R : Rules} {K : Nat} (h : InitialDigits R K)
    (n z : Nat) (hn : n < K) : MoveValue R startup n z ↔ Covered n z := by
  constructor
  · rintro (⟨ha,hz⟩ | ⟨d,hd,hlt,he⟩ | ⟨d,x,y,hd,hx,hy,hxy,_⟩)
    · exact .inl ⟨(h.take n hn).mp ha,hz⟩
    · have hpos := hd.1
      refine .inr ⟨n-d,by omega,by omega,?_,he.symm⟩
      rw [show n-(n-d)=d by omega]
      exact (h.one d (by omega)).mp hd
    · exact False.elim (h.split d (by omega) hd)
  · rintro (⟨ha,hz⟩ | ⟨m,hm,hlt,hs,he⟩)
    · exact .inl ⟨(h.take n hn).mpr ha,hz⟩
    · refine .inr (.inl ⟨n-m,(h.one _ (by omega)).mpr hs,by omega,?_⟩)
      rw [show n-(n-m)=m by omega]
      exact he.symm

theorem short_mex {R : Rules} {K : Nat} (h : InitialDigits R K)
    (n : Nat) (hn : n < K) : IsMex (MoveValue R startup n) (startup n) := by
  constructor
  · intro hit
    rcases (move_iff h n _ hn).mp hit with ⟨ha,hz⟩ | ⟨m,_,hlt,hs,he⟩
    · exact take_not_zero ha hz
    · exact avoid hlt hs he
  · intro z hz
    exact (move_iff h n z hn).mpr (cover n z hz)

theorem startup_correct {R : Rules} {K : Nat} (h : InitialDigits R K)
    (n : Nat) (hn : n < K) : game R n = startup n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    have hc := move_congr R (game R) startup n (fun m hm => ih m hm (by omega))
    exact ((game_spec R n).convert hc).unique (short_mex h n hn)

def shortRules : Rules where
  width := P+60
  digit d := (if Take d then 1 else 0) + (if Shift d then 2 else 0)

theorem raw_digits (K : Nat) : InitialDigits shortRules K where
  take n _ := by
    have h := @take_positive n
    by_cases ht : Take n <;> by_cases hs : Shift n <;>
      simp only [allow,shortRules,ht,hs] <;> simp [Nat.testBit]
    all_goals exact h ht
  one n _ := by
    have hm : Shift n → 0 < n ∧ n ≤ P+60 := by
      intro hv
      have := shift_bounds hv
      omega
    by_cases ht : Take n <;> by_cases hs : Shift n <;>
      simp only [allow,shortRules,ht,hs] <;> simp [Nat.testBit]
    all_goals exact hm hs
  split n _ := by
    by_cases ht : Take n <;> by_cases hs : Shift n <;>
      simp only [allow,shortRules,ht,hs] <;> simp [Nat.testBit]

theorem short_game_closed_form (n : Nat) :
    game shortRules n = startup n :=
  startup_correct (raw_digits (n+1)) n (by omega)

theorem short_game_base (R : Rules) (h : InitialDigits R (3*P)) :
    (∀ n, n<3*P → game R n = startup n) ∧
    game R (P-4) = S ∧ game R (P+60) = S+1 := by
  refine ⟨startup_correct h,?_,?_⟩
  · rw [startup_correct h _ (by decide)]; decide
  · rw [startup_correct h _ (by decide)]; decide

end StopOctal.Short
