import XDFASelected

namespace FixedOctal
open StopOctal

theorem zero_iff_noMove (R : Rules) (n : Nat) :
    game R n=0 ↔ ¬MoveValue R (game R) n 0 := by
  have h := game_spec R n
  constructor
  · intro e q
    exact h.1 (e ▸ q)
  · intro u
    by_cases z : game R n=0
    · exact z
    · exact False.elim (u (h.2 _ (by omega)))

theorem nonsplit_nor (R : Rules) (s : ∀ d,¬allow R 2 d) {n : Nat} (hn : R.width<n) :
    game R n=0 ↔ ¬∃d,allow R 1 d ∧ game R (n-d)=0 := by
  rw [zero_iff_noMove]
  apply not_congr
  constructor
  · rintro (a|⟨d,a,_,z⟩|⟨d,_,_,a,_⟩)
    · exact (Nat.not_lt_of_ge a.1.2.1 hn).elim
    · exact ⟨d,a,z.symm⟩
    · exact (s d a).elim
  · rintro ⟨d,a,z⟩
    exact .inr (.inl ⟨d,a,Nat.lt_of_le_of_lt a.2.1 hn,z.symm⟩)

theorem split_free_period {R : Rules} (s : ∀ d,¬allow R 2 d) :
    TailPeriod (fun n=>NormalPlay.losing R [n]) := by
  classical
  let k := R.width+1
  let row (j : Nat) : Fin k → Bool := fun i => decide (game R (j+i.val)=0)
  let C := FiniteRead.flagsCar k
  let v := (List.range (C.all.length+1)).map row
  have hit : ∃ a b : Nat,a<b ∧ row a=row b := by
    apply Classical.byContradiction
    intro no
    have inj (a b : Nat) (h : row a=row b) : a=b := by
      by_cases p : a=b
      · exact p
      · exfalso
        by_cases q : a<b
        · exact no ⟨a,b,q,h⟩
        · exact no ⟨b,a,by omega,h.symm⟩
    have nd : v.Nodup := by
      unfold v
      rw [List.Nodup,List.pairwise_map]
      exact List.nodup_range.imp (fun p q => p (inj _ _ q))
    have u := nd.length_le_of_subset (l₂:=C.all) (fun {_} _ => C.cover _)
    simp [v] at u
    omega
  obtain ⟨a,b,hlt,eq⟩ := hit
  let p := b-a
  have h (m : Nat) : (game R (a+m+p)=0 ↔ game R (a+m)=0) := by
    induction m using Nat.strongRecOn with
    | ind m ih =>
      by_cases h : m<k
      · have t := congrFun eq ⟨m,h⟩
        change decide (game R (a+m)=0)=decide (game R (b+m)=0) at t
        rw [show b+m=a+m+p by dsimp [p];omega] at t
        exact (decide_eq_decide.mp t).symm
      · rw [nonsplit_nor R s (by dsimp [k] at h;omega),nonsplit_nor R s (by dsimp [k] at h;omega)]
        apply not_congr
        constructor <;> rintro ⟨d,hd,hg⟩
        · have e := ih (m-d) (by have := hd.1;dsimp [k] at h;omega)
          have hd' := hd.2.1
          have em : a+m+p-d=a+(m-d)+p := by dsimp [k] at h;omega
          have en : a+m-d=a+(m-d) := by dsimp [k] at h;omega
          refine ⟨d,hd,?_⟩
          rw [em] at hg
          rw [en]
          exact e.mp hg
        · have e := ih (m-d) (by have := hd.1;dsimp [k] at h;omega)
          have hd' := hd.2.1
          have em : a+m+p-d=a+(m-d)+p := by dsimp [k] at h;omega
          have en : a+m-d=a+(m-d) := by dsimp [k] at h;omega
          refine ⟨d,hd,?_⟩
          rw [en] at hg
          rw [em]
          exact e.mpr hg
  refine ⟨a,p,by dsimp [p];omega,?_⟩
  intro n hn
  change NormalPlay.losing R [n+p] ↔ NormalPlay.losing R [n]
  rw [NormalPlay.single,NormalPlay.single]
  have t := h (n-a)
  rwa [show a+(n-a)=n by omega] at t

theorem split_free_regular {R : Rules} (s : ∀ d,¬allow R 2 d) :
    FiniteRead.Regular (Wins R) := FiniteRead.control_regular (split_free_period s)

end FixedOctal

