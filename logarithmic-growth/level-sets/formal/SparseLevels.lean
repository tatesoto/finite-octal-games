import Std

/-! A sparse deviation from a periodic background is detectable at some
fixed value.  No game-specific hypothesis is needed.  Discrepancies in
[0,n) are counted recursively.  Density zero is expressed as an integer
inequality for every constant multiplier. -/

namespace SparseLevels

def EP (P : Nat → Prop) : Prop :=
  ∃ T r : Nat, 0 < r ∧ ∀ m ≥ T, P (m+r) ↔ P m

def count (g b : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => count g b n + if g n = b n then 0 else 1

def DensityZero (g b : Nat → Nat) : Prop :=
  ∀ c : Nat, ∃ N : Nat, ∀ n ≥ N, c * count g b n < n

private theorem monotone {g b : Nat → Nat} {m n : Nat} (hm : m ≤ n) :
    count g b m ≤ count g b n := by
  induction hm with
  | refl => exact Nat.le_refl _
  | step h ih =>
    rw [count]
    exact Nat.le_trans ih (Nat.le_add_right _ _)

private theorem progression {g b : Nat → Nat} {m d : Nat} (hd : 0 < d)
    (h : ∀ k : Nat, g (m+d*k) ≠ b (m+d*k)) (k : Nat) :
    k+1 ≤ count g b (m+d*k+1) := by
  induction k with
  | zero =>
    rw [count, ite_eq_right (h 0)]
    omega
  | succ k ih =>
    have hle : m+d*k+1 ≤ m+d*(k+1) := by rw [Nat.mul_succ]; omega
    have hprev := monotone (g:=g) (b:=b) hle
    rw [count, ite_eq_right (h (k+1))]
    omega

theorem excludes_progression {g b : Nat → Nat} (hz : DensityZero g b)
    {d : Nat} (hd : 0 < d) (m : Nat) :
    ∃ k : Nat, g (m+d*k) = b (m+d*k) := by
  apply Classical.byContradiction
  intro bad
  have h : ∀ k : Nat, g (m+d*k) ≠ b (m+d*k) :=
    fun k hk => bad ⟨k,hk⟩
  obtain ⟨N,hN⟩ := hz (2*d)
  let k := N+m+1
  have hk : k ≤ d*k := by
    simpa using Nat.mul_le_mul_right k (show 1 ≤ d from hd)
  have hlarge : N ≤ m+d*k+1 := by dsimp [k] at *; omega
  have hlow := Nat.mul_le_mul_left (2*d) (progression hd h k)
  have hhigh := hN _ hlarge
  rw [Nat.mul_assoc, Nat.mul_succ] at hlow
  dsimp [k] at *
  omega

private theorem periodic {b : Nat → Nat} {p : Nat} (hb : ∀ n, b (n+p) = b n)
    (n k : Nat) : b (n+p*k) = b n := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.mul_succ, ← Nat.add_assoc, hb, ih]

/-- More generally, every periodic level agrees eventually with the
corresponding background level, provided that the discrepancy set contains
no infinite arithmetic progression. -/
theorem level_criterion {g b : Nat → Nat} {p : Nat} (hp : 0 < p)
    (hb : ∀ n, b (n+p) = b n)
    (hs : ∀ d : Nat, 0 < d → ∀ m : Nat, ∃ k : Nat, g (m+d*k) = b (m+d*k))
    (z : Nat) :
    EP (fun n => g n = z) ↔
      ∃ T : Nat, ∀ n ≥ T, (g n = z ↔ b n = z) := by
  constructor
  · rintro ⟨T,r,hr,h⟩
    refine ⟨T,?_⟩
    intro n hn
    have extend : ∀ j : Nat, g (n+r*j) = z ↔ g n = z := by
      intro j
      induction j with
      | zero => simp
      | succ j ih =>
        rw [Nat.mul_succ, ← Nat.add_assoc]
        exact (h _ (by omega)).trans ih
    obtain ⟨k,hk⟩ := hs (p*r) (Nat.mul_pos hp hr) n
    rw [Nat.mul_assoc, periodic hb, Nat.mul_left_comm] at hk
    exact (extend (p*k)).symm.trans (by rw [hk])
  · rintro ⟨T,h⟩
    refine ⟨T,p,hp,?_⟩
    intro n hn
    exact (h _ (show T ≤ n+p by omega)).trans
      (by rw [hb]; exact (h n hn).symm)

private theorem cutoff {Q : Nat → Nat → Prop}
    (h : ∀ i, ∃ N : Nat, ∀ n ≥ N, Q i n) (p : Nat) :
    ∃ T : Nat, ∀ i < p, ∀ n ≥ T, Q i n := by
  induction p with
  | zero => exact ⟨0,by intro i hi; omega⟩
  | succ p ih =>
    obtain ⟨N,hN⟩ := ih
    obtain ⟨M,H⟩ := h p
    refine ⟨N+M,?_⟩
    intro i hi n hn
    by_cases he : i=p
    · subst i
      exact H n (by omega)
    exact hN i (by omega) n (by omega)

/-- The probe may be chosen among the background values themselves. -/
theorem detectable {g b : Nat → Nat} {p : Nat} (hp : 0 < p)
    (hb : ∀ n, b (n+p) = b n)
    (hz : DensityZero g b) (hinf : ∀ T : Nat, ∃ m ≥ T, g m ≠ b m) :
    ∃ i < p, ¬ EP (fun n => g n = b i) := by
  apply Classical.byContradiction
  intro bad
  have hval : ∀ n, b (n%p) = b n := by
    intro n
    exact (periodic hb (n%p) (n/p)).symm.trans
      (congrArg b (Nat.mod_add_div n p))
  have h : ∀ i, EP (fun n => g n = b i) := by
    intro i
    rw [← hval i]
    exact Classical.byContradiction fun hn => bad ⟨i%p,Nat.mod_lt _ hp,hn⟩
  have cut := fun i => (level_criterion hp hb
    (fun _ hd m => excludes_progression hz hd m) (b i)).mp (h i)
  obtain ⟨T,hT⟩ := cutoff cut p
  obtain ⟨m,hm,hd⟩ := hinf T
  exact hd ((hT (m%p) (Nat.mod_lt _ hp) m hm).mpr (hval m).symm |>.trans (hval m))

#print axioms excludes_progression
#print axioms level_criterion
#print axioms detectable
end SparseLevels

