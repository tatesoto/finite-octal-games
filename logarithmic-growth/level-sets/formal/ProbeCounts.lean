import TwoSignals
/-! Integer bounds for the density conclusion. Indexing starts at zero.
For a selection A of values, h(n) counts indices below n whose g-value is
in A. Let a be the number of selected background positions in one period
and Δ(n) the count of discrepancies below n. Then
   |p*h(n) - n*a| ≤ p*(p + Δ(n)).
For the selection of nonperiodic levels, a is at least two. -/
open StopOctal SparseLevels
namespace TwoSignals

open scoped Classical
noncomputable def hits (A : Nat → Prop) (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => hits A f n + if A (f n) then 1 else 0

private theorem hits_mono (A : Nat → Prop) (f : Nat → Nat) {m n : Nat}
    (hm : m ≤ n) : hits A f m ≤ hits A f n := by
  induction hm with
  | refl => exact Nat.le_refl _
  | step h ih => rw [hits];exact Nat.le_trans ih (Nat.le_add_right _ _)

private theorem hits_le (A : Nat → Prop) (f : Nat → Nat) (n : Nat) :
    hits A f n ≤ n := by
  induction n with
  | zero => simp [hits]
  | succ n ih => rw [hits]; split <;> omega

private theorem compare (A : Nat → Prop) (g b : Nat → Nat) (n : Nat) :
    hits A g n ≤ hits A b n + count g b n ∧
    hits A b n ≤ hits A g n + count g b n := by
  induction n with
  | zero => simp [hits,count]
  | succ n ih =>
    rw [hits,hits,count]
    by_cases h : g n = b n
    · rw [ite_eq_left h,h]; omega
    rw [ite_eq_right h]
    split <;> split <;> omega

private theorem periodic_count {p : Nat} {b : Nat → Nat} (hb : ∀ n, b (n+p) = b n)
    (A : Nat → Prop) (n : Nat) : hits A b (n+p) = hits A b n + hits A b p := by
  induction n with
  | zero => simp [hits]
  | succ n ih =>
    rw [Nat.succ_add,hits,hits,ih,hb]
    omega

private theorem complete (A : Nat → Prop) {p : Nat} {b : Nat → Nat}
    (hb : ∀ n, b (n+p) = b n) (k : Nat) :
    hits A b (p*k) = k*hits A b p := by
  induction k with
  | zero => simp [hits]
  | succ k ih => rw [Nat.mul_succ,periodic_count hb,ih,Nat.succ_mul]

theorem compare_period (A : Nat → Prop) (g : Nat → Nat) {b : Nat → Nat} {p : Nat}
    (hp : 0 < p) (hb : ∀ n, b (n+p) = b n) (n : Nat) :
    p * hits A g n ≤ n * hits A b p + p * (p + count g b n) ∧
    n * hits A b p ≤ p * hits A g n + p * (p + count g b n) := by
  let k := n/p
  have hmod := Nat.mod_add_div n p
  have hr := Nat.mod_lt n hp
  have lo : p*k ≤ n := by dsimp [k];omega
  have hi : n ≤ p*(k+1) := by rw [Nat.mul_succ];dsimp [k];omega
  have h1 := hits_mono A b lo
  have h2 := hits_mono A b hi
  rw [complete A hb] at h1 h2
  rw [Nat.succ_mul] at h2
  have h3 := hits_le A b p
  obtain ⟨h4,h5⟩ := compare A g b n
  have l := Nat.mul_le_mul_right (hits A b p) lo
  have u := Nat.mul_le_mul_right (hits A b p) hi
  rw [Nat.mul_assoc] at l u
  rw [Nat.succ_mul] at u
  constructor
  · have a := Nat.mul_le_mul_left p
      (show hits A g n ≤ k * hits A b p + (p + count g b n) by omega)
    rw [Nat.mul_add p (k * hits A b p)] at a
    exact Nat.le_trans a (Nat.add_le_add_right l _)
  · have a := Nat.mul_le_mul_left p
      (show k * hits A b p + hits A b p ≤ hits A g n + (p + count g b n) by omega)
    rw [Nat.mul_add p (hits A g n)] at a
    exact Nat.le_trans u a

private theorem two_hits (A : Nat → Prop) (b : Nat → Nat) {i j p : Nat}
    (hi : i < p) (hj : j < p) (ne : i ≠ j)
    (ha : A (b i)) (hc : A (b j)) : 2 ≤ hits A b p := by
  have aux : ∀ u v : Nat, u < v → v < p → A (b u) → A (b v) → 2 ≤ hits A b p := by
    intro u v h h1 h2 h3
    have x := hits_mono A b (show u+1 ≤ v by omega)
    have y := hits_mono A b (show v+1 ≤ p by omega)
    rw [hits,ite_eq_left h2] at x
    rw [hits,ite_eq_left h3] at y
    omega
  rcases Nat.lt_or_ge i j with h|h
  · exact aux i j h hj ha hc
  exact aux j i (by omega) hi hc ha

theorem two_residues (R : Rules) {b : Nat → Nat} {p : Nat} (hp : 0 < p)
    (hb : ∀ n, b (n+p) = b n) (hw : LongMatches (game R) b)
    (hu : ∀ K : Nat, ∃ n, K < game R n) :
    2 ≤ hits (fun z => ¬ EP (fun n => game R n = z)) b p := by
  obtain ⟨a,c,ne,ha,hc,ea,ec⟩ := two_detectable_levels R hp hb hw hu
  obtain ⟨x,hx,_⟩ := ha 0
  obtain ⟨y,hy,_⟩ := hc 0
  have hmod : ∀ n, b (n%p) = b n := by
    intro n
    have h : ∀ k, b (n%p + p*k)=b (n%p) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih => rw [Nat.mul_succ,←Nat.add_assoc,hb,ih]
    exact (h (n/p)).symm.trans (congrArg b (Nat.mod_add_div n p))
  refine two_hits _ b (Nat.mod_lt x hp) (Nat.mod_lt y hp) ?_ ?_ ?_
  · intro eq
    exact ne (hx.symm.trans ((hmod x).symm.trans
      ((congrArg b eq).trans ((hmod y).trans hy))))
  · rwa [hmod,hx]
  · rwa [hmod,hy]

#print axioms compare_period
#print axioms two_residues
end TwoSignals

