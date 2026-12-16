import NormalPlay
import SparseLevels

/-! Two distinct background levels detect unbounded growth.
A value z is active if g is unbounded on the positions where b equals z.
If an unbounded octal game agrees with a periodic sequence on arbitrarily
long intervals, at least two values are active. The indicators of both fail
to be ultimately periodic. Density zero of discrepancies is sufficient. -/

open StopOctal SparseLevels
namespace TwoSignals

def Active (g b : Nat → Nat) (z : Nat) : Prop :=
  ∀ H : Nat, ∃ n : Nat, b n = z ∧ H < g n

private theorem count_mono {g b : Nat → Nat} {m n : Nat} (hm : m ≤ n) :
    count g b m ≤ count g b n := by
  induction hm with
  | refl => exact Nat.le_refl _
  | step h ih => rw [count]; exact Nat.le_trans ih (Nat.le_add_right _ _)

private theorem shift {b : Nat → Nat} {p : Nat} (hb : ∀ n, b (n+p) = b n)
    (n k : Nat) : b (n+p*k) = b n := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.mul_succ, ← Nat.add_assoc, hb, ih]

def LongMatches (g b : Nat → Nat) : Prop :=
  ∀ L : Nat, ∃ m : Nat, ∀ i : Nat, m ≤ i → i ≤ m+L → g i = b i

theorem sparse_windows {g b : Nat → Nat} (hz : DensityZero g b) :
    LongMatches g b := by
  intro L
  apply Classical.byContradiction
  intro bad
  let d := L+1
  have low : ∀ k, k ≤ count g b (d*k) := by
    intro k
    induction k with
    | zero => exact Nat.zero_le _
    | succ k ih =>
      have hit : ∃ i, d*k ≤ i ∧ i ≤ d*k+L ∧ g i ≠ b i := by
        apply Classical.byContradiction
        intro no
        refine bad ⟨d*k,?_⟩
        intro i hi hj
        exact Classical.byContradiction fun h => no ⟨i,hi,hj,h⟩
      obtain ⟨i,hi,hj,hm⟩ := hit
      have before := count_mono (g:=g) (b:=b) hi
      have after := count_mono (g:=g) (b:=b)
        (show i+1 ≤ d*(k+1) by rw [Nat.mul_succ]; omega)
      rw [count,ite_eq_right hm] at after
      omega
  obtain ⟨N,hN⟩ := hz d
  have hle : N ≤ d*N := by
    simpa using Nat.mul_le_mul_right N (show 1 ≤ d by omega)
  exact Nat.not_le_of_lt (hN _ hle) (Nat.mul_le_mul_left d (low N))

/-- A long matching interval contains a common translate of a prescribed
prefix by a multiple of any given positive stride. -/
theorem window {g b : Nat → Nat} {p : Nat} (hp : 0 < p)
    (hw : LongMatches g b) (L : Nat) :
    ∃ j : Nat, ∀ i ≤ L, g (i+p*j) = b (i+p*j) := by
  obtain ⟨m,H⟩ := hw (L+p)
  refine ⟨m/p+1,?_⟩
  intro i hi
  have hm := Nat.mod_add_div m p
  have hr := Nat.mod_lt m hp
  rw [Nat.mul_succ]
  exact H _ (by omega) (by omega)

private theorem first_above {g : Nat → Nat} {q : Nat} (h : ∃ n, q < g n) :
    ∃ n, q < g n ∧ ∀ m < n, g m ≤ q := by
  obtain ⟨n,hn⟩ := h
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases earlier : ∃ m < n, q < g m
    · obtain ⟨m,hm,he⟩ := earlier
      exact ih m hm he
    exact ⟨n,hn,fun m hm => Nat.le_of_not_lt fun he => earlier ⟨m,hm,he⟩⟩

private theorem binary {x y k : Nat} (hx : x ≤ 2^k) (hy : y ≤ 2^k)
    (eq : 2^k = x ^^^ y) :
    (x = 2^k ∧ y = 0) ∨ (y = 2^k ∧ x = 0) := by
  by_cases ex : x = 2^k
  · refine .inl ⟨ex,?_⟩
    have t := congrArg (fun w => x ^^^ w) eq
    rw [← ex,← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor] at t
    exact t.symm
  by_cases ey : y = 2^k
  · refine .inr ⟨ey,?_⟩
    have t := congrArg (fun w => w ^^^ y) eq
    rw [← ey,Nat.xor_assoc,Nat.xor_self,Nat.xor_zero] at t
    exact t.symm
  have lt := Nat.xor_lt_two_pow (Nat.lt_of_le_of_ne hx ex) (Nat.lt_of_le_of_ne hy ey)
  exact False.elim (Nat.ne_of_lt lt eq.symm)

/-- The first crossing of a binary threshold has an option of that exact
value. A single positive child of that value persists under translation;
any companion heap in the move has value zero. -/
theorem edge (R : Rules) {k n : Nat} (hn : 2^k < game R n)
    (hprev : ∀ m < n, game R m ≤ 2^k) :
    ∃ x < n, game R x = 2^k ∧
      ∀ t : Nat, MoveValue R (game R) (n+t) (game R (x+t)) := by
  rcases (game_spec R n).2 _ hn with ⟨_,hz⟩|⟨d,hd,hlt,he⟩|⟨d,x,y,hd,hx,hy,hxy,he⟩
  · have := Nat.two_pow_pos k; omega
  · have := hd.1
    refine ⟨n-d,by omega,he.symm,fun t => .inr (.inl ⟨d,hd,by omega,?_⟩)⟩
    rw [show n+t-d=n-d+t by omega]
  · rcases binary (hprev x (by omega)) (hprev y (by omega)) he with ⟨e,z⟩|⟨e,z⟩
    · refine ⟨x,by omega,e,fun t => .inr (.inr ⟨d,x+t,y,hd,by omega,hy,by omega,?_⟩)⟩
      rw [z,Nat.xor_zero]
    · refine ⟨y,by omega,e,fun t => .inr (.inr ⟨d,x,y+t,hd,hx,by omega,by omega,?_⟩)⟩
      rw [z,Nat.zero_xor]

theorem crossing (R : Rules) {b : Nat → Nat} {p k : Nat} (hp : 0 < p)
    (hb : ∀ n, b (n+p) = b n) (hw : LongMatches (game R) b)
    (h : ∃ n, 2^k < game R n) :
    ∃ n, 2^k < game R n ∧ (∀ m < n, game R m ≤ 2^k) ∧
      ∃ x < n, game R x = 2^k ∧ b x ≠ b n := by
  obtain ⟨n,hn,hprev⟩ := first_above h
  obtain ⟨x,hx,e,opt⟩ := edge R hn hprev
  refine ⟨n,hn,hprev,x,hx,e,?_⟩
  intro eq
  obtain ⟨j,H⟩ := window hp hw n
  apply (game_spec R (n+p*j)).1
  have pair : game R (n+p*j) = game R (x+p*j) := by
    rw [H n (Nat.le_refl n), H x (Nat.le_of_lt hx),shift hb,shift hb,eq]
  rw [pair]
  exact opt _

private theorem bound {g : Nat → Nat} {P : Nat → Nat → Prop}
    (h : ∀ i, ∃ B, ∀ n, P i n → g n ≤ B) (p : Nat) :
    ∃ H, ∀ i < p, ∀ n, P i n → g n ≤ H := by
  induction p with
  | zero => exact ⟨0,by intro i hi; omega⟩
  | succ p ih =>
    obtain ⟨A,hA⟩ := ih
    obtain ⟨B,hB⟩ := h p
    refine ⟨A+B,?_⟩
    intro i hi n hn
    by_cases he : i=p
    · subst i; have := hB n hn; omega
    have := hA i (by omega) n hn
    omega

/-- No single background value can account for all sufficiently large
nim-values. -/
theorem away (R : Rules) {b : Nat → Nat} {p : Nat} (hp : 0 < p)
    (hb : ∀ n, b (n+p) = b n) (hw : LongMatches (game R) b)
    (hu : ∀ K : Nat, ∃ n, K < game R n) (z : Nat) :
    ∃ w, w ≠ z ∧ Active (game R) b w := by
  apply Classical.byContradiction
  intro bad
  have h : ∀ i : Nat, ∃ B, ∀ n, (b n = b i ∧ b n ≠ z) → game R n ≤ B := by
    intro i
    by_cases he : b i = z
    · exact ⟨0,fun n hh => False.elim (hh.2 (hh.1.trans he))⟩
    apply Classical.byContradiction
    intro nb
    apply bad
    refine ⟨b i,he,?_⟩
    intro H
    apply Classical.byContradiction
    intro nx
    apply nb
    exact ⟨H,fun n hn => Nat.le_of_not_lt fun gt => nx ⟨n,hn.1,gt⟩⟩
  obtain ⟨H,hH⟩ := bound h p
  have large : ∀ n, H < game R n → b n = z := by
    intro n hn
    apply Classical.byContradiction
    intro nz
    have eq : b (n%p) = b n := (shift hb (n%p) (n/p)).symm.trans
      (congrArg b (Nat.mod_add_div n p))
    exact Nat.not_le_of_lt hn (hH _ (Nat.mod_lt _ hp) n ⟨eq.symm,nz⟩)
  obtain ⟨n,hn,_,x,_,ex,ne⟩ := crossing R hp hb hw (hu (2^H))
  have hh : H < 2^H := Nat.lt_two_pow_self
  exact ne ((large x (by omega)).trans (large n (by omega)).symm)

theorem active_detected {g b : Nat → Nat} {p z : Nat} (hp : 0 < p)
    (hb : ∀ n, b (n+p) = b n) (hw : LongMatches g b)
    (h : Active g b z) : ¬ EP (fun n => g n = z) := by
  intro ep
  obtain ⟨T,hT⟩ := (level_criterion hp hb
    (fun _ hd m => by
      obtain ⟨j,H⟩ := window hd hw m
      exact ⟨j,H m (Nat.le_refl _)⟩) z).mp ep
  have finite : ∀ i, ∃ B, ∀ n, n=i → g n ≤ B := by
    intro i; exact ⟨g i,fun n hn => by rw [hn]; exact Nat.le_refl _⟩
  obtain ⟨H,hH⟩ := bound finite T
  obtain ⟨m,hm,gt⟩ := h (H+z)
  have late : T ≤ m := by
    apply Nat.le_of_not_lt
    intro early
    have := hH m early m rfl
    omega
  have := (hT m late).mpr hm
  omega

theorem two_detectable_levels (R : Rules) {b : Nat → Nat} {p : Nat} (hp : 0 < p)
    (hb : ∀ n, b (n+p) = b n) (hw : LongMatches (game R) b)
    (hu : ∀ K : Nat, ∃ n, K < game R n) :
    ∃ a c, a ≠ c ∧ Active (game R) b a ∧ Active (game R) b c ∧
      ¬ EP (fun n => game R n = a) ∧ ¬ EP (fun n => game R n = c) := by
  obtain ⟨a,_,ha⟩ := away R hp hb hw hu 0
  obtain ⟨c,hca,hc⟩ := away R hp hb hw hu a
  exact ⟨a,c,Ne.symm hca,ha,hc,active_detected hp hb hw ha,active_detected hp hb hw hc⟩

open StopOctal.NormalPlay

private theorem realized (R : Rules) {b : Nat → Nat} {p a : Nat} (hp : 0 < p)
    (hb : ∀ n, b (n+p) = b n) (hw : LongMatches (game R) b)
    (ha : Active (game R) b a) :
    ∃ m, 0 < m ∧ game R m = a := by
  obtain ⟨x,hx,gt⟩ := ha 0
  have xpos : 0 < x := by
    by_cases hx0 : x=0
    · rw [hx0,game_zero] at gt; omega
    omega
  obtain ⟨j,hj⟩ := window hp hw x
  exact ⟨x+p*j,by omega,by rw [hj x (Nat.le_refl x),shift hb,hx]⟩

theorem pair (R : Rules) (n m : Nat) :
    losing R [n,m] ↔ game R n = game R m := by
  rw [zero_iff]
  simp only [value,Nat.xor_zero]
  constructor
  · intro e
    have h := twice (game R n) (game R m)
    rw [e,Nat.zero_xor] at h
    exact h.symm
  · intro e; rw [e,Nat.xor_self]

theorem two_fixed_heaps (R : Rules) {b : Nat → Nat} {p : Nat} (hp : 0 < p)
    (hb : ∀ n, b (n+p) = b n) (hw : LongMatches (game R) b)
    (hu : ∀ K : Nat, ∃ n, K < game R n) :
    ∃ m l, 0 < m ∧ 0 < l ∧ game R m ≠ game R l ∧
      ¬ EP (fun n => losing R [n,m]) ∧ ¬ EP (fun n => losing R [n,l]) := by
  obtain ⟨a,c,ne,ha,hc,ea,ec⟩ := two_detectable_levels R hp hb hw hu
  obtain ⟨m,hm,em⟩ := realized R hp hb hw ha
  obtain ⟨l,hl,el⟩ := realized R hp hb hw hc
  refine ⟨m,l,hm,hl,by rwa [em,el],?_⟩
  simp only [pair,em,el]
  exact ⟨ea,ec⟩

#print axioms sparse_windows
#print axioms window
#print axioms edge
#print axioms crossing
#print axioms away
#print axioms active_detected
#print axioms two_detectable_levels
#print axioms pair
#print axioms two_fixed_heaps
end TwoSignals
