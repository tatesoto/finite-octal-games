import Spectrum

/-! An executable constructor attaching finite extra moves to the verified
short rules. The constructor ignores extra moves below 3P. It is not yet
the compiler mapping an arbitrary machine to those two lists. -/
namespace StopOctal.Short

def extend (unary binary : List Nat) : Rules where
  width := 3*P+unary.sum+binary.sum
  digit d :=
    if d < 3*P then shortRules.digit d
    else (if unary.contains d then 2 else 0) + (if binary.contains d then 4 else 0)

theorem small_iff (u b : List Nat) {d : Nat} (hd : d<3*P) (k : Nat) :
    allow (extend u b) k d ↔ allow shortRules k d := by
  have hwide : d≤3*P+u.sum+b.sum := by omega
  by_cases hs : d≤P+60
  · simp only [allow,extend,shortRules,ite_eq_left hd,hwide,hs]
  · have ht : ¬ Take d := fun h => hs (take_positive h).2
    have hv : ¬ Shift d := by
      intro h; have := shift_bounds h; omega
    simp [allow,extend,shortRules,hd,ht,hv]

theorem extended_initial (u b : List Nat) : InitialDigits (extend u b) (3*P) where
  take d hd := (small_iff u b hd 0).trans ((raw_digits _).take d hd)
  one d hd := (small_iff u b hd 1).trans ((raw_digits _).one d hd)
  split d hd := fun h => (raw_digits _).split d hd ((small_iff u b hd _).mp h)

theorem long_bits (u b : List Nat) {d : Nat} (hd : 3*P≤d) :
    ¬ allow (extend u b) 0 d ∧
    (allow (extend u b) 1 d ↔ d ∈ u) ∧
    (allow (extend u b) 2 d ↔ d ∈ b) := by
  have hl : ¬d<3*P := by omega
  have hp : 0<d := by unfold P at *; omega
  have hu : d∈u → d≤u.sum := fun h => mem_le_sum h
  have hb : d∈b → d≤b.sum := fun h => mem_le_sum h
  by_cases hy : d∈u <;> by_cases hz : d∈b <;>
    simp [allow,extend,hl,hy,hz,Nat.testBit,hp] <;> first | (have := hu hy; omega) | (have := hb hz; omega)

theorem extension_skeleton (u b : List Nat)
    (hu : ∀ d ∈ u, d%2=1 ∨ Safe d)
    (hb : ∀ d ∈ b, d%2=1) : Skeleton (extend u b) where
  base := extended_initial u b
  absent d hd := (long_bits u b hd).1
  unary d hd := by
    by_cases h : d<3*P
    · exact .inl (((extended_initial u b).one d h).mp hd)
    · exact .inr (hu d ((long_bits u b (by omega : 3*P≤d)).2.1.mp hd))
  odd d hd := by
    by_cases h : d<3*P
    · exact False.elim ((extended_initial u b).split d h hd)
    · exact hb d ((long_bits u b (by omega : 3*P≤d)).2.2.mp hd)

theorem extended_base (u b : List Nat) (n : Nat) (hn : n<3*P) :
    game (extend u b) n = startup n :=
  startup_correct (extended_initial u b) n hn

end StopOctal.Short
