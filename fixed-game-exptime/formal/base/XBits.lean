import Std

/-! Canonical most-significant-first binary words, with zero represented by [false]. -/
namespace FixedOctal.Bits
abbrev Word := List Bool

def value : Word → Nat
  | [] => 0
  | b::s => b.toNat*2^s.length+value s

theorem value_lt (s : Word) : value s<2^s.length := by
  induction s with
  | nil => decide
  | cons b s ih =>
    rw [value,List.length_cons,Nat.pow_succ]
    cases b <;> simp only [Bool.toNat_false,Bool.toNat_true,Nat.zero_mul,Nat.one_mul] <;> omega

theorem value_append (a b : Word) : value (a++b)=value a*2^b.length+value b := by
  induction a with
  | nil => simp [value]
  | cons h a ih =>
    simp only [List.cons_append,value,List.length_append,ih,Nat.pow_add]
    grind only

theorem same_length {a b : Word} (h : a.length=b.length) (e : value a=value b) : a=b := by
  induction a generalizing b with
  | nil => exact (List.length_eq_zero_iff.mp h.symm).symm
  | cons f a ih =>
    cases b with
    | nil => simp at h
    | cons g b =>
      have ht : a.length=b.length := by simp at h; exact h
      have p := value_lt a
      have q := value_lt b
      rw [ht] at p
      rw [value,value,ht] at e
      cases f <;> cases g <;> simp only [Bool.toNat_false,Bool.toNat_true,Nat.zero_mul,Nat.one_mul] at e
      · rw [ih ht (by omega)]
      · omega
      · omega
      · rw [ih ht (by omega)]

def padded : Nat → Nat → Word
  | 0, _ => []
  | k+1, n => padded k (n/2) ++ [decide (n%2=1)]

@[simp] theorem padded_length (k n : Nat) : (padded k n).length=k := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih => simp [padded, ih]

theorem bit (n : Nat) : (decide (n%2=1)).toNat = n%2 := by
  rcases Nat.mod_two_eq_zero_or_one n with h|h <;> simp [h]

theorem value_padded (k n : Nat) : value (padded k n) = n % 2^k := by
  induction k generalizing n with
  | zero => simp [padded,value,Nat.mod_one]
  | succ k ih =>
    rw [padded,value_append,ih]
    change (n/2) % 2^k * 2 + ((decide (n%2=1)).toNat * 1 + 0) = _
    rw [Nat.mul_one,Nat.add_zero,bit,Nat.pow_succ]
    have q := Nat.div_add_mod n 2
    have t := Nat.div_add_mod (n/2) (2^k)
    have p : 0<2^k := Nat.pow_pos (by decide)
    have b := Nat.mod_lt (n/2) p
    have u : n=(2^k*2)*(n/2/2^k)+((n/2)%2^k*2+n%2) := by grind only
    conv => rhs; rw [u,Nat.mul_add_mod]
    have r : (n/2)%2^k*2+n%2 < 2^k*2 := by
      have := Nat.mod_lt n (by decide : 0<2); omega
    rw [Nat.mod_eq_of_lt r]

def canonical (n : Nat) : Word :=
  if n=0 then [false] else true::padded n.log2 n

theorem canonical_positive {n : Nat} (h : 0<n) : canonical n=true::padded n.log2 n := by
  unfold canonical
  rw [ite_eq_right (by omega)]

theorem canonical_value (n : Nat) : value (canonical n)=n := by
  by_cases x : n=0
  · subst n; decide
  rw [canonical_positive (by omega),value,padded_length,value_padded,Bool.toNat_true,Nat.one_mul]
  have h := (Nat.log2_eq_iff x).mp (show n.log2=n.log2 from rfl)
  rw [Nat.pow_succ] at h
  have hh := Nat.mod_eq_of_lt (a:=n-2^n.log2) (b:=2^n.log2) (by omega)
  rw [←Nat.mod_eq_sub_mod h.1] at hh
  omega

theorem leading (s : Word) : (value (true::s)).log2 = s.length := by
  have p : value (true::s)≠0 := by
    rw [value,Bool.toNat_true,Nat.one_mul]
    have := Nat.pow_pos (n:=s.length) (by decide : 0<2)
    omega
  apply (Nat.log2_eq_iff p).mpr
  rw [value,Bool.toNat_true,Nat.one_mul,Nat.pow_succ]
  have := value_lt s
  omega

theorem canonical_cons (s : Word) : canonical (value (true::s)) = true::s := by
  have p : 0<value (true::s) := by
    rw [value,Bool.toNat_true,Nat.one_mul]
    have := Nat.pow_pos (n:=s.length) (by decide : 0<2);omega
  rw [canonical_positive p,leading]
  refine same_length (by simp) ?_
  rw [←leading s,←canonical_positive p,canonical_value]

def Valid (w : Word) : Prop := w=canonical (value w)

theorem canonical_valid (n : Nat) : Valid (canonical n) := by
  unfold Valid
  rw [canonical_value]

theorem valid_cons (s : Word) : Valid (true::s) := (canonical_cons s).symm

end FixedOctal.Bits

