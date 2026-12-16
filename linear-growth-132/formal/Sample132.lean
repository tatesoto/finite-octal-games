import Range132
/-! A single affine progression of heaps reads the integer quotient.
All heaps in the ternary relation are in the same game. -/
namespace Linear132.Arithmetic
open StopOctal StopOctal.NormalPlay
set_option maxHeartbeats 4000000
set_option maxRecDepth 30000

def heap (a : Nat) := 216*a+94
def F (k a : Nat) := a/k+1
def T (k a b c : Nat) :=
  0<k ∧ losing (rules k) [heap a,heap b,heap c]

variable {k a b c n : Nat}

theorem sample (hk : 0<k) (a : Nat) : game (rules k) (heap a)=4*F k a := by
  have h4 : h (heap a)=4 := by
    rw [heap,Nat.add_comm,h_shift (by decide)]
    decide +kernel
  rw [exact_word hk,g,h4,ite_eq_right (by decide),no_extra hk (n:=heap a) (by omega)]
  unfold band heap P F
  rw [Nat.add_sub_cancel,Nat.mul_div_mul_left _ _ (by decide)]
  omega

theorem xor_scaled (a b : Nat) : ((4*a) ^^^ (4*b))=4*(a ^^^ b) := by
  have q := div4 (4*a) (4*b)
  have r := mod4 (4*a) (4*b)
  rw [show 4*a/4=a by omega,show 4*b/4=b by omega] at q
  rw [show 4*a%4=0 by omega,show 4*b%4=0 by omega,Nat.xor_zero] at r
  omega

theorem read (k a b c : Nat) : T k a b c ↔ 0<k ∧ (F k a ^^^ F k b)=F k c := by
  unfold T
  by_cases hk : 0<k
  · rw [zero_iff]
    simp only [value,Nat.xor_zero,←Nat.xor_assoc,xor_zero]
    rw [sample hk,sample hk,sample hk,xor_scaled]
    omega
  · exact ⟨fun h => False.elim (hk h.1),fun h => False.elim (hk h.1)⟩

theorem before (hk : 0<k) (hn : 0<n) :
    (n-1)/k+1=n/k+(if n%k=0 then 0 else 1) := by
  have q := Nat.div_add_mod n k
  have r := Nat.mod_lt n hk
  split
  next e =>
    have hq : 0<n/k := by
      by_cases t : n/k=0
      · rw [t,Nat.mul_zero] at q; omega
      exact Nat.pos_of_ne_zero t
    have b : (n/k-1)*k+k=k*(n/k) := by
      rw [←Nat.succ_mul,Nat.mul_comm,show (n/k-1).succ=n/k by omega]
    have h : (n-1)/k=n/k-1 := by
      apply Nat.div_eq_of_lt_le
      · omega
      · rw [Nat.add_mul,Nat.one_mul]; omega
    omega
  next e =>
    have h : (n-1)/k=n/k := by
      apply Nat.div_eq_of_lt_le
      · rw [Nat.mul_comm]; omega
      · rw [Nat.add_mul,Nat.mul_comm (n/k),Nat.one_mul]; omega
    omega

theorem two_reads_divisibility (hk : 0<k) (ha : 0<a) :
    (¬losing (rules k) [heap (a-1),heap a]) ↔ k∣a := by
  rw [zero_iff]
  simp only [value,Nat.xor_zero,xor_zero,sample hk,F,before hk ha,Nat.dvd_iff_mod_eq_zero]
  split <;> omega

theorem xor_next (a : Nat) : (a ^^^ (a+1))=1 ↔ a%2=0 := by
  have u := parity a (a+1)
  have t : (a ^^^ (a+1))<2 ↔ a/2=(a+1)/2 := by
    rw [←xor_zero,←Nat.xor_div_two,Nat.div_eq_zero_iff]
    omega
  omega

theorem even_quotient (hk : 0<k) (a : Nat) : (2*a)%k=0 ∧ (2*a/k)%2=0 ↔ k∣a := by
  constructor
  · rintro ⟨ha,hb⟩
    have ht : 2*(2*a/k/2)=2*a/k := by omega
    have q := Nat.div_add_mod (2*a) k
    refine ⟨2*a/k/2,?_⟩
    rw [←ht,Nat.mul_left_comm] at q
    omega
  · rintro ⟨z,rfl⟩
    rw [Nat.mul_left_comm,Nat.mul_mod_right,Nat.mul_div_cancel_left _ hk]
    omega

theorem div_test (hk : 0<k) (ha : 0<a) :
    T k (2*a-1) (2*a) 0 ↔ k∣a := by
  rw [read,F,F,F,Nat.zero_div,before hk (by omega)]
  rw [←even_quotient hk a]
  split
  next h =>
    rw [Nat.add_zero,xor_next]
    omega
  next h =>
    rw [Nat.xor_self]
    omega

/-- No subtraction or divisibility atom occurs in the defining formula. -/
def Div (k a : Nat) := ∃t, t+1=a+a ∧ T k t (t+1) 0

theorem div_iff (k a : Nat) : Div k a ↔ 0<k ∧ 0<a ∧ k∣a := by
  constructor
  · rintro ⟨t,e,b⟩
    have hk := b.1
    have h : 0<a := by omega
    refine ⟨hk,h,(div_test hk h).mp ?_⟩
    rw [show 2*a-1=t by omega,show 2*a=t+1 by omega]
    exact b
  · rintro ⟨hk,ha,h⟩
    refine ⟨2*a-1,by omega,?_⟩
    rw [show 2*a-1+1=2*a by omega]
    exact (div_test hk ha).mpr h

end Linear132.Arithmetic
