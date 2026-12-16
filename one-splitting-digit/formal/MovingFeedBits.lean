import MovingTapeAssembly

/-! Streaming input: read the 8-bit cells in order, most significant
bit first, and prepend each bit to the work word. The word after n
rounds is the *little-endian* binary representation, padded to width n,
of floor(51·2^n / (256·L+1)). -/
namespace Moving.Feed
open StopOctal Binary Effective Moving.Lattice

def width (p e : Nat) := 2^p*(2*e+1)
def den (L : Nat) := 256*L+1
def slot (i : Nat) : Fin 8 := ⟨7-i%8,by omega⟩
def page (i : Nat) := i/8+1
def digit (L i : Nat) :=
  (Input.prefixValue (den L) (page i)%256).testBit (slot i).val

def word (L : Nat) : Nat → Bits
  | 0 => []
  | i+1 => digit L i :: word L i

def binary (w : Bits) := rankBits w+1-2^w.length
def amount (n : Nat) := 51*2^n

variable {L n p e : Nat}

theorem width_pos (p e : Nat) : 0<width p e :=
  Nat.mul_pos (Nat.two_pow_pos _) (Nat.succ_pos _)
theorem width_inj {i j : Nat} (h : width p e=width i j) : p=i ∧ e=j :=
  code_unique (congrArg (fun u => u-1) h)
theorem little (i : Nat) : 8*page i=(i+1)+(slot i).val := by
  unfold page slot
  simp only
  omega

theorem digit_eq (L i : Nat) :
    digit L i = decide (amount (i+1)/den L%2=1) := by
  have ht := (slot i).isLt
  rw [digit,show (256:Nat)=2^8 by decide,Nat.testBit_mod_two_pow,decide_eq_true ht,
    Bool.true_and,Nat.testBit_eq_decide_div_mod_eq,OneBit.prefix_div (den L) _ _
      (by have := little i;omega),little,Nat.add_sub_cancel]
  rfl

theorem length (L n : Nat) : (word L n).length=n := by
  induction n <;> simp_all [word]

theorem floor (L n : Nat) :
    amount (n+1)/den L/2=amount n/den L := by
  rw [Nat.div_div_eq_div_mul,amount,amount,Nat.pow_succ,←Nat.mul_assoc,
    Nat.mul_div_mul_right _ _ (by decide)]

theorem register (hl : 0<L) (n : Nat) :
    rankBits (word L n)+1=2^n+amount n/den L := by
  induction n with
  | zero =>
    have hz : amount 0/den L=0 := Nat.div_eq_of_lt (by simp [amount,den];omega)
    rw [hz];rfl
  | succ i ih =>
    have hu := floor L i
    rw [word,digit_eq,Nat.pow_succ]
    by_cases h : amount (i+1)/den L%2=1
    · rw [decide_eq_true h,rankBits];omega
    · rw [decide_eq_false h,rankBits];omega

theorem binary_word (hl : 0<L) (n : Nat) : binary (word L n)=amount n/den L := by
  rw [binary,register hl,length]
  exact Nat.add_sub_cancel_left _ _

def fitsDen (w : Bits) (y : Nat) : Bool :=
  decide (y≤binary w) && decide (binary w*y ≤ amount w.length) &&
  decide (amount w.length < (binary w+1)*y)

theorem sound (hl : 0<L) {y : Nat} (hm : fitsDen (word L n) y=true) : y=den L := by
  simp only [fitsDen,length,binary_word hl,Bool.and_eq_true,decide_eq_true_eq] at hm
  let a := amount n/den L
  have m : y≤a ∧ a*y≤amount n := hm.1
  have b : amount n<(a+1)*y := hm.2
  have u : a*den L≤amount n := Nat.div_mul_le_self _ _
  have v : amount n<(a+1)*den L := by
    rw [Nat.mul_comm]
    exact Nat.lt_mul_div_succ _ (Nat.succ_pos _)
  rw [Nat.add_mul,Nat.one_mul] at b v
  by_cases h : den L<y
  · have f := Nat.mul_le_mul_left a (show den L+1≤y by omega)
    rw [Nat.mul_add,Nat.mul_one] at f
    omega
  · by_cases h' : y<den L
    · have f := Nat.mul_le_mul_left a (show y+1≤den L by omega)
      rw [Nat.mul_add,Nat.mul_one] at f
      omega
    · omega

theorem complete (hl : 0<L) (hn : den L * den L ≤ n) :
    fitsDen (word L n) (den L)=true := by
  simp only [fitsDen,length,binary_word hl,Bool.and_eq_true,decide_eq_true_eq]
  refine ⟨⟨(Nat.le_div_iff_mul_le (Nat.succ_pos _)).mpr ?_,Nat.div_mul_le_self _ _⟩,?_⟩
  · have : n<2^n := Nat.lt_pow_self (by decide)
    change den L*den L≤amount n
    unfold amount
    omega
  · rw [Nat.mul_comm]
    exact Nat.lt_mul_div_succ _ (Nat.succ_pos _)

end Moving.Feed
