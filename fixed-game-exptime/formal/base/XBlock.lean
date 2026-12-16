import XBits

/-! Exact arithmetic for the MSB block encoding in §5.4. -/
namespace FixedOctal.Block
open Bits

def Q (c : Nat) := 2^(6*c)
def P (c : Nat) := 2^(6*(c-1))
def width (c : Nat) := 6*c
def dc (J : Nat) (b : Bool) := if b then 65*J else J

@[simp] theorem block_width (c : Nat) : 2^width c=Q c := rfl

theorem Q_scale {c : Nat} (h : 0<c) : Q c=64*P c := by
  unfold Q P
  rw [show 6*c=6+6*(c-1) by omega,Nat.pow_add]

theorem carry_eq {c : Nat} (h : 0<c) (J : Nat) : 16*(4*J)*P c=J*Q c := by
  rw [Q_scale h]
  grind only

def packed (c : Nat) : Word → Nat
  | [] => 0
  | b::s => (b.toNat+P c)*Q c^s.length+packed c s

def dig (c J : Nat) : Word → Nat
  | [] => 0
  | b::s => dc J b*Q c^s.length+dig c J s

theorem digit_carry {c : Nat} (h : 0<c) (J : Nat) (s : Word) :
    16*(4*J)*packed c s+J=dig c J s+J*Q c^s.length := by
  have k := carry_eq h J
  induction s with
  | nil => simp [packed,dig]
  | cons b s ih =>
    rw [packed,dig,List.length_cons,Nat.pow_succ]
    cases b <;> simp [dc]
    all_goals grind only

def index (c : Nat) (s : Word) : Nat :=
  1+5*Q c^(s.length+2)+16*(packed c s*Q c^2+P c*Q c+P c)

def heap (Z J t : Nat) := Z+(4*J)*(t-1)

theorem exact_digits {c : Nat} (h : 0<c) (Z J : Nat) (s : Word) :
    heap Z J (index c s) =
      21*J*Q c^(s.length+2)+dig c J s*Q c^2+J*Q c+Z := by
  have g := digit_carry h J s
  have k := carry_eq h J
  rw [heap,index,show 1+5*Q c^(s.length+2)+16*(packed c s*Q c^2+P c*Q c+P c)-1
       = 5*Q c^(s.length+2)+16*(packed c s*Q c^2+P c*Q c+P c) by omega,
    Nat.pow_add]
  grind only

def block (c J : Nat) (b : Bool) := padded (width c) (dc J b)
def encode (c Z J : Nat) (s : Word) :=
  canonical (21*J) ++ s.flatMap (block c J) ++ padded (width c) J ++ padded (width c) Z

theorem block_lt {c J : Nat} (h : 65*J<Q c) (b : Bool) : dc J b<Q c := by
  cases b <;> simp [dc] <;> omega

theorem blocks_length (c J : Nat) (s : Word) :
    (s.flatMap (block c J)).length=width c*s.length := by
  induction s with
  | nil => simp
  | cons b s ih =>
    simp only [List.flatMap_cons,List.length_append,block,padded_length,ih,List.length_cons,Nat.mul_succ]
    omega

theorem value_blocks {c J : Nat} (h : 65*J<Q c) (s : Word) :
    value (s.flatMap (block c J))=dig c J s := by
  induction s with
  | nil => rfl
  | cons b s ih =>
    rw [List.flatMap_cons,value_append,blocks_length,ih,dig,block,value_padded,
        Nat.mod_eq_of_lt (by rw [block_width];exact block_lt h b),Nat.pow_mul,block_width]

theorem length_encode (c Z J : Nat) (s : Word) :
    (encode c Z J s).length=(canonical (21*J)).length+width c*(s.length+2) := by
  simp only [encode,List.length_append,blocks_length,padded_length,Nat.mul_add]
  omega

theorem value_encode {c Z J : Nat} (hc : 0<c) (hj : 65*J<Q c) (hz : Z<Q c) (s : Word) :
    value (encode c Z J s)=heap Z J (index c s) := by
  have hJ : J<Q c := by omega
  rw [encode,value_append,value_append,value_append,blocks_length,value_blocks hj,
      padded_length,padded_length,canonical_value,value_padded,value_padded,
      block_width,Nat.mod_eq_of_lt hJ,Nat.mod_eq_of_lt hz,Nat.pow_mul,block_width,
      exact_digits hc, Nat.pow_add]
  rw [Nat.pow_succ,Nat.pow_one]
  grind only

theorem canonical_encode {c Z J : Nat} (hj : 0<J) (s : Word) :
    Valid (encode c Z J s) := by
  unfold encode
  rw [canonical_positive (by omega : 0<21*J)]
  exact valid_cons _

theorem encoded_heap {c Z J : Nat} (hc : 0<c) (hJ : 0<J)
    (hj : 65*J<Q c) (hz : Z<Q c) (s : Word) :
    canonical (heap Z J (index c s)) = encode c Z J s := by
  rw [←value_encode hc hj hz]
  exact (canonical_encode hJ s).symm

theorem distinct_blocks {c J : Nat} (hJ : 0<J) (hj : 65*J<Q c) :
    block c J false ≠ block c J true := by
  intro e
  unfold block at e
  have e' := congrArg value e
  have e'' : J % Q c = 65*J % Q c := by simpa [dc,value_padded] using e'
  rw [Nat.mod_eq_of_lt (by omega : J<Q c),Nat.mod_eq_of_lt hj] at e''
  omega

end FixedOctal.Block

