import XDPE

/-! Exact preprocessing for constant-width binary block encodings.
Each cell of the wrapper tape stores one fixed packet of target cells.
The target head offset is part of the finite control. -/
set_option autoImplicit false
namespace FixedOctal.Packet
open StopOctal Steps Listed FixedOctal Bits Standard Tape

structure Format where
  K : Nat
  front : Word
  data : Bool → Word
  trail : Word
  pos : 0<front.length
  fits : front.length≤K
  exactData : ∀ b,(data b).length=K
  exactTrail : trail.length=K

variable (A : Format)

def encode (w : Word) := A.front ++ w.flatMap A.data ++ A.data false ++ A.trail

theorem length_encode (w : Word) : (encode A w).length = A.front.length+A.K*(w.length+2) := by
  have aux : (w.flatMap A.data).length=A.K*w.length := by
    induction w with
    | nil => simp
    | cons b w ih =>
      simp only [List.flatMap_cons,List.length_append,List.length_cons,ih,A.exactData,Nat.mul_succ]
      omega
  simp only [encode,List.length_append,A.exactData,A.exactTrail,aux,Nat.mul_add]
  omega

def octal (c Z J : Nat) (hc : 0<c) (hj : 65*J<Block.Q c) : Format where
  K := Block.width c
  front := canonical (21*J)
  data := Block.block c J
  trail := padded (Block.width c) Z
  pos := by unfold canonical;split <;> simp
  fits := Table.canonical_size (by unfold Block.width;omega)
    (by rw [Block.block_width];omega)
  exactData _ := padded_length ..
  exactTrail := padded_length ..

theorem octal_eq (c Z J : Nat) (hc : 0<c) (hj : 65*J<Block.Q c) :
    encode (octal c Z J hc hj) = Block.encode c Z J := rfl

def slot (p : Int) (j : Fin A.K) : Int :=
  p*(A.K:Int) + j.val + A.front.length

theorem positive : 0<A.K := Nat.lt_of_lt_of_le A.pos A.fits

theorem before {p q : Int} (hp : p<q) (j k : Fin A.K) :
    slot A p j < slot A q k := by
  have a := Int.mul_le_mul_of_nonneg_right (show p+1≤q by omega)
    (show 0≤(A.K:Int) by omega)
  rw [Int.add_mul,Int.one_mul] at a
  unfold slot
  omega

theorem slot_inj {p q : Int} {j k : Fin A.K} :
    slot A p j = slot A q k ↔ p=q ∧ j=k := by
  constructor
  · intro h
    have e : p=q := by
      rcases Int.lt_trichotomy p q with x | x | x
      · have := before A x j k;omega
      · exact x
      · have := before A x k j;omega
    subst q
    unfold slot at h
    exact ⟨rfl,Fin.ext (by omega)⟩
  · rintro ⟨rfl,rfl⟩;rfl

def first : Fin A.K := ⟨A.K-A.front.length,by have := A.pos;have := A.fits;omega⟩
def low : Fin A.K := ⟨0,positive A⟩
def high : Fin A.K := ⟨A.K-1,by have := positive A;omega⟩

theorem origin : slot A (-1) (first A)=0 := by
  have := A.fits
  simp [slot,first]
  omega

def advance (j : Fin A.K) : Move → Fin A.K × Move
  | .stay => (j,.stay)
  | .right => if h : j.val+1<A.K then (⟨j.val+1,h⟩,.stay) else (low A,.right)
  | .left => if h : j.val=0 then (high A,.left)
      else (⟨j.val-1,by omega⟩,.stay)

theorem slide (p : Int) (j : Fin A.K) (m : Move) :
    slot A (p+delta (advance A j m).2) (advance A j m).1 = slot A p j + delta m := by
  have := positive A
  cases m with
  | stay => simp [slot,advance,delta]
  | right =>
    rw [advance]
    split <;> simp [slot,low,delta,Int.add_mul] <;> omega
  | left =>
    rw [advance]
    split <;> simp [slot,high,delta,Int.add_mul] <;> omega

end FixedOctal.Packet
