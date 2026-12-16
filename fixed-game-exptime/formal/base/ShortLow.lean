import ShortBridge
import ShortGeometry

/-! The concrete low background and its only altered columns.
    Equality of marks and displacements is checked later at the point of use. -/
namespace FixedOctal.Board
open Octal.Binary.Short Octal.Binary.Short.Board Octal.Binary.Short.Board.Literal
open Octal.Binary.Short.Board.Timing

def paired : Shape → Bool
  | .lane .X _ | .lane .Y _ | .lane .U (.fixed .master) => true
  | _ => false

def Changed (s : Shape) : Prop := s=.Q ∨ paired s=true

def Center (w n : Nat) : Prop :=
  ∃ (z : Site w) (k : Int), legal z ∧ paired z.tag=true ∧ 1≤k ∧
    (n:Int)=addr w z-(layout w).R+k*(layout w).C

def EarlyQ (w n : Nat) : Prop :=
  ∃ i : Int, Numerical.periodIndex w+1 < i ∧
    (n:Int)=Numerical.crown w-i*(layout w).R

noncomputable def nominal (w n : Nat) : Nat :=
  Phase.background (layout w).R (J w) n

noncomputable def low (w n : Nat) : Nat := by
  classical
  exact if n=0 then 0 else if Center w n then n%2
    else if EarlyQ w n then nominal w n ^^^ 2 else nominal w n

def StableLow (w : Nat) (l : Nat → Nat) : Prop :=
  ∀ n : Nat, 0<n → l n=nominal w n ∨
    ∃ z : Site w, legal z ∧ Changed z.tag ∧ col w n=col w (addr w z)

theorem xor_two {a : Nat} (h : a<4) :
    (a^^^2)<4 ∧ (a^^^2)%2=a%2 ∧ (a^^^2)≠a := by
  have : a=0 ∨ a=1 ∨ a=2 ∨ a=3 := by omega
  rcases this with rfl|rfl|rfl|rfl <;> decide

theorem nominal_spec (w n : Nat) :
    nominal w n < 4 ∧ nominal w n%2=n%2 := by
  obtain ⟨hu,hp⟩ := Phase.background_bound (layout w).R (J w) n
  exact ⟨hu,hp.trans (by omega)⟩

theorem low_spec (w n : Nat) :
    low w n < 4 ∧ low w n%2=n%2 := by
  obtain ⟨hu,hp⟩ := nominal_spec w n
  have := xor_two hu
  unfold low
  split
  · omega
  split
  · omega
  split <;> omega

theorem low_lt (w n : Nat) : low w n<4 := (low_spec w n).1
theorem low_par (w n : Nat) : low w n%2=n%2 := (low_spec w n).2

theorem center_col {w n : Nat} (h : Center w n) :
    ∃ z : Site w, legal z ∧ paired z.tag=true ∧ col w n=col w (addr w z) := by
  obtain ⟨z,k,hz,hp,_,he⟩ := h
  refine ⟨z,hz,hp,?_⟩
  have hn : (n:Int) = addr w z+(k*(Numerical.periodIndex w+1)-1)*(layout w).R := by
    rw [Numerical.span, ←Int.mul_assoc] at he
    rw [Int.sub_mul, Int.one_mul]
    omega
  rw [hn,translate_col]

theorem earlyQ_col {w n : Nat} (h : EarlyQ w n) :
    col w n = col w (Numerical.crown w) := by
  obtain ⟨i,_,he⟩ := h
  rw [he,Int.sub_eq_add_neg,←Int.neg_mul,translate_col]

theorem low_stable (w : Nat) : StableLow w (low w) := by
  intro n hn
  rw [low, ite_eq_right (by omega : n ≠ 0)]
  split
  · rename_i h
    obtain ⟨z,hz,hp,e⟩ := center_col h
    exact .inr ⟨z,hz,.inr hp,e⟩
  split
  · rename_i h
    exact .inr ⟨⟨.Q,none,none⟩,⟨rfl,rfl⟩,.inl rfl,earlyQ_col h⟩
  exact .inl rfl

end FixedOctal.Board
