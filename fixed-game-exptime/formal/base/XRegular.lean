import XSignal
import ShortLow
import ShortSlide

namespace FixedOctal.Board
open Octal.Binary.Short Octal.Binary.Short.Board Octal.Binary.Short.Board.Literal

noncomputable def lab {w : Nat} (S : Signals w) := (paint S (low w) (low_lt w) (low_par w)).label

def Unmarked (w : Nat) (n : Int) := ∀ x : Site w, legal x → col w n≠col w (addr w x)

theorem Unmarked.shift {w : Nat} {n : Int} (h : Unmarked w n) (k : Int) :
    Unmarked w (n+k*(layout w).R) := by
  intro a ha
  rw [translate_col]
  exact h a ha

theorem lab_regular {w : Nat} (S : Signals w) {n : Nat} (hn : 0<n)
    (h : Unmarked w n) : lab S n=nominal w n := by
  have p : low w n=nominal w n := by
    rcases low_stable w n hn with u|⟨a,b,_,d⟩
    · exact u
    · exact False.elim (h a b d)
  rw [lab,Paint.unmarked]; exact p
  rintro ⟨z,a,ha,t⟩
  change paintValue S a _=some z at t
  obtain ⟨k,kp,_⟩ := (paintValue_occ S t).rail (Timing.Numerical.even_stride w)
  exact h a ha (same_col w (x:=(n:Int)) (y:=addr w a) (k:=0) (j:=k) (by simp;omega))

theorem lab_phase {w : Nat} (S : Signals w) (b : Nat) (hb : b=1 ∨ b=2) (j : Nat) :
    lab S (b+j*(layout w).R.toNat)=b%2+2*(j%2) := by
  have rp := (layout w).rpos
  have rw := Timing.Numerical.width w
  have rc : ((layout w).R.toNat:Int)=(layout w).R := Int.toNat_of_nonneg (by omega)
  have en : (↑(b+j*(layout w).R.toNat):Int)=b+(j:Int)*(layout w).R := by
    rw [Int.natCast_add,Int.natCast_mul,rc]
  have e : col w b=b := by
    unfold col column
    rw [Int.emod_eq_of_lt (by omega) (by omega)]
    omega
  have u : Unmarked w b := by
    intro a ha
    rw [e]
    have := mark_away w a ha
    omega
  have p : 0<b+j*(layout w).R.toNat := by omega
  rw [lab_regular S p (by rw [en]; exact u.shift j),nominal,en,Phase.slide rp (layout w).r_even]
  have y : Phase.page (layout w).R b=0 := Int.ediv_eq_zero_of_lt (by omega) (by omega)
  have x : Phase.column (layout w).R b=b := e
  have f : J w b=false := by
    rcases hb with rfl|rfl
    · cases h : J w 1
      · rfl
      · have := (column_ledger w).2.2.1 1 h
        contradiction
    · exact (column_ledger w).1
  unfold Phase.background
  rw [x,y,f]
  have q : ((↑j:Int)%2).toNat=j%2 := by omega
  rw [q]
  rcases hb with rfl|rfl <;> rcases Nat.mod_two_eq_zero_or_one j with k|k <;> rw [k] <;> decide

end FixedOctal.Board
