import XPlain
import ShortDigits

namespace FixedOctal.Board
open Octal.Binary.Short Octal.Binary.Short.Board Octal.Binary.Short.Board.Literal
open Octal.Binary.Short.Board.Timing
open Moving.Bands StopOctal

theorem no_whole_unmarked {w n : Nat} (h : Unmarked w n)
    (p : (layout w).R<(n:Int)) : ¬Whole w n := by
  rintro (u|⟨a,ha,ha0⟩)
  · omega
  · obtain ⟨i,hi⟩ := (whole_offset w ha0).2.2
    apply h a ha
    rw [show (n:Int)=addr w a+i*(layout w).R by omega,translate_col]

theorem phase_opposite {n : Nat} (h : n<4) : n^^^2<4 ∧ (n^^^2)%2=n%2 ∧ n≠(n^^^2) := by
  have ns : n=0 ∨ n=1 ∨ n=2 ∨ n=3 := by omega
  rcases ns with rfl|rfl|rfl|rfl <;> decide

theorem lab_shift {w : Nat} (S : Signals w) {n n' : Nat} (i : Int)
    (hn : 0<n) (hp : 0<n') (hs : (n':Int)=n+i*(layout w).R) (u : Unmarked w n) :
    lab S n'=lab S n ^^^ (2*(i%2).toNat) := by
  have un : Unmarked w n' := by rw [hs]; exact u.shift i
  rw [lab_regular S hp un,lab_regular S hn u]
  unfold nominal
  rw [hs,Phase.slide (layout w).rpos (layout w).r_even]

set_option maxHeartbeats 2000000 in
theorem regular_window {w n : Nat} (W : Wires w) (S : Signals w) {s : Bool}
    (h : 2*Wires.radius w<n) (u : Unmarked w n) :
    Window (W.rules s) (lab S) (Wires.radius w) (Wires.long w) (Wires.splitAmount w s) n := by
  have rp := (layout w).rpos
  have rr : (Wires.radius w:Int)=(layout w).R := Int.toNat_of_nonneg (by omega)
  have mn := Numerical.period_size w
  have q := Numerical.split_bounds w
  have mp : 0≤Numerical.periodIndex w*(layout w).R := by omega
  have lr : (Wires.long w:Int)=Numerical.periodIndex w*(layout w).R :=
    Int.toNat_of_nonneg mp
  have x := lab_shift S (-1) (by omega : 0<n) (by omega : 0<n-Wires.radius w)
    (by rw [Int.ofNat_sub (by omega),rr]; omega) u
  rw [show (2 * ((-1 : Int) % 2).toNat : Nat)=2 by decide] at x
  have l0 : lab S n<4 := by
    rw [lab_regular S (by omega) u]
    exact (Phase.background_bound _ _ _).1
  have lp := (paint S (low w) (low_lt w) (low_par w)).parity l0
  have b := phase_opposite l0
  refine .plain ⟨l0,by rw [x];exact b.1,lp,by rw [x,b.2.1];exact lp,
    by rw [x];exact b.2.2⟩ ?_ ?_
  · intro e
    have a := lab_shift S (-Numerical.periodIndex w) (by omega : 0<n)
      (by omega : 0<n-Wires.long w) (by rw [Int.ofNat_sub (by omega),lr,Int.neg_mul];omega) u
    rw [a,x,show (-Numerical.periodIndex w)%2=1 by omega]
    rfl
  · rintro (v|v)
    · exact no_whole_unmarked u (by omega) ((W.whole_iff s n).mp v.1)
    · cases s with
      | false =>
        obtain ⟨x,y,hx,hy,hd,p,q₁,q₂,q₃,q₄⟩ := v
        change 0<(0:Nat) at hd
        omega
      | true =>
        have dv : (↑(Wires.splitAmount w true):Int)=removal w := by
          change (↑(removal w).toNat:Int)=removal w
          exact Int.toNat_of_nonneg (by omega)
        exact unmarked_double S (by omega) u dv v

end FixedOctal.Board
