import XMarked
import XCells
import XWindow

namespace FixedOctal.Board
open Octal.Binary.Short Octal.Binary.Short.Board Octal.Binary.Short.Board.Literal
open Octal.Binary.Short.Board.Timing Numerical
open Moving.Bands StopOctal

theorem pair_low_on_line {w n : Nat} {a : Site w} {i : Int} (ha : legal a)
    (e : (n:Int)=addr w a+i*(layout w).R) (nn : a.tag≠.N) :
    PairLow (defaultLow a.tag) (defaultLow a.tag^^^2) n := by
  have m := background_req w .base a a _ ha ha (.base nn)
  change Phase.background (layout w).R (J w) (addr w a)=defaultLow a.tag at m
  have lim := Phase.background_bound (layout w).R (J w) (addr w a)
  rw [m] at lim
  have o := phase_opposite lim.1
  have ph : (i*(layout w).R)%2=0 := by rw [Int.mul_emod,(layout w).r_even,Int.mul_zero];decide
  have pa : defaultLow a.tag%2=n%2 := by have := lim.2;omega
  exact ⟨lim.1,o.1,pa,o.2.1.trans pa,o.2.2⟩

def FireAt {w : Nat} (S : Signals w) (c : Site w) (i : Int) : Prop :=
    WholeAt w c.tag (i*(layout w).R) ∨
    Nonempty (Fires S c (i*(layout w).R) (defaultLow c.tag))

theorem marked_window {w n : Nat} (W : Wires w) (S : Signals w)
    {a : Site w} {i : Int} (ha : legal a) (e : (n:Int)=addr w a+i*(layout w).R)
    (h : Wires.long w<n) (off : col w n≠crownCol w)
    (pat : Pattern (periodIndex w) (Active S a)
      (fun j => paired a.tag=true ∧ center (periodIndex w) j) (FireAt S a)) :
    Window (W.rules true) (lab S) (Wires.radius w) (Wires.long w) (Wires.splitAmount w true) n := by
  have r := (layout w).rpos
  have ww := (frame w).scale
  have rr : (Wires.radius w:Int)=(layout w).R := Int.toNat_of_nonneg (by omega)
  have mon := split_bounds w
  have lr : (Wires.long w:Int)=periodIndex w*(layout w).R := Int.toNat_of_nonneg (by omega)
  have c : col w n=col w (addr w a) := by rw [e,translate_col]
  have bo := pair_low_on_line ha e (off_crown ha c off)
  have np : 0<n := by omega
  have p₁ : 0<n-Wires.radius w := by omega
  have p₂ : 0<n-Wires.long w := by omega
  have el : (↑(n-Wires.radius w):Int)=addr w a+(i-1)*(layout w).R := by
    rw [Int.ofNat_sub (by omega),rr,Int.sub_mul,Int.one_mul];omega
  have er : (↑(n-Wires.long w):Int)=addr w a+(i-periodIndex w)*(layout w).R := by
    rw [Int.ofNat_sub (by omega),lr,Int.sub_mul];omega
  have of₁ : col w (n-Wires.radius w:Nat)≠crownCol w := by
    rw [el,translate_col,←c];exact off
  have of₂ : col w (n-Wires.long w:Nat)≠crownCol w := by
    rw [er,translate_col,←c];exact off
  refine .column pat h bo ?_ (lab_cell S np ha e off) (lab_cell S p₁ ha el of₁)
    (lab_cell S p₂ ha er of₂) ?_
  · have hw : (n:Int)-addr w a=i*(layout w).R := by omega
    refine ⟨?_,?_,?_⟩
    · intro hp
      have t := (marked_hook W S ha c off (by omega) bo.first bo.parity hp).2
      rw [hw] at t
      exact t
    · intro hp
      exact bo.apart ((marked_hook W S ha c off (by omega) bo.second bo.other hp).1.symm)
    · rintro (hw₀|hf)
      · have d := (whole_default hw₀)
        rw [←hw] at hw₀
        exact .inl ⟨(W.whole_iff true n).mpr ((whole_iff_at w (by omega) a ha c).mpr hw₀),d⟩
      · have hd : (↑(Wires.splitAmount w true):Int)=removal w := by
          change (↑(removal w).toNat:Int)=removal w
          exact Int.toNat_of_nonneg (by omega)
        have sd : allow (W.rules true) 2 (Wires.splitAmount w true) :=
          (W.split_iff true _).mpr ⟨rfl,hd⟩
        obtain ⟨hf⟩ := hf
        exact (hw.symm ▸ hf : Fires S a ((n:Int)-addr w a) (defaultLow a.tag)).low_option sd hd
  · intro p
    rw [default_center_par p.1]
    have b : 0≤(Octal.Binary.Short.Board.paint par a.tag%2).toNat ∧
        (Octal.Binary.Short.Board.paint par a.tag%2).toNat<2 := by omega
    have h : (Octal.Binary.Short.Board.paint par a.tag%2).toNat=0 ∨
       (Octal.Binary.Short.Board.paint par a.tag%2).toNat=1 := by omega
    rcases h with h|h <;> rw [h] <;> decide

end FixedOctal.Board
