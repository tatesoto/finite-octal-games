import XInitial
import XWindow

namespace FixedOctal.Board
open Octal.Binary.Short Octal.Binary.Short.Board Octal.Binary.Short.Board.Literal
open Octal.Binary.Short.Board.Timing Numerical
open Moving.Bands StopOctal

theorem prelong_label {w n : Nat} (S : Signals w) (p : 0<n)
    (h : (n:Int)≤(layout w).C) (u : col w n≠crownCol w) :
    lab S n=nominal w n := by
  have b := (frame w).scale
  have l : lab S n=low w n := by
    apply (paint S (low w) (low_lt w) (low_par w)).unmarked
    rintro ⟨z,t⟩
    have t₀ := (paint S (low w) (low_lt w) (low_par w)).high_past t
    omega
  rw [l,low,ite_eq_right (by omega : n≠0)]
  have no : ¬Center w n := by
    rintro ⟨a,k,ha,_,hk,e⟩
    have m := (base_range w a ha).1
    have g := Int.mul_le_mul_of_nonneg_right hk (show 0≤(layout w).C by omega)
    rw [Int.one_mul] at g
    omega
  rw [ite_eq_right no]
  have no : ¬EarlyQ w n := by
    rintro ⟨i,_,e⟩
    exact u (crown_rail_col e)
  rw [ite_eq_right no]

theorem prelong_window {w n : Nat} (W : Wires w) (S : Signals w) (s : Bool)
    (h : 2*Wires.radius w<n) (q : n≤Wires.long w)
    (u : col w n≠crownCol w) :
    Window (W.rules s) (lab S) (Wires.radius w) (Wires.long w) (Wires.splitAmount w s) n := by
  have rp := (layout w).rpos
  have b := (frame w).scale
  have rr : (Wires.radius w:Int)=(layout w).R := Int.toNat_of_nonneg (by omega)
  have mw := split_bounds w
  have lr : (Wires.long w:Int)=periodIndex w*(layout w).R := Int.toNat_of_nonneg (by omega)
  have hn : (n:Int)≤(layout w).C := by omega
  have prev : (↑(n-Wires.radius w):Int)=n+(-1:Int)*(layout w).R := by
    rw [Int.ofNat_sub (by omega),rr];omega
  have u' : col w (n-Wires.radius w:Nat)≠crownCol w := by rw [prev,translate_col];exact u
  have a := prelong_label S (by omega : 0<n) hn u
  have c := prelong_label S (by omega : 0<n-Wires.radius w) (by omega) u'
  have lp : lab S (n-Wires.radius w)=lab S n^^^2 := by
    rw [a,c]
    unfold nominal
    rw [prev,Phase.slide rp (layout w).r_even]
    rfl
  have al : lab S n<4 := by rw [a];exact (Phase.background_bound _ _ _).1
  have na := phase_opposite al
  have pa := (paint S (low w) (low_lt w) (low_par w)).parity al
  refine .plain ⟨al,by rw [lp];exact na.1,pa,by rw [lp,na.2.1];exact pa,by rw [lp];exact na.2.2⟩
    (fun z => by omega) ?_
  rintro (⟨v,_⟩|⟨x,y,_,_,d0,e,hx,_,_,_⟩)
  · rcases (W.whole_iff s n).mp v with w|⟨t,ht,wt⟩
    · omega
    · have f := (whole_offset w wt).1
      have g := (timed w _ ht).base (frame w)
      omega
  · have large := (paint S (low w) (low_lt w) (low_par w)).high_past
      ((paint S (low w) (low_lt w) (low_par w)).label_high hx)
    omega

end FixedOctal.Board
