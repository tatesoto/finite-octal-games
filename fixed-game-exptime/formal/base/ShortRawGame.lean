import ShortRawWindow

/-! Full ordinary mex proof for the split-free control.  Its nim-sequence
    is identical for every legal choice of the odd wiring, including
    presence, length or omission of the threshold wire. -/
namespace FixedOctal.Board

open Octal.Binary.Short Octal.Binary.Short.Board Octal.Binary.Short.Board.Literal
open Octal.Binary.Short.Board.Timing.Numerical
open Moving.Bands (Grid Start Tower Cheap)
open StopOctal

variable {w n : Nat}

theorem raw_grid (W : Wires w) :
    Grid (W.rules false) (raw w) (Wires.radius w) (Wires.long w) 0 := by
  apply W.grid false (raw w) (fun _ => raw_parity)
  · exact raw_phase w 1 (.inl rfl)
  · intro j
    simpa using raw_phase w 2 (.inr rfl) j

theorem raw_start (W : Wires w) :
    Moving.Bands.Start (W.rules false) (raw w) (Wires.radius w) := by
  let S := emptySignals w
  have g := lab_start W S false
  have rr := (raw_grid W).wide
  refine ⟨raw_zero w,?_,?_,?_,?_⟩
  · intro n p h e
    rw [raw_early S (by omega)]
    exact g.odd n p h e
  · intro n p h e
    rw [raw_early S (by omega)]
    exact g.even n p h e
  · rw [raw_early S (by omega)]
    exact g.four
  · intro n l h
    rw [raw_early S h,raw_early S (by omega)]
    exact g.next n l h

theorem raw_fill (W : Wires w) (n z : Nat) (h : 4≤z) (k : z<raw w n) :
    Cheap (W.rules false) (raw w) n z := by
  have u := raw_range w n
  have hs := split_bounds w
  have hp := (layout w).rpos
  have hm := period_size w
  have wm : (Wires.long w:Int)=periodIndex w*(layout w).R := Int.toNat_of_nonneg (by omega)
  have c : (n:Int)=crown w := u.2 (by omega)
  have hc := (crown_bounds w).1
  have t := raw_tower (w:=w) (n:=n-Wires.long w) (i:=periodIndex w) (by omega)
    (by rw [Int.ofNat_sub (by omega),wm,c])
  unfold Tower at t
  exact .inr (.inl ⟨Wires.long w,(raw_grid W).step2,by omega,by omega⟩)

theorem raw_direct (W : Wires w) (n : Nat) (h : 4≤raw w n)
    (k : Nat) (l : allow (W.rules false) 1 k) (p : k<n) : raw w n≠raw w (n-k) := by
  have g := raw_grid W
  rcases Nat.mod_two_eq_zero_or_one k with e|e
  · have nb : 2*Wires.radius w<n := by
      by_cases j : n≤2*Wires.radius w
      · have := (raw_start W).small g j
        omega
      · omega
    obtain ⟨a,b⟩ := (raw_window W n nb).apart h
    rcases g.leaps _ l e with v|v
    · rw [v]; exact a
    · rw [v]; exact b
  · intro eq
    have := kept_even (raw_large h)
    have := kept_even (raw_large (show 4≤raw w (n-k) by omega))
    omega

theorem raw_ledger (W : Wires w) :
    Moving.Bands.Paint (W.rules false) (raw w) (Wires.radius w) (Wires.long w) 0 where
  cap := fun n => by have := raw_range w n;omega
  grid := raw_grid W
  start := raw_start W
  avoid := fun n h => ((raw_window W n h).check (raw_grid W) h).1
  furnish := fun n h => ((raw_window W n h).check (raw_grid W) h).2
  fill := fun n z h _ => raw_fill W n z h
  direct := fun n h _ => raw_direct W n h
  disjoint := fun _ _ _ _ _ _ _ h => by omega
  high := fun _ _ _ _ _ _ _ h => by omega
  mixed := fun _ _ _ _ _ _ _ h => by omega

theorem raw_game (W : Wires w) : raw w = game (W.rules false) :=
  (raw_ledger W).bounded (fun n => by have := raw_range w n;omega)

theorem split_free_cap (W : Wires w) :
    (∀ n,game (W.rules false) n≤5) ∧ ∃ n,game (W.rules false) n=5 := by
  rw [←raw_game W]
  refine ⟨fun n => (raw_range w n).1, (crown w).toNat,?_⟩
  have r := (layout w).rpos
  have h := split_bounds w
  have b := (crown_bounds w).1
  have m := period_size w
  have u := raw_tower (w:=w) (n:=(crown w).toNat) (i:=0) (by omega)
    (by rw [Int.zero_mul];omega)
  unfold Tower at u
  omega

end FixedOctal.Board
