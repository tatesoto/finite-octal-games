import XFixed
import ShortKeep

namespace FixedOctal.Board
open Octal.Binary.Short Octal.Binary.Short.Board Octal.Binary.Short.Board.Literal
open Octal.Binary.Short.Board.Timing Numerical
open Moving.Bands

def silent : Shape → Bool
  | .lane .X _ | .lane .padY _ => true
  | _ => false

def silentTests (a b : Shape) : Bool :=
  match trigger a b with
  | none => true
  | some x => !silent x.1

set_option maxHeartbeats 5000000 in
theorem silent_no_fire {w : Nat} {S : Signals w} {a : Site w} {k : Int} {v : Nat}
    (s : silent a.tag=true) (f : Fires S a k v) : False := by
  have h : (shapes.all fun a => shapes.all (silentTests a))=true := by decide +kernel
  have k := List.all_eq_true.mp (List.all_eq_true.mp h _ (all_shapes f.a.tag)) _ (all_shapes f.b.tag)
  simp [silentTests,f.names,s] at k

theorem silent_whole {w : Nat} {S : Signals w} {a : Site w} (i : Int)
    (s : silent a.tag=true) :
    FireAt S a i ↔ WholeAt w a.tag (i*(layout w).R) := by
  constructor
  · rintro (h|f)
    · exact h
    · obtain ⟨f⟩ := f
      exact False.elim (silent_no_fire s f)
  · exact Or.inl

set_option maxHeartbeats 1500000 in
theorem row_X {w : Nat} (S : Signals w) {a : Site w} {t : Role}
    (h : a.tag=.lane .X t) :
    Pattern (periodIndex w) (Active S a)
      (fun j => paired a.tag=true ∧ center (periodIndex w) j) (FireAt S a) := by
  have m := period_size w
  have p : paired a.tag=true := by simp [h,paired]
  have ac : Active S a=ends (periodIndex w) := by
    funext i
    apply propext
    exact active_paired S p i
  rw [ac]
  simpa [p] using propagated m.1 m.2
    (J:=FireAt S a)
    ((silent_whole 0 (by simp [h,silent])).mpr (by exact (whole_X h 0).mpr (.inl rfl)))
    ((silent_whole _ (by simp [h,silent])).mpr (by exact (whole_X h _).mpr (.inr rfl)))
    (fun i u => by
      have k := (silent_whole i (by simp [h,silent])).mp u
      rw [whole_X h i] at k
      rcases k with rfl|rfl
      · exact ⟨by omega,.inl (Int.dvd_zero _)⟩
      · exact ⟨by omega,.inr ⟨1,by omega⟩⟩)

theorem row_pad {w : Nat} (S : Signals w) {a : Site w} {t : Role}
    (h : a.tag=.lane .padY t) :
    Pattern (periodIndex w) (Active S a)
      (fun j => paired a.tag=true ∧ center (periodIndex w) j) (FireAt S a) := by
  have m := period_size w
  have p : paired a.tag=false := by simp [h,paired]
  have ac : Active S a=pad (periodIndex w) := by
    funext i
    apply propext
    exact active_pad S h i
  have fi : FireAt S a=repair (periodIndex w) := by
    funext i
    apply propext
    rw [silent_whole i (by simp [h,silent])]
    exact whole_pad h i
  rw [ac,fi]
  have ee : (fun j => paired a.tag=true ∧ center (periodIndex w) j)=NoneAt := by funext j; simp [p,NoneAt]
  rw [ee]
  exact repaired m.1 m.2

end FixedOctal.Board
