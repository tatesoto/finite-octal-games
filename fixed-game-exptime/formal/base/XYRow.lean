import XMarkedWindow
import ShortKeep
import ShortFlow
import XPairFire

namespace FixedOctal.Board
open Octal.Binary.Short Octal.Binary.Short.Board Octal.Binary.Short.Board.Literal
open Octal.Binary.Short.Board.Timing Numerical
open Moving.Bands Direct

def yTarget (a b : Shape) : Bool :=
  match trigger a b with
  | some (.lane .Y r,_) => decide ((a=.lane .padY r ∧ b=.Q) ∨ (b=.lane .padY r ∧ a=.Q))
  | _ => true

set_option maxHeartbeats 5000000 in
theorem y_trigger {a b : Shape} {t : Role} {v : Nat} (h : trigger a b=some (.lane .Y t,v)) :
    (a=.lane .padY t ∧ b=.Q) ∨ (b=.lane .padY t ∧ a=.Q) := by
  have u : (shapes.all fun a => shapes.all (yTarget a))=true := by decide +kernel
  have k := List.all_eq_true.mp (List.all_eq_true.mp u a (all_shapes a)) b (all_shapes b)
  simpa [yTarget,h] using k

theorem fire_Y {w : Nat} (S : Signals w) (t : Port w) (i : Int) :
    FireAt S (lane w .Y t) i ↔ pad (periodIndex w) i := by
  let a := lane w .Y t
  let b := lane w .padY t
  let q : Site w := ⟨.Q,none,none⟩
  have eq : b.tag=.lane .padY (mode w t) := lane_tag _ _ _
  have ea : a.tag=.lane .Y (mode w t) := lane_tag _ _ _
  have c (x : Site w) (k : Int) (hx : x.tag=.lane .padY (mode w t))
      (hh : Occurs (layout w).R (layout w).C x.tag k) :
      k=0 ∨ k=(layout w).C-2*(layout w).R := by rwa [hx] at hh
  have cz (x : Site w) (k : Int) (hx : x.tag=.Q)
      (hh : Occurs (layout w).R (layout w).C x.tag k) : k=0 := by rwa [hx] at hh
  constructor
  · rintro (h|f)
    · rw [ea] at h
      contradiction
    · obtain ⟨f⟩ := f
      have ti := f.time
      have ha := paintValue_occ S f.ap
      have hb := paintValue_occ S f.bp
      have fv : trigger f.a.tag f.b.tag=some (.lane .Y (mode w t),defaultLow (.lane .Y (mode w t))) := by
        simpa only [lane_tag] using f.names
      have ht := y_trigger fv
      have pad0 : i*(layout w).R=0 ∨ i*(layout w).R=(layout w).C-2*(layout w).R := by
        rcases ht with ⟨ha0,hb0⟩|⟨hb0,ha0⟩
        · have := cz _ _ hb0 hb
          rcases c _ _ ha0 ha with y|y <;> omega
        · have := cz _ _ ha0 ha
          rcases c _ _ hb0 hb with y|y <;> omega
      rwa [page_zero,page_pad] at pad0
  · intro h
    have k : i*(layout w).R=0 ∨ i*(layout w).R=(layout w).C-2*(layout w).R := by
      rwa [page_zero,page_pad]
    have pb : paintValue S b (i*(layout w).R)=some 4 := by
      rw [pv_iff,eq]
      exact ⟨k,by simp [potential,eq]⟩
    have pq : paintValue S q 0=some 5 := by
      rw [pv_iff]
      exact ⟨rfl,rfl⟩
    have r : trigger b.tag q.tag=some (a.tag,defaultLow a.tag) := by
      rw [ea,eq]
      change trigger (.lane .padY (mode w t)) .Q=some (.lane .Y (mode w t),_)
      cases t with
      | key k => cases k <;> rfl
      | prim _ | aux _ => rfl
    have z : defaultLow a.tag=(4^^^5) := by
      rw [ea]
      cases t with
      | key k => cases k <;> rfl
      | prim _ | aux _ => rfl
    have mp : a.primary=b.primary := by cases t <;> rfl
    have ma : a.auxiliary=b.auxiliary := by cases t <;> rfl
    have f := fire_of_pair (lane_legal w .Y t) (lane_legal w .padY t) (by exact ⟨rfl,rfl⟩ : legal q) r
      (⟨.inr rfl,by cases t <;> rfl⟩ : Merge b.primary q.primary a.primary)
      (⟨.inr rfl,by cases t <;> rfl⟩ : Merge b.auxiliary q.auxiliary a.auxiliary) pb pq z
    rw [Int.add_zero] at f
    exact .inr ⟨f⟩

theorem row_Y {w : Nat} (S : Signals w) {a : Site w} {r : Role}
    (ha : legal a) (h : a.tag=.lane .Y r) :
    Pattern (periodIndex w) (Active S a)
      (fun j => paired a.tag=true ∧ center (periodIndex w) j) (FireAt S a) := by
  obtain ⟨t,rfl⟩ := lane_of_tag ha h
  have p : paired (lane w .Y t).tag=true := by simp [lane_tag,paired]
  have ac : Active S (lane w .Y t)=ends (periodIndex w) := by
    funext i
    exact propext (active_paired S p i)
  have m := period_size w
  rw [ac]
  have kt : ∀ i,FireAt S (lane w .Y t) i↔pad (periodIndex w) i := fire_Y S t
  simp only [p,true_and]
  refine propagated m.1 m.2 ((kt 0).mpr (.inl rfl)) ((kt _).mpr (.inr rfl)) ?_
  intro i u
  rcases (kt i).mp u with a|a
  · subst i;exact ⟨by omega,.inl (Int.dvd_zero _)⟩
  · subst i;exact ⟨by omega,.inr ⟨1,by omega⟩⟩

end FixedOctal.Board
