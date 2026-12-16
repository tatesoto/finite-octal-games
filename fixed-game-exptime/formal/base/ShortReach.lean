import ShortTiming
import ShortLiteral

/-! Numerical consequences of the physical timing bounds, including the
    actual constants of every board of size 11+2w and all 811-style
    lower-mex witnesses, before any circuit signals are fixed. -/
namespace Octal.Binary.Short.Board.Timing

variable {R C τ d x y k l : Int} {t u s : Shape}

/-- The unshifted marks start strictly after the whole startup zone. -/
theorem Timed.base (p : Timed τ t x) (f : Frame R C τ d) : 4*C < x := by
  have hh := Int.mul_le_mul_of_nonneg_left (minimum t).1
      (show 0 ≤ τ by have := f.scale;omega)
  have := f.scale
  have := f.size
  have := p.below
  omega

theorem Timed.site (p : Timed τ t x) (f : Frame R C τ d) (h : Occurs R C t k) :
    2*C < x+k := by
  have := p.base f
  have := f.scale
  have := f.size
  have := (h.bounds f).1
  unfold towerAdjustment at this
  split at this <;> omega

theorem Timed.before (p : Timed τ t x) (f : Frame R C τ d) (h : single t=true)
    (hk : Occurs R C t k) : x+k < 26*C := by
  have := (hk.bounds f).2.1 h
  have := p.above ((minimum t).2.1 h)
  have := Int.mul_le_mul_of_nonneg_left ((minimum t).2.2.2.2.1 h)
    (show 0 ≤ τ by have := f.scale;omega)
  have := f.size
  have := f.scale
  omega

theorem Timed.after (p : Timed τ t x) (f : Frame R C τ d) (h : single t=false)
    (hk : Occurs R C t k) : 34*C < x+k := by
  have := (hk.bounds f).2.2 (show t ≠ .N by intro q;subst t;contradiction)
  have := p.below
  have := Int.mul_le_mul_of_nonneg_left ((minimum t).2.2.2.2.2 h)
    (show 0 ≤ τ by have := f.scale;omega)
  have := f.size
  have := f.scale
  omega

/-- No permitted split from the initial fixed group reaches a variable rail. -/
theorem fixed_group (f : Frame R C τ d) (px : Timed τ t x) (py : Timed τ u y)
    (hk : Occurs R C t k) (hl : Occurs R C u l) (hs : single t=true)
    (he : y+l+d < x+k) : single u=true := by
  cases hu : single u with
  | true => rfl
  | false =>
    have := px.before f hs hk
    have := py.after f hu hl
    have := f.scale
    have := f.pos
    omega

/-- The nominal singleton test is sufficient even for a negatively
    displaced tower donor. A whole tick is more than the three errors. -/
theorem too_late (f : Frame R C τ d) (px : Timed τ t x) (py : Timed τ u y)
    (hk : Occurs R C t k) (hl : Occurs R C u l)
    (h : tooLate t u = true) : x+k < y+l+d := by
  obtain ⟨hs,hp⟩ := Bool.and_eq_true_iff.mp h
  have htime := of_decide_eq_true hp
  have hm := Int.mul_le_mul_of_nonneg_left
    (show paint start t + towerAdjustment u + 1 ≤ paint start u + 10 by omega)
    (show 0 ≤ τ by have := f.scale;omega)
  simp only [Int.mul_add,Int.mul_one] at hm
  have := px.above ((minimum t).2.1 hs)
  have := py.below
  have := (hk.bounds f).2.1 hs
  have ha := (hl.bounds f).1
  rw [Int.neg_mul] at ha
  have := f.scale
  have := f.split
  omega

theorem timely (f : Frame R C τ d) (px : Timed τ t x) (py : Timed τ u y)
    (hk : Occurs R C t k) (hl : Occurs R C u l)
    (he : y+l+d < x+k) : tooLate t u = false := by
  cases h : tooLate t u with
  | false => rfl
  | true => have := too_late f px py hk hl h;omega

theorem witness_info {v : Nat} (hw : (u,v) ∈ witness t) :
    ready u=true ∧ paint start u+10<paint start t ∧
    donorValue u/4=v/4 ∧ t≠.N := by
  have h := List.all_eq_true.mp (Bool.and_eq_true_iff.mp (ready_ok t)).2 (u,v) hw
  simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
  exact ⟨h.1.1,h.1.2,h.2,by intro hh;subst t;simp [witness,donors] at hw⟩

/-- A designated donor is a guaranteed high type, at the declared site,
    earlier than the actual target minus the splitting cost. -/
theorem reaches (f : Frame R C τ d) (px : Timed τ t x) (py : Timed τ u y)
    (hk : Occurs R C t k) {v : Nat} (hw : (u,v) ∈ witness t) :
    certain u=true ∧ Occurs R C u (chosen R u) ∧
    2*C < y+chosen R u ∧ y+chosen R u+d < x+k := by
  obtain ⟨hr,ht,_,hn⟩ := witness_info hw
  obtain ⟨hc,ho,hl⟩ := ready_site hr f
  refine ⟨hc,ho,py.site f ho,?_⟩
  have hm := Int.mul_le_mul_of_nonneg_left
    (show paint start u+10+1 ≤ paint start t by omega)
    (show 0 ≤ τ by have := f.scale;omega)
  simp only [Int.mul_add,Int.mul_one] at hm
  have := px.below
  have := py.above hr
  have := (hk.bounds f).2.2 hn
  have := f.scale
  have := f.split
  omega

theorem legal_split (f : Frame R C τ d) (px : Timed τ t x) (py : Timed τ u y)
    (hk : Occurs R C t k) {v : Nat} (hw : (u,v) ∈ witness t) :
    ∃ b : Int, 0 < y+chosen R u ∧ 0 < b ∧ y+chosen R u+b+d = x+k := by
  have := reaches f px py hk hw
  have := f.scale
  exact ⟨x+k-(y+chosen R u)-d,by omega,by omega,by omega⟩

namespace Numerical
open Literal
variable (w : Nat)

theorem frame_at {ι : Type} (z : Layout ι) (i : ι) (hi : z.t i=10) :
    Frame z.R z.C z.tick (z.address i) := by
  apply frame_of_layout
  have he := z.time_error ((Norm.atom i).inc (by decide))
  simp only [hi] at he
  exact he

theorem frame :
    Frame (layout w).R (layout w).C (layout w).tick (removal w) :=
  frame_at (layout w) (.fixed .d) rfl

theorem timed (a : Site w) (h : legal a) :
    Timed (layout w).tick a.tag (addr w a) :=
  of_nominal (layout w).tick_positive (time_lower w a h) (time_fixed w a h)
    (addr_time w a h)

/-- The paper's constant a = 10,000 (n₀+5), without changing it to hide
    the growth of the formal sums as the number of gates increases. -/
theorem base_range (a : Site w) (h : legal a) :
    2*(layout w).C < addr w a ∧
    addr w a < (10000*((n₀ w:Int)+5)) * (layout w).C := by
  have := (timed w a h).base (frame w)
  have h0 := (frame w).scale
  refine ⟨by omega,?_⟩
  have hu : time w a + 1 ≤ (10000*((n₀ w:Int)+5))*100 := by
    have := time_upper w a h
    unfold n₀
    omega
  have hz := Int.mul_le_mul_of_nonneg_right hu
    (show 0 ≤ (layout w).tick by omega)
  rw [Int.add_mul,Int.one_mul,Int.mul_comm (time w a),Int.mul_assoc] at hz
  have := (addr_time w a h).2
  change addr w a < (10000*((n₀ w:Int)+5))*(100*(layout w).tick)
  omega

theorem even_stride : ∃ q : Int, (layout w).C=2*q*(layout w).R :=
  ⟨_,(layout w).constants.2⟩

end Numerical
end Octal.Binary.Short.Board.Timing
