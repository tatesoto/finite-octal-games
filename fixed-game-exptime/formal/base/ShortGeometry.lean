import ShortOdd

/-! Exact size and parities of the split, long step and crown.
    Note that d is *smaller* than mR, since mR=C-R. Late whole
    removals lie in a single envelope even in the tower and on the
    extra pY position that is not high. -/
namespace Octal.Binary.Short.Board.Timing.Numerical
open Literal

variable (w : Nat)

def periodIndex : Int := 2*cent ((layout w).last+1+8)-1
def origin : Int := 10000*((n₀ w:Int)+5)
def crown : Int := addr w ⟨.Q,none,none⟩
def crownCol : Int := col w (crown w)

theorem width : 6 ≤ (layout w).R := by
  have h := (layout w).upos
  unfold Layout.R
  omega

theorem period_size : 5 ≤ periodIndex w ∧ periodIndex w%2=1 := by
  have hm := cent_mono (show 1 ≤ (layout w).last+1+8 by omega)
  rw [show cent 1=100 by decide] at hm
  unfold periodIndex
  omega

theorem span : (layout w).C = (periodIndex w+1)*(layout w).R := by
  simp only [periodIndex,Int.sub_add_cancel]
  exact (layout w).constants.2

theorem span_radix : (layout w).C=4*cent (4*n₀ w+47) := by
  obtain ⟨h₁,h₂⟩ := (layout w).constants
  rw [h₂,h₁]
  have h₃ : 4*n₀ w+47=((layout w).last+1+8)+((layout w).last+1+5) := by
    change 4*n₀ w+47=(last w+1+8)+(last w+1+5)
    unfold last
    omega
  have hp (u v : Nat) : cent (u+v)=cent u*cent v := by
    rw [cent,cent,cent,Nat.pow_add,Int.natCast_mul]
  rw [h₃,hp ((layout w).last+1+8) ((layout w).last+1+5),show (4:Int)=2*2 by decide]
  ac_rfl

theorem long_exact :
    periodIndex w * (layout w).R=(layout w).C-(layout w).R ∧
    (periodIndex w-1) * (layout w).R=(layout w).C-2*(layout w).R := by
  have h := span w
  rw [Int.add_mul,Int.one_mul] at h
  rw [Int.sub_mul,Int.one_mul]
  omega

theorem split_bounds :
    2*(layout w).R < removal w ∧
    removal w < periodIndex w * (layout w).R ∧
    periodIndex w * (layout w).R < (layout w).C ∧ removal w % 2 = 1 := by
  have f := frame w
  have := f.pos
  have := f.wide
  have := f.split
  have := f.size
  have := long_exact w
  have ho : removal w % 2=1 :=
    (layout w).parity ((Norm.atom (Atom.fixed .d : Name w)).inc (by decide))
  omega

private theorem crown_aux {R C τ d y : Int} (f : Frame R C τ d)
    (p : Timed τ .Q y) (he : y%2=0) (hl : 4<column R y) (hr : R%2=0) :
    4*C < y ∧ y < 6*C ∧ y%2=0 ∧ column R y%2=0 ∧
    4<column R y ∧ column R y≤R := by
  have low := p.base f
  have h := p.above rfl
  rw [show paint start .Q=500 by decide] at h
  have c := f.size
  have hp := f.scale
  have hu : column R y ≤ R := by
    have := Int.emod_lt_of_pos (y-1) f.pos
    unfold column
    omega
  have hj := rejoin R y
  have hc : (R*page R y)%2=0 := by
    rw [Int.mul_emod,hr,Int.zero_mul];decide
  omega

theorem crown_bounds :
    4*(layout w).C < crown w ∧ crown w < 6*(layout w).C ∧
    crown w%2=0 ∧ crownCol w%2=0 ∧ 4<crownCol w ∧ crownCol w≤(layout w).R := by
  let a : Site w := ⟨.Q,none,none⟩
  have ha : legal a := ⟨rfl,rfl⟩
  have he : addr w a % 2=0 :=
    (mark_parity w a ha).trans (show paint par .Q%2=0 by decide)
  exact crown_aux (frame w) (timed w a ha) he (mark_away w a ha) (layout w).r_even

theorem origin_size : 4≤origin w := by unfold origin;omega

theorem origin_span : 4*(layout w).C ≤ origin w*(layout w).C :=
  Int.mul_le_mul_of_nonneg_right (origin_size w)
    (Int.le_of_lt (frame w).scale.2.1)

/-- This covers fixed marks, all downward whole removals on Q, and
    both positive offsets (m-1)R and mR on the required pads. -/
theorem late_bounds {i : Int} {a : Site w} (ha : legal a)
    (lo : -(2*(layout w).C) ≤ i) (hi : i ≤ (layout w).C) :
    removal w < addr w a+i ∧ addr w a+i < 2*(origin w*(layout w).C) := by
  have := (timed w _ ha).base (frame w)
  have := (frame w).scale
  have := origin_span w
  have hu : addr w a<origin w*(layout w).C := (base_range w a ha).2
  omega

/-- Explicit equivalence with the paper's finite range 3 through 2m+1. -/
theorem tower_range {i : Int} :
    i*(layout w).R < 2*(layout w).C ↔ i ≤ 2*periodIndex w+1 := by
  rw [span,←Int.mul_assoc,Int.mul_lt_mul_right (layout w).rpos]
  omega

theorem tower_nat {k : Int} :
    Tower (layout w).R (layout w).C k ↔
      ∃ j : Nat, 3≤j ∧ j≤2*(periodIndex w).toNat+1 ∧ j%2=1 ∧ k=-((j:Int)*(layout w).R) := by
  have := period_size w
  constructor
  · rintro ⟨i,p,q,r,h⟩
    rw [tower_range] at q
    refine ⟨i.toNat,by omega,by omega,by omega,?_⟩
    rw [Int.toNat_of_nonneg (by omega)]
    exact h
  · rintro ⟨j,p,q,r,h⟩
    exact ⟨j,by omega,(tower_range w).mpr (by omega),by omega,h⟩

end Octal.Binary.Short.Board.Timing.Numerical
