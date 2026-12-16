import ShortProtect
import ShortContacts

/-! An odd step of length less than 2R cannot go from a high site to
    a high site. Ordinary displacements stay close modulo C. For a tower,
    whose offset can instead be nearly 2C, use nominal time and parity. -/
namespace Octal.Binary.Short.Board.Timing

variable {R C τ d x y k l : Int} {t u : Shape}

theorem Occurs.even (h : Occurs R C t k) (re : R%2=0)
    (cc : ∃ q : Int, C=2*q*R) : k%2=0 := by
  obtain ⟨z,rfl,_⟩ := h.rail cc
  rw [Int.mul_emod,re,Int.mul_zero];decide

theorem Occurs.near (h : Occurs R C t k) (hn : t≠.N) (hr : 0<R) :
    ∃ i : Int, C*i-2*R ≤ k ∧ k ≤ C*i := by
  have hk := (h.range.resolve_left fun p => hn p.1).2.1
  rcases hk with ⟨i,_,rfl⟩|⟨i,_,rfl⟩ <;>
    exact ⟨i,by rw [Int.mul_comm i C];omega⟩

theorem tower_before (f : Frame R C τ d) (p : Timed τ .N x)
    (h : Occurs R C .N k) : x+k < 6*C := by
  have := (h.bounds f).2.1 rfl
  have hx := p.above rfl
  have hp : paint start .N = 500 := by decide
  rw [hp] at hx
  have := f.size
  have := f.scale
  omega

theorem odd_after (f : Frame R C τ d) (p : Timed τ t x)
    (h : Occurs R C t k) (ha : paint par t % 2=1) : 10*C < x+k := by
  have hn : t ≠ .N := by intro e;subst t;contradiction
  have := (h.bounds f).2.2 hn
  have := p.below
  have := Int.mul_le_mul_of_nonneg_left ((minimum t).2.2.2.1 ha)
    (show 0 ≤ τ by have := f.scale;omega)
  have := f.size
  have := f.scale
  omega

/-- The nominal pair of tower or odd high has ample slack. -/
private theorem tower_far (f : Frame R C τ d) (px : Timed τ .N x)
    (py : Timed τ u y) (hk : Occurs R C .N k) (hl : Occurs R C u l)
    (hx : x%2=paint par .N%2) (hy : y%2=paint par u%2)
    (hxy : (x-y)%2=1) : x+k + 2*R < y+l := by
  have hn : paint par .N%2=0 := by decide
  have := tower_before f px hk
  have := odd_after f py hl (by omega)
  have := f.scale
  omega

private theorem odd_separated (f : Frame R C τ d) (px : Timed τ t x)
    (py : Timed τ u y) (hk : Occurs R C t k) (hl : Occurs R C u l)
    (hx : x%2=paint par t%2) (hy : y%2=paint par u%2)
    (hxy : (x-y)%2=1)
    (hn : ∀ i : Int, -100*R ≤ x-y-C*i → x-y-C*i ≤ 100*R → x=y) :
    ¬(-2*R < x+k-(y+l) ∧ x+k-(y+l) < 2*R) := by
  intro h
  have := f.pos
  by_cases ht : t=.N
  · subst t
    have := tower_far f px py hk hl hx hy hxy
    omega
  by_cases hu : u=.N
  · subst u
    have := tower_far f py px hl hk hy hx (by omega)
    omega
  obtain ⟨i,hi⟩ := hk.near ht f.pos
  obtain ⟨j,hj⟩ := hl.near hu f.pos
  have := hn (j-i) (by rw [Int.mul_sub];omega) (by rw [Int.mul_sub];omega)
  omega

namespace Numerical
open Literal
variable (w : Nat)

theorem short_odd {a b : Site w} (ha : legal a) (hb : legal b)
    (hk : Occurs (layout w).R (layout w).C a.tag k)
    (hl : Occurs (layout w).R (layout w).C b.tag l)
    (ho : (addr w a+k-(addr w b+l))%2=1) :
    ¬(-2*(layout w).R < addr w a+k-(addr w b+l) ∧
      addr w a+k-(addr w b+l) < 2*(layout w).R) := by
  have he := hk.even (layout w).r_even (even_stride w)
  have hf := hl.even (layout w).r_even (even_stride w)
  apply odd_separated (frame w) (timed w a ha) (timed w b hb) hk hl
    (mark_parity w a ha) (mark_parity w b hb) (by omega)
  intro i h₁ h₂
  have e := (layout w).separate_block
    (((markNorm a ha).minus (markNorm b hb)).inc (by decide))
    i (addr w a-addr w b-(layout w).C*i) (by omega) h₂
    (show addr w a - addr w b = (layout w).C*i+
        (addr w a-addr w b-(layout w).C*i) by omega)
  exact Int.eq_of_sub_eq_zero (e (layout w).address)

/-- Stronger nonoverlap for the two distinct formal rows N,Q on their
    one shared column. Useful when building the book of all candidates. -/
theorem high_unique {a b : Site w} (ha : legal a) (hb : legal b)
    (hk : Occurs (layout w).R (layout w).C a.tag k)
    (hl : Occurs (layout w).R (layout w).C b.tag l)
    (ho : addr w a+k=addr w b+l) : a=b ∧ k=l := by
  obtain ⟨i,hi,ip⟩ := hk.rail (even_stride w)
  obtain ⟨j,hj,jp⟩ := hl.rail (even_stride w)
  have col_eq := same_col w (k:=i) (j:=j) (x:=addr w a) (y:=addr w b)
    (by rw [←hi,←hj,ho])
  have hc := col_value w a b ha hb col_eq
  have haddr : addr w a=addr w b :=
    hc (fun t => (layout w).address (.fixed t))
      (fun u v => (layout w).address (.prim u v))
      (fun u v => (layout w).address (.aux u v))
  have e : i=j := Int.eq_of_mul_eq_mul_right (Int.ne_of_gt (layout w).rpos) (by omega)
  have et : eta a.tag=eta b.tag := by rw [←ip,←jp,e]
  obtain ⟨hs,hp,hq⟩ := mark_unique ha hb hc
  have same (s t : Shape) (x : physical s=physical t) (y : eta s=eta t) : s=t := by
    have n (r : Shape) (hr : r≠.N) : physical r=r := by cases r <;> first | rfl | contradiction
    have z (r : Shape) (hr : r≠.N) : eta r=0 := by cases r <;> first | rfl | contradiction
    by_cases a : s=.N <;> by_cases b : t=.N
    · exact a.trans b.symm
    · rw [a,z t b] at y;contradiction
    · rw [b,z s a] at y;contradiction
    · rwa [n s a,n t b] at x
  exact ⟨row_eq (same _ _ hs et) hp hq,by omega⟩

end Numerical
end Octal.Binary.Short.Board.Timing
