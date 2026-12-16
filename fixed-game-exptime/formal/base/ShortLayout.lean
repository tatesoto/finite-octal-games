import ShortLinear

/-! Concrete separation for the two residue scales. The largest
    primitive ordinal here is l+1; positions j are zero based. -/

namespace Octal.Binary.Short

variable {ι : Type}

structure Layout (ι : Type) where
  last : Nat
  pos : ι → Nat
  inject : ∀ i j, pos i = pos j → i=j
  top : ∀ i, pos i ≤ last
  t : ι → Int
  u : ι → Int
  bit : ι → Int
  ub : ∀ i, 0 ≤ u i ∧ u i < 20000
  bb : ∀ i, 0 ≤ bit i ∧ bit i ≤ 1

namespace Layout

variable (d : Layout ι) {F : Form ι}

def W := cent d.last
def U := 200000000 * d.W
def R := 10000 * d.U
def width := d.W * d.R
def tick := 20000000000000000 * d.width
def C := 100 * d.tick
def gap := 2000000 * d.R
def back (i : ι) := d.last - d.pos i
def hi (i : ι) := cent (d.back i)
def lo (i : ι) := cent (d.pos i)

def address (i : ι) :=
  d.tick*d.t i + (d.gap*d.hi i + (d.U*d.u i + (200*d.lo i + d.bit i)))

/-- Comparison with the expressions in the address table (one-based s). -/
theorem constants :
    d.R = 2*cent ((d.last+1)+5) ∧
    d.C = 2*cent ((d.last+1)+8)*d.R := by
  unfold C tick width R U W
  simp only [show d.last+1+5=d.last+6 by omega,show d.last+1+8=d.last+9 by omega]
  have cs (k : Nat) : cent (d.last+k) = cent k * cent d.last := by
    rw [cent,cent,cent,Nat.pow_add,Int.natCast_mul,Int.mul_comm]
  rw [cs 6,cs 9,show cent 6=1000000000000 by decide,show cent 9=1000000000000000000 by decide]
  simp only [Int.mul_assoc]
  constructor
  · omega
  · omega

theorem wpos : 0 < d.W := cent_pos _
theorem upos : 0 < d.U := by have := d.wpos;unfold U;omega
theorem rpos : 0 < d.R := by have := d.upos;unfold R;omega
theorem wide : d.R ≤ d.width := by
  have h := Int.mul_le_mul_of_nonneg_right (show 1 ≤ d.W by have := d.wpos;omega)
    (show 0 ≤ d.R by have := d.rpos;omega)
  simpa [width] using h

theorem r_even : d.R % 2 = 0 := by unfold R;omega

theorem gap_positive : 0 < d.gap := by have := d.rpos;unfold gap;omega
theorem tick_positive : 0 < d.tick := by have := d.rpos;have := d.wide;unfold tick;omega

theorem reverse_top (i : ι) : d.back i ≤ d.last := Nat.sub_le _ _

theorem reverse_inj (i j : ι) (h : d.back i=d.back j) : i=j := by
  apply d.inject
  have := d.top i
  have := d.top j
  unfold back at h
  omega

def bottom (L : Form ι) := 200*L d.lo + L d.bit

theorem split (h : Norm 38 F) :
    F d.address =
      d.tick*F d.t + (d.gap*F d.hi + (d.U*F d.u + d.bottom F)) := by
  unfold address bottom
  simp only [h.add,h.mul]

theorem small (h : Norm 38 F) : -d.U+4 < d.bottom F ∧ d.bottom F < d.U-4 := by
  have h₁ := h.bound d.lo d.W (by have := d.wpos;omega) (by
    intro i
    exact ⟨by have := cent_pos (d.pos i);have := d.wpos;unfold lo;omega,cent_mono (d.top i)⟩)
  have h₂ := h.bound d.bit 1 (by decide) (by intro i;have := d.bb i;omega)
  have := d.wpos
  unfold bottom U
  omega

theorem phase_range (h : Norm 38 F) :
    -(77*d.R) < d.U*F d.u + d.bottom F ∧ d.U*F d.u + d.bottom F < 77*d.R := by
  have hu := h.bound d.u 20000 (by decide) (by intro i;have := d.ub i;omega)
  have ul := Int.mul_le_mul_of_nonneg_left hu.1 (show 0 ≤ d.U by have := d.upos;omega)
  have ur := Int.mul_le_mul_of_nonneg_left hu.2 (show 0 ≤ d.U by have := d.upos;omega)
  have := d.small h
  unfold R
  omega

theorem spike_range (h : Norm 38 F) :
    -(76000000*d.width) ≤ d.gap*F d.hi ∧ d.gap*F d.hi ≤ 76000000*d.width := by
  have hb := h.bound d.hi d.W (by have := d.wpos;omega) (by
    intro i
    exact ⟨by have := cent_pos (d.back i);have := d.wpos;unfold hi;omega,
      cent_mono (d.reverse_top i)⟩)
  have hv := Int.mul_le_mul_of_nonneg_right hb.1 (show 0 ≤ d.R by have := d.rpos;omega)
  have hw := Int.mul_le_mul_of_nonneg_right hb.2 (show 0 ≤ d.R by have := d.rpos;omega)
  rw [Int.neg_mul,Int.mul_assoc] at hv
  rw [Int.mul_assoc] at hw
  unfold gap width
  rw [Int.mul_assoc,Int.mul_comm d.R (F d.hi)]
  omega

/-- All nominal-time errors are smaller than C/10000. -/
theorem time_error (h : Norm 38 F) :
    -d.tick < 100*(F d.address - d.tick*F d.t) ∧
    100*(F d.address - d.tick*F d.t) < d.tick := by
  rw [d.split h]
  have := d.spike_range h
  have := d.phase_range h
  have := d.wide
  have := d.rpos
  unfold tick
  omega

theorem tick_eq : d.C/100 = d.tick := Int.ediv_eq_of_eq_mul_right (by decide) rfl
theorem u_eq : d.R/10000 = d.U := Int.ediv_eq_of_eq_mul_right (by decide) rfl

theorem high_eq (i : ι) : d.C/cent (d.pos i+1+5) = d.gap*d.hi i := by
  apply Int.ediv_eq_of_eq_mul_right (Int.ne_of_gt (cent_pos _))
  have f (x y : Nat) : cent (x+y) = cent x * cent y := by
    rw [cent,cent,cent,Nat.pow_add,Int.natCast_mul]
  have hw : cent (d.pos i)*cent (d.back i)=d.W := by
    rw [←f,back,Nat.add_sub_of_le (d.top i)]
    rfl
  rw [show d.pos i+1+5=d.pos i+6 by omega,f,show cent 6=1000000000000 by decide]
  unfold gap hi C tick width
  rw [←hw]
  calc
    _ = (100 * 20000000000000000) * (cent (d.pos i) * (cent (d.back i) * d.R)) := by ac_rfl
    _ = (1000000000000 * 2000000) * (cent (d.pos i) * (cent (d.back i) * d.R)) := by rfl
    _ = _ := by ac_rfl

theorem address_eq (i : ι) : d.address i =
    d.t i * (d.C/100) + d.C/cent (d.pos i+1+5) + d.u i * (d.R/10000) +
      2*cent (d.pos i+1) + d.bit i := by
  rw [d.tick_eq,d.u_eq,d.high_eq,cent_succ,Int.mul_comm (d.t i),Int.mul_comm (d.u i)]
  unfold address lo
  omega

private theorem no_multiple {w t : Int} (h : 0 < w)
    (l : -w < w*t) (u : w*t < w) : t=0 := by
  have a := (Int.mul_lt_mul_left h).mp
    (show w*(-1)<w*t by simpa using l)
  have b := (Int.mul_lt_mul_left h).mp
    (show w*t<w*1 by simpa using u)
  omega

theorem coarse (h : Norm 38 F) :
    ∃ k : Int, F d.address = d.R*(2*k) + d.U*F d.u + d.bottom F := by
  refine ⟨10000000000000000*(d.W*F d.t)+1000000*F d.hi,?_⟩
  rw [d.split h]
  unfold tick gap width
  have f : d.W*d.R*F d.t = d.R*(d.W*F d.t) := by ac_rfl
  rw [Int.mul_assoc 20000000000000000,f,Int.mul_assoc 2000000,
    Int.mul_add 2,Int.mul_add d.R,Int.mul_left_comm d.R 2,Int.mul_left_comm d.R 2,
    Int.mul_left_comm d.R 10000000000000000,Int.mul_left_comm d.R 1000000]
  omega

theorem parity (h : Norm 38 F) : F d.address % 2 = F d.bit % 2 := by
  obtain ⟨k,hk⟩ := d.coarse h
  rw [hk]
  unfold R U bottom
  rw [Int.mul_assoc 10000,Int.mul_assoc 200000000 d.W (F d.u)]
  omega

/-- Equality up to four cells modulo the small scale R already forces
    a formal identity. This also excludes columns 1, 2 and 4. -/
theorem separate_column (h : Norm 38 F) (m δ : Int) (a : -4 ≤ δ) (b : δ ≤ 4)
    (e : F d.address = d.R*m+δ) : ∀ v, F v = 0 := by
  obtain ⟨k,hk⟩ := d.coarse h
  have eq : d.U*(10000*(2*k)+F d.u-10000*m) = δ-d.bottom F := by
    rw [Int.mul_sub,Int.mul_add,Int.mul_left_comm d.U 10000,Int.mul_left_comm d.U 10000]
    unfold R at e hk
    rw [Int.mul_assoc 10000] at e hk
    omega
  have F₀ := d.small h
  have ea := no_multiple (t:=10000*(2*k)+F d.u-10000*m) d.upos
    (by rw [eq];omega) (by rw [eq];omega)
  rw [ea,Int.mul_zero] at eq
  have ht := h.bound d.bit 1 (by decide) (by intro i;have := d.bb i;omega)
  have hz : F d.lo = 0 := by unfold bottom at eq;omega
  exact cent_separates h d.inject d.top hz

/-- Equality within 100R modulo C likewise forces a formal identity. -/
theorem separate_block (h : Norm 38 F) (m δ : Int)
    (a : -(100*d.R) ≤ δ) (b : δ ≤ 100*d.R)
    (e : F d.address = d.C*m+δ) : ∀ v, F v = 0 := by
  rw [d.split h,C,Int.mul_assoc 100] at e
  have hu := d.phase_range h
  have hs := d.spike_range h
  have hw := d.wide
  have hr := d.rpos
  have hz := no_multiple (t:=F d.t-100*m) d.tick_positive
    (by rw [Int.mul_sub,Int.mul_left_comm d.tick 100];unfold tick at *;omega)
    (by rw [Int.mul_sub,Int.mul_left_comm d.tick 100];unfold tick at *;omega)
  have ht : d.tick*F d.t=100*(d.tick*m) := by
    rw [show F d.t=100*m by omega,Int.mul_left_comm]
  have hi := no_multiple (t:=F d.hi) d.gap_positive
    (by unfold gap at *;omega) (by unfold gap at *;omega)
  exact cent_separates h d.reverse_inj d.reverse_top hi

end Layout
end Octal.Binary.Short
