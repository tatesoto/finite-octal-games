import ShortLiteral

/-! Lifting every low request to the actual address, including negative
    partner expressions and the one-based convention at page boundaries. -/

namespace Octal.Binary.Short

def page (R x : Int) := (x-1)/R
def column (R x : Int) := (x-1)%R+1

theorem rejoin (R x : Int) : R*page R x + column R x = x := by
  have h := Int.emod_add_mul_ediv (x-1) R
  unfold page column
  omega

theorem in_page {R x m : Int} (h : 0<R) (a : R*m<x) (b : x≤R*m+R) :
    page R x=m := by
  unfold page
  exact ((Int.ediv_emod_unique (a:=x-1) (r:=x-1-R*m) (q:=m) h).mpr (by omega)).1

namespace Layout

variable {ι : Type} (d : Layout ι) {F G : Form ι}

theorem coarse_mod (h : Norm 38 F) :
    ∃ k : Int, F d.address = d.R*(2*k) + d.U*(F d.u%20000) + d.bottom F := by
  obtain ⟨j,hj⟩ := d.coarse h
  refine ⟨j+F d.u/20000,?_⟩
  have hv := congrArg (fun t => d.U*t) (Int.emod_add_mul_ediv (F d.u) 20000)
  change d.U*(F d.u%20000 + 20000*(F d.u/20000))=d.U*F d.u at hv
  rw [Int.mul_add,Int.mul_left_comm _ 20000] at hv
  unfold R at hj ⊢
  rw [Int.mul_assoc,Int.mul_left_comm d.U 2] at hj
  rw [Int.mul_assoc,Int.mul_left_comm d.U 2,Int.mul_add d.U j]
  omega

theorem page_zero (h : Norm 38 F) (u : 0<F d.u%20000 ∧ F d.u%20000<10000) :
    page d.R (F d.address) % 2 = 0 := by
  obtain ⟨k,hk⟩ := d.coarse_mod h
  have e := d.small h
  have hl := (Int.mul_le_mul_left d.upos).mpr (show 1 ≤ F d.u%20000 by omega)
  have hr := (Int.mul_le_mul_left d.upos).mpr (show F d.u%20000 ≤ 9999 by omega)
  have dR : d.R = 10000*d.U := rfl
  have g := in_page (x:=F d.address) (m:=2*k) d.rpos (by omega) (by omega)
  omega

theorem page_one (h : Norm 38 F) (u : 10000<F d.u%20000 ∧ F d.u%20000<20000) :
    page d.R (F d.address) % 2 = 1 := by
  obtain ⟨k,hk⟩ := d.coarse_mod h
  have e := d.small h
  have hl := (Int.mul_le_mul_left d.upos).mpr (show 10001 ≤ F d.u%20000 by omega)
  have hr := (Int.mul_le_mul_left d.upos).mpr (show F d.u%20000 ≤ 19999 by omega)
  have dR : d.R = 10000*d.U := rfl
  have g := in_page (x:=F d.address) (m:=2*k+1) d.rpos
    (by rw [Int.mul_add,Int.mul_one];omega) (by rw [Int.mul_add,Int.mul_one];omega)
  omega

theorem column_equal (h : Norm 19 F) (j : Norm 19 G)
    (a : column d.R (F d.address) = column d.R (G d.address)) : ∀v,F v = G v := by
  have i := rejoin d.R (F d.address)
  have k := rejoin d.R (G d.address)
  have e := d.separate_column (h.minus j)
    (page d.R (F d.address) - page d.R (G d.address)) 0 (by decide) (by decide)
    (by rw [Int.mul_sub];omega)
  exact fun v => Int.eq_of_sub_eq_zero (e v)

theorem col_away (h : Norm 19 F) (a : ¬ ∀v,F v=0) :
    ¬(-4 ≤ column d.R (F d.address) ∧ column d.R (F d.address) ≤ 4) := by
  rintro ⟨x,y⟩
  exact a (d.separate_column (h.inc (by decide)) _ _ x y (rejoin d.R _).symm)

end Layout

namespace Board.Literal

variable (w : Nat)

abbrev Ask := Claim (P w) (A w)

def amount (c : Ask w) : Int := c.raw (layout w).address

theorem amount_lt (c : Ask w) : c.v < 4 := c.valid.2.2.2.1

theorem amount_parity (c : Ask w) : c.v%2 = (amount w c%2).toNat := by
  have h := (layout w).parity (c.norm.inc (by decide))
  unfold amount
  rw [h]
  exact c.valid.2.1.symm

theorem amount_away (c : Ask w) :
    4 < column (layout w).R (amount w c) := by
  have e := (layout w).col_away c.norm (fun h => c.nonzero (fun v p a => h (combine v p a)))
  have r := (layout w).rpos
  have m := Int.emod_nonneg (amount w c-1) (Int.ne_of_gt r)
  unfold column amount at *
  omega

theorem amount_equal (c d : Ask w)
    (h : column (layout w).R (amount w c) = column (layout w).R (amount w d)) :
    amount w c = amount w d ∧ c.v = d.v := by
  have e := (layout w).column_equal c.norm d.norm h
  exact ⟨e _,c.consistent d (fun v p a => e (combine v p a))⟩

theorem amount_odd (c : Ask w) (e : amount w c%2 = 1) :
    (amount w c%2).toNat +
      2*(Bool.xor (decide (page (layout w).R (amount w c)%2=1)) false).toNat = c.v := by
  have hp := amount_parity w c
  have hl := amount_lt w c
  have h := c.norm.inc (M:=38) (by decide)
  have u : c.v=1 ∨ c.v=3 := by omega
  rcases u with hv|hv
  · have g : page (layout w).R (amount w c)%2=0 :=
      (layout w).page_zero h (c.valid.2.2.2.2.1 hv)
    rw [g,e,hv];decide
  · have g : page (layout w).R (amount w c)%2=1 :=
      (layout w).page_one h (c.valid.2.2.2.2.2 hv)
    rw [g,e,hv];decide

end Board.Literal
end Octal.Binary.Short
