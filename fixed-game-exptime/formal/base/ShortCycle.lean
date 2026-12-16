import ShortPort

/-! Period C of the actual split-free nim sequence, and the converse
    divisibility test from a single vertical X rail. -/
namespace FixedOctal.Board
open Octal.Binary.Short Octal.Binary.Short.Board Octal.Binary.Short.Board.Literal
open Octal.Binary.Short.Board.Timing.Numerical
open Moving.Bands (ends center Cell Tower plus_stride)
open StopOctal

variable {w n y : Nat} {a : Site w} {i : Int}

theorem columns_shift {x y : Int} (e : y=x+(layout w).C) :
    col w y=col w x := by rw [e,span,translate_col]

theorem raw_bound_else (h : col w n≠crownCol w) : raw w n≤4 := by
  have r := raw_range w n
  have t : raw w n≠5 := fun p => h (congrArg (col w) (r.2 p))
  omega

theorem raw_index_shift {m j : Int} {a b : Nat} {A D : Int → Prop}
    (a₁ : Cell A D 0 2 a j) (a₂ : Cell A D 0 2 b (j+(m+1)))
    (aa : a≤4) (bb : b≤4) (p : m%2=1)
    (eq : A j ↔ A (j+(m+1))) (ed : D j ↔ D (j+(m+1))) : a=b := by
  rcases (show j%2=0 ∨ j%2=1 by omega) with h|h
  · obtain ⟨u,v⟩ := a₁.1 h
    obtain ⟨x,y⟩ := a₂.1 (by omega)
    by_cases e : A j
    · have := u e;have := x (eq.mp e);omega
    · exact (v e).trans (y (mt eq.mpr e)).symm
  · obtain ⟨u,v⟩ := a₁.2 h
    obtain ⟨x,y⟩ := a₂.2 (by omega)
    by_cases e : D j
    · exact (u e).trans (x (ed.mp e)).symm
    · exact (v e).trans (y (mt ed.mpr e)).symm

theorem late_active (S : Signals w) (hr : retain a.tag=true) (nq : a.tag≠.Q)
    (nn : a.tag≠.N) (hi : periodIndex w<i) :
    Active S a i ↔ Active S a (i+(periodIndex w+1)) := by
  have h := period_size w
  rcases retained_cases hr nq nn with ⟨r,hx⟩|⟨r,hx⟩|q
  · have hp : paired a.tag=true := by rw [hx];rfl
    rw [active_paired S hp,active_paired S hp,ends,ends]
    exact and_congr (by omega) (or_congr plus_stride
      (by rw [show i+(periodIndex w+1)+2=i+2+(periodIndex w+1) by omega]; exact plus_stride))
  · rw [active_pad S hx,active_pad S hx]
    unfold Moving.Bands.pad
    omega
  · have hs := (retained_single (w:=w) q).1
    rw [active_single S hs nn,active_single S hs nn]
    omega

theorem late_retained (ha : legal a) (hr : retain a.tag=true) (hc : col w n=col w (addr w a))
    (hn : (origin w)*(layout w).C+(layout w).C≤(n:Int))
    (off : col w n≠crownCol w) (e : (y:Int)=n+(layout w).C) : raw w n=raw w y := by
  have h := (frame w).scale
  have m := period_size w
  have r := (layout w).rpos
  have u := origin_span w
  have b : addr w a < origin w*(layout w).C := (base_range w a ha).2
  have nn := off_crown ha hc off
  have hf : col w (addr w a)≠crownCol w := fun p => off (hc.trans p)
  have nq : a.tag≠.Q := by
    intro ht
    have eq : a=headQ w := by
      rcases a with ⟨t,p,z⟩
      change t=.Q at ht
      subst t
      cases p <;> cases z <;> first | rfl | simp_all [legal,pSlot,aSlot]
    subst a
    exact hf rfl
  obtain ⟨i,he⟩ := line_page hc
  have hi : periodIndex w<i := by
    apply (Int.mul_lt_mul_right r).mp
    have := (split_bounds w).2.2.1
    omega
  have he' : (y:Int)=addr w a+(i+(periodIndex w+1))*(layout w).R := by
    rw [Int.add_mul,←span];omega
  let S := emptySignals w
  have off' := mt (fun q => (columns_shift e).symm.trans q) off
  apply raw_index_shift (raw_cell S (by omega) ha hr he hf) (raw_cell S (by omega) ha hr he' hf)
    (raw_bound_else off) (raw_bound_else off') m.2 (late_active S hr nq nn hi)
  apply and_congr Iff.rfl
  unfold center
  rw [show i+(periodIndex w+1)+1=i+1+(periodIndex w+1) by omega]
  exact and_congr (by omega) plus_stride

theorem raw_period (w n : Nat) (hn : origin w*(layout w).C+(layout w).C≤(n:Int)) :
    raw w n=raw w (n+(layout w).C.toNat) := by
  let y := n+(layout w).C.toNat
  have p := (frame w).scale
  have b := origin_span w
  have e : (y:Int)=n+(layout w).C := by
    rw [show y=n+(layout w).C.toNat from rfl,Int.natCast_add,Int.toNat_of_nonneg (by omega)]
  have col' := columns_shift e
  by_cases k : Kept w n
  · by_cases q : col w n=crownCol w
    · obtain ⟨i,t⟩ := crown_rail q
      have hq := (base_range w (headQ w) (headQ_legal w)).2
      change crown w<origin w*(layout w).C at hq
      have x := raw_tower (by omega) t
      have z := raw_tower (w:=w) (i:=i-(periodIndex w+1)) (n:=y) (by omega)
        (by rw [Int.sub_mul,←span];omega)
      have ip : i<0 := by
        have he : i*(layout w).R<0*(layout w).R := by rw [Int.zero_mul];omega
        exact (Int.mul_lt_mul_right (layout w).rpos).mp he
      have m := period_size w
      unfold Tower at x z
      change raw w n=raw w y
      omega
    obtain ⟨a,ha,hr,hc⟩ := k
    exact late_retained ha hr hc hn q e
  · have kk : ¬Kept w y := mt (kept_col col').mp k
    change raw w n=raw w y
    rw [raw_nominal (by omega) k,raw_nominal (by omega) kk,nominal,nominal,e,span,
      Phase.slide (layout w).rpos (layout w).r_even]
    have := period_size w
    rw [show (periodIndex w+1)%2=0 by omega];simp

end FixedOctal.Board
