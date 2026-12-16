import XAt
import MovingWindow

namespace FixedOctal.Board
open Octal.Binary.Short Octal.Binary.Short.Board Octal.Binary.Short.Board.Literal
open Octal.Binary.Short.Board.Timing Numerical

theorem center_on_line {w n : Nat} {a : Site w} {i : Int}
    (ha : legal a) (e : (n:Int)=addr w a+i*(layout w).R)
    (hc : col w n≠crownCol w) :
    Center w n ↔ paired a.tag=true ∧ Moving.Bands.center (periodIndex w) i := by
  have qa : col w n=col w (addr w a) := by rw [e,translate_col]
  have r := (layout w).rpos
  have M := (period_size w).1
  have o : 0<periodIndex w+1 := by omega
  constructor
  · intro h
    obtain ⟨b,k,hb,hp,hk,f⟩ := h
    rw [span w,←Int.mul_assoc,Int.mul_comm k (periodIndex w+1)] at f
    have fe : (n:Int)=addr w b+((periodIndex w+1)*k-1)*(layout w).R := by
      rw [Int.sub_mul,Int.one_mul];omega
    have qb : col w n=col w (addr w b) := by rw [fe,translate_col]
    have ab := column_inj w a b ha hb (off_crown ha qa hc) (off_crown hb qb hc) (qa.symm.trans qb)
    subst b
    have hop := Int.eq_of_mul_eq_mul_right (Int.ne_of_gt r) (by omega :
      i*(layout w).R=((periodIndex w+1)*k-1)*(layout w).R)
    refine ⟨hp,?_,⟨k,by omega⟩⟩
    have le := Int.mul_le_mul_of_nonneg_left hk (by omega : 0≤periodIndex w+1)
    rw [Int.mul_one] at le
    omega
  · rintro ⟨h,j,k,hk⟩
    have kk : 1≤k := by
      by_cases q : 1≤k
      · exact q
      · have := Int.mul_nonpos_of_nonneg_of_nonpos (by omega : 0≤periodIndex w+1) (by omega : k≤0)
        omega
    refine ⟨a,k,ha,h,kk,?_⟩
    rw [e,span w,←Int.mul_assoc,Int.mul_comm k (periodIndex w+1),←hk,Int.add_mul,Int.one_mul]
    omega


def Active {w : Nat} (S : Signals w) (a : Site w) (i : Int) :=
  ∃ z,paintValue S a (i*(layout w).R)=some z

theorem active_even {w : Nat} {S : Signals w} {a : Site w} {i : Int}
    (hn : a.tag≠.N) (h : Active S a i) : i%2=0 := by
  obtain ⟨z,hz⟩ := h
  obtain ⟨j,jp,jm⟩ := (paintValue_occ S hz).rail (even_stride w)
  have t : i=j := Int.eq_of_mul_eq_mul_right (Int.ne_of_gt (layout w).rpos) jp
  subst j
  have e : eta a.tag=0 := by unfold eta;split <;> simp_all
  omega

theorem default_range (a : Shape) : defaultLow a<4 := by
  unfold defaultLow
  split <;> omega

theorem default_center_par {a : Shape} (h : paired a=true) :
    defaultLow a=((Octal.Binary.Short.Board.paint par a)%2).toNat := by
  cases a with
  | lane k g => cases k <;> simp_all [paired,defaultLow]
  | _ => simp [paired] at h

theorem lab_cell {w n : Nat} (S : Signals w) {a : Site w} {i : Int}
    (p : 0<n) (ha : legal a) (e : (n:Int)=addr w a+i*(layout w).R)
    (hc : col w n≠crownCol w) :
    Moving.Bands.Cell (Active S a) (fun j => paired a.tag=true ∧ Moving.Bands.center (periodIndex w) j)
      (defaultLow a.tag) (defaultLow a.tag^^^2) (lab S n) i := by
  classical
  have c : col w n=col w (addr w a) := by rw [e,translate_col]
  have nn := off_crown ha c hc
  have lab := lab_at_mark S ha c hc
  rw [show (n:Int)-addr w a=i*(layout w).R by omega] at lab
  have ec : ¬EarlyQ w n := by
    intro hh
    obtain ⟨j,_,f⟩ := hh
    apply hc
    rw [f,Int.sub_eq_add_neg,←Int.neg_mul,translate_col]
    rfl
  have phase : nominal w n=defaultLow a.tag^^^(2*(i%2).toNat) := by
    unfold nominal
    have h₀ := background_req w .base a a _ ha ha (.base nn)
    change Phase.background (layout w).R (J w) (addr w a)=defaultLow a.tag at h₀
    rw [e,Phase.slide (layout w).rpos (layout w).r_even,h₀]
  have ce := center_on_line ha e hc
  constructor
  · intro ie
    refine ⟨?_,?_⟩
    · rintro ⟨z,hz⟩
      rw [lab,hz]
      exact (paintValue_range S hz).1
    · intro h
      have hz : paintValue S a (i*(layout w).R)=none := by
        cases h' : paintValue S a (i*(layout w).R)
        · rfl
        · exact False.elim (h ⟨_,h'⟩)
      have nc : ¬Center w n := by
        intro u
        have uf := (ce.mp u).2
        unfold Moving.Bands.center at uf
        obtain ⟨_,k,q⟩ := uf
        have re : i+1=(periodIndex w+1)*k := q
        have pe : (periodIndex w+1)%2=0 := by have := (period_size w).2;omega
        have me : ((periodIndex w+1)*k)%2=0 := by rw [Int.mul_emod,pe,Int.zero_mul];decide
        omega
      rw [lab,hz]
      change low w n=defaultLow a.tag
      rw [low,ite_eq_right (by omega : n≠0),ite_eq_right nc,ite_eq_right ec,phase,ie]
      simp
  · intro io
    have hz : paintValue S a (i*(layout w).R)=none := by
      cases h : paintValue S a (i*(layout w).R)
      · rfl
      · have := active_even nn ⟨_,h⟩
        omega
    rw [lab,hz]
    change ( _ → low w n=defaultLow a.tag) ∧ (_ → low w n=defaultLow a.tag^^^2)
    constructor
    · intro h
      rw [low,ite_eq_right (by omega : n≠0),ite_eq_left (ce.mpr h),default_center_par h.1]
      have ap := mark_parity w a ha
      have ip : (i*(layout w).R)%2=0 := by rw [Int.mul_emod,(layout w).r_even,Int.mul_zero];decide
      omega
    · intro h
      rw [low,ite_eq_right (by omega : n≠0),ite_eq_right (h ∘ ce.mp),ite_eq_right ec,phase,io]
      rfl

end FixedOctal.Board

