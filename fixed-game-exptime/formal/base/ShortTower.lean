import XHit
import XRegular
import ShortDigits
import MovingWindow

/-! The whole Q-column, including all positive initial sites before
    the first tower removal, is checked for either split setting. -/
namespace FixedOctal.Board

open Octal.Binary.Short Octal.Binary.Short.Board Octal.Binary.Short.Board.Literal
open Octal.Binary.Short.Board.Timing.Numerical
open Octal.Binary.Short.Board.Timing (Occurs)
open Moving.Bands (Tower Cup Double Trigger Window)
open StopOctal

variable {w n z : Nat} {i : Int} {s : Bool}

def headQ (w : Nat) : Site w := ⟨.Q,none,none⟩
def headN (w : Nat) : Site w := ⟨.N,none,none⟩
theorem headQ_legal (w : Nat) : legal (headQ w) := ⟨rfl,rfl⟩
theorem headN_legal (w : Nat) : legal (headN w) := ⟨rfl,rfl⟩

theorem crown_rail (u : col w n = crownCol w) :
    ∃ i : Int, (n:Int)=crown w-i*(layout w).R := by
  refine ⟨page (layout w).R (crown w)-page (layout w).R n,?_⟩
  have := rejoin (layout w).R n
  have := rejoin (layout w).R (crown w)
  change column (layout w).R n=column (layout w).R (crown w) at u
  rw [Int.mul_comm,Int.mul_sub]
  omega

theorem crown_rail_col (he : (n:Int)=crown w-i*(layout w).R) :
    col w n = crownCol w := by
  rw [he,Int.sub_eq_add_neg,←Int.neg_mul,translate_col]
  rfl

theorem crown_parity (he : (n:Int)=crown w-i*(layout w).R) : n%2=0 := by
  have h := (crown_bounds w).2.2.1
  have : i*(layout w).R%2=0 := by rw [Int.mul_emod,(layout w).r_even];simp
  omega

theorem crown_confined {a : Site w} (ha : legal a)
    (e : col w (addr w a)=crownCol w) :
    (a.tag=.Q ∨ a.tag=.N) ∧ addr w a=crown w := by
  have h := col_value w a (headQ w) ha (headQ_legal w) e
  have t : physical a.tag=.Q := (mark_unique ha (headQ_legal w) h).1
  refine ⟨?_,h _ _ _⟩
  cases q : a.tag <;> rw [q] at t <;> first | contradiction | exact .inl rfl | exact .inr rfl

theorem crown_no_center (u : col w n=crownCol w) : ¬Center w n := by
  intro h
  obtain ⟨a,ha,hp,e⟩ := center_col h
  rcases (crown_confined ha (e.symm.trans u)).1 with q|q <;>
    rw [q] at hp <;> contradiction

theorem crown_nominal (he : (n:Int)=crown w-i*(layout w).R) :
    nominal w n = 2*(i%2).toNat := by
  have base : Phase.background (layout w).R (J w) (crown w) = 0 :=
    background_req w .base (headQ w) (headQ w) _
      (headQ_legal w) (headQ_legal w) (.base (by intro h;contradiction))
  rw [nominal,he,Int.sub_eq_add_neg,←Int.neg_mul,Phase.slide
    (layout w).rpos (layout w).r_even,base,Nat.zero_xor]
  rw [show (-i)%2=i%2 by omega]

theorem early_iff (he : (n:Int)=crown w-i*(layout w).R) :
    EarlyQ w n ↔ periodIndex w+1<i := by
  constructor
  · rintro ⟨j,hj,ej⟩
    have q := Int.eq_of_mul_eq_mul_right (Int.ne_of_gt (layout w).rpos)
      (show j*(layout w).R=i*(layout w).R by omega)
    rwa [←q]
  · exact fun h => ⟨i,h,he⟩

theorem tower_active (he : (n:Int)=crown w-i*(layout w).R) :
    Occurs (layout w).R (layout w).C Shape.N ((n:Int)-crown w) ↔
      i%2=1 ∧ 3≤i ∧ i≤2*periodIndex w+1 := by
  change Timing.Tower (layout w).R (layout w).C ((n:Int)-crown w) ↔ _
  constructor
  · rintro ⟨j,hj,hk,hp,eq⟩
    have q := Int.eq_of_mul_eq_mul_right (Int.ne_of_gt (layout w).rpos)
      (show j*(layout w).R=i*(layout w).R by omega)
    rw [←q]
    exact ⟨hp,hj,(tower_range w).mp hk⟩
  · rintro ⟨hp,hj,hk⟩
    exact ⟨i,hj,(tower_range w).mpr hk,hp,by omega⟩

theorem tower_label (S : Signals w) (hn : 0<n) (he : (n:Int)=crown w-i*(layout w).R) :
    Tower (periodIndex w) i (lab S n) := by
  classical
  let P := paint S (low w) (low_lt w) (low_par w)
  have u := crown_rail_col he
  by_cases q : i=0
  · have h : P.highAt n 5 := by
      refine ⟨headQ w,headQ_legal w,?_⟩
      change paintValue S (headQ w) ((n:Int)-crown w)=some 5
      rw [paintValue,ite_eq_left (show Occurs (layout w).R (layout w).C
        (headQ w).tag ((n:Int)-crown w) from show (n:Int)-crown w=0 by
          rw [q,Int.zero_mul] at he;omega)]
      rfl
    exact .inr (.inr (.inr ⟨P.marked h,q⟩))
  by_cases t : i%2=1 ∧ 3≤i ∧ i≤2*periodIndex w+1
  · have h : P.highAt n 4 := by
      refine ⟨headN w,headN_legal w,?_⟩
      change paintValue S (headN w) ((n:Int)-crown w)=some 4
      rw [paintValue,ite_eq_left (show Occurs (layout w).R (layout w).C
        (headN w).tag ((n:Int)-crown w) from (tower_active he).mpr t)]
      rfl
    exact .inr (.inr (.inl ⟨P.marked h,t⟩))
  have blank : ¬∃z,P.highAt n z := by
    rintro ⟨z,a,ha,v⟩
    have r := P.occurrence a _ _ v
    obtain ⟨k,hk,_⟩ := r.rail (even_stride w)
    have colEq := same_col w (x:=(n:Int)) (y:=addr w a) (k:=0) (j:=k)
      (by rw [Int.zero_mul];omega)
    obtain ⟨tag,ea⟩ := crown_confined ha (colEq.symm.trans u)
    rw [ea] at r
    rcases tag with qa|qa
    · rw [qa] at r
      change (n:Int)-crown w=0 at r
      exact q (Int.eq_of_mul_eq_mul_right (Int.ne_of_gt (layout w).rpos)
        (show i*(layout w).R=0*(layout w).R by rw [Int.zero_mul];omega))
    · rw [qa] at r
      exact t ((tower_active he).mp r)
  have l : lab S n = low w n := P.unmarked blank
  rw [l,low,ite_eq_right (by omega : n ≠ 0),ite_eq_right (crown_no_center u),
    early_iff he,crown_nominal he]
  have m := period_size w
  rcases (show i%2=0 ∨ i%2=1 by omega) with p|p <;>
    rw [p] <;> split <;> simp [Tower,p] <;> omega

theorem tower_cup (W : Wires w) (s : Bool)
    (hn : (layout w).R<(n:Int)) (he : (n:Int)=crown w-i*(layout w).R) :
    allow (W.rules s) 0 n ↔ Cup (periodIndex w) i := by
  have e := W.rules_whole_at s hn (headQ w) (headQ_legal w) (crown_rail_col he)
  rw [e]
  change ((n:Int)-crown w=0 ∨ Down (layout w).R (layout w).C (periodIndex w)
        ((n:Int)-crown w)) ↔ _
  rw [down_iff]
  constructor
  · rintro (h|⟨j,hj,hu,hp,eq⟩)
    · exact .inl (Int.eq_of_mul_eq_mul_right (Int.ne_of_gt (layout w).rpos)
        (show i*(layout w).R=0*(layout w).R by rw [Int.zero_mul];omega))
    · have q := Int.eq_of_mul_eq_mul_right (Int.ne_of_gt (layout w).rpos)
        (show j*(layout w).R=i*(layout w).R by omega)
      exact .inr ⟨by omega,by omega,by omega⟩
  · rintro (q|⟨p,l,h⟩)
    · rw [q,Int.zero_mul] at he
      exact .inl (by omega)
    · exact .inr ⟨i,l,h,p,by omega⟩

theorem tower_no_double (S : Signals w) (u : col w n=crownCol w) :
    ¬Double (lab S) (Wires.splitAmount w s) n z := by
  rintro ⟨x,y,_,_,pd,he,hx,hy,_,_⟩
  let P := paint S (low w) (low_lt w) (low_par w)
  obtain ⟨a,ha,pa⟩ := P.label_high hx
  obtain ⟨b,hb,pb⟩ := P.label_high hy
  have h := Wires.split_cast pd
  have e : (n:Int)=addr w a+((x:Int)-addr w a)+(addr w b+((y:Int)-addr w b))+removal w := by omega
  rw [e,col_pair (P.occurrence _ _ _ pa) (P.occurrence _ _ _ pb)] at u
  obtain ⟨t,ht,eq⟩ := ((pair_col w a b (headQ w) ha hb (headQ_legal w)).mp u).1
  obtain ⟨e₁,e₂⟩ := target_ne_crown _ _ _ ht
  exact e₂ (e₁.symm.trans eq)

theorem tower_trigger (W : Wires w) (S : Signals w) (s : Bool)
    (hn : (layout w).R<(n:Int)) (he : (n:Int)=crown w-i*(layout w).R) :
    Trigger (W.rules s) (lab S) (Wires.splitAmount w s) n 0 2 (Cup (periodIndex w) i) := by
  have e := tower_cup W s hn he
  refine ⟨?_,?_,fun h => .inl ⟨e.mpr h,rfl⟩⟩
  · rintro (⟨h,_⟩|h)
    · exact e.mp h
    · exact False.elim (tower_no_double S (crown_rail_col he) h)
  · rintro (⟨_,h⟩|h)
    · contradiction
    · exact tower_no_double S (crown_rail_col he) h


theorem tower_window {w n : Nat} (W : Wires w) (S : Signals w) {s : Bool}
    (h : 2*Wires.radius w<n) (u : col w n=crownCol w) :
    Window (W.rules s) (lab S) (Wires.radius w) (Wires.long w) (Wires.splitAmount w s) n := by
  obtain ⟨i,he⟩ := crown_rail u
  have hp := (layout w).rpos
  have hs := split_bounds w
  have wr : (Wires.radius w:Int)=(layout w).R := Int.toNat_of_nonneg (by omega)
  have wm : (Wires.long w:Int)=periodIndex w*(layout w).R := Int.toNat_of_nonneg (by omega)
  have pp := period_size w
  have parity := crown_parity he
  have x := tower_label S (by omega) he
  have y := tower_label S (n:=n-Wires.radius w) (i:=i+1) (by omega)
    (by rw [Int.ofNat_sub (by omega),wr,Int.add_mul,Int.one_mul];omega)
  have t := tower_trigger W S s (by omega) he
  by_cases j : Wires.long w < n
  · have z := tower_label S (n:=n-Wires.long w) (i:=i+periodIndex w) (by omega)
      (by rw [Int.ofNat_sub (by omega),wm,Int.add_mul];omega)
    exact .ladder j parity pp.1 pp.2 t x y z
  have late : 2*periodIndex w+1 < i := by
    apply Int.lt_of_not_ge
    intro e
    have := (tower_range w (i:=i)).mpr e
    have := (crown_bounds w).1
    omega
  unfold Tower at x y
  refine .plain ⟨by omega,by omega,by omega,by omega,by omega⟩
    (fun hj => False.elim (j hj)) ?_
  rintro (⟨hw,_⟩|hv)
  · have hc := (tower_cup W s (by omega) he).mp hw
    unfold Cup at hc
    omega
  · exact tower_no_double S u hv

end FixedOctal.Board
