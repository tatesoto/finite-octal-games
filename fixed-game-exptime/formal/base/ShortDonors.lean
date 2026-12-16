import ShortMixed
import XRegular
import MovingPaint

/-! All high labels below each proposed mex. Every listed split uses
    the actual base donor, except N at Q−3R. The missing value 8 on
    a live X or Y is the (separate) circuit-input obligation. -/
namespace FixedOctal.Board

open Octal.Binary.Short Octal.Binary.Short.Board Octal.Binary.Short.Board.Literal
open Octal.Binary.Short.Board.Timing
open StopOctal
open Moving.Bands (Cheap)

variable {w : Nat} {a b : Site w} {l z n d : Nat} {G : Rules}

def xyKind : Shape → Bool
  | .lane .X _ | .lane .Y _ => true
  | _ => false

def classify (t : Shape) (l z : Nat) : Bool :=
  (z < 4) || ((witness t).any fun p => p.2 == z) ||
    ((t == .Q) && (z == 4)) ||
    (xyKind t && (l == 11) && (z == 8))

set_option maxHeartbeats 1000000 in
theorem classified {t : Shape} (awake : dormant t=false) (hl : l∈labels t) (lo : 4≤z) (hi : z<l) :
    (∃b, (b,z)∈witness t) ∨ (t=.Q ∧ z=4) ∨
      ((∃r, t=.lane .X r ∨ t=.lane .Y r) ∧ l=11 ∧ z=8) := by
  have all : (shapes.all fun s => dormant s || (labels s).all fun j =>
      (List.range j).all (classify s j))=true := by decide +kernel
  have u := List.all_eq_true.mp all t (all_shapes t)
  rw [awake,Bool.false_or] at u
  have h := List.all_eq_true.mp (List.all_eq_true.mp u l hl) z (List.mem_range.mpr hi)
  simp only [classify,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,
    decide_eq_true_eq,List.any_eq_true] at h
  rcases h with ((u|⟨⟨b,s⟩,m,e⟩)|q)|⟨⟨e,j⟩,v⟩
  · omega
  · exact .inl ⟨b,by change s=z at e; rwa [←e]⟩
  · exact .inr (.inl q)
  · refine .inr (.inr ⟨?_,j,v⟩)
    cases t <;> try contradiction
    rename_i k r
    cases k <;> first | contradiction | exact ⟨r,.inl rfl⟩ | exact ⟨r,.inr rfl⟩

theorem ready_legal (w : Nat) (s : Shape) (h : ready s=true) :
    legal (⟨s,none,none⟩ : Site w) := by
  have ok : (shapes.all fun t => decide (ready t=true →
       pSlot t=none ∧ aSlot t=none))=true := by decide +kernel
  have u := of_decide_eq_true (List.all_eq_true.mp ok s (all_shapes s)) h
  exact ⟨u.1.symm,u.2.symm⟩

theorem donor_split (S : Signals w) (gd : allow G 2 d) (hd : (d:Int)=removal w)
    (ha : legal a) (hb : legal b)
    (hi : Occurs (layout w).R (layout w).C a.tag ((n:Int)-addr w a))
    (hw : (b.tag,z) ∈ witness a.tag) :
    Cheap G (lab S) n z := by
  have hs := witness_info hw
  have hv := ready_value S (x:=b) hs.1
  let j := chosen (layout w).R b.tag
  have hj : Occurs (layout w).R (layout w).C b.tag j := paintValue_occ S hv
  have hbds := reaches (Numerical.frame w) (Numerical.timed w a ha) (Numerical.timed w b hb) hi hw
  let x := (addr w b+j).toNat
  let y := n-x-d
  have hn : 0<addr w b+j ∧ addr w b+j+(d:Int)<(n:Int) := by
    have := (Numerical.frame w).scale
    unfold j
    omega
  have px : 0<x := by unfold x;omega
  have eq : (x:Int)=addr w b+j := Int.toNat_of_nonneg (by omega)
  have py : 0<y := by unfold y;omega
  have size : x+y+d=n := by unfold y;omega
  have hh : lab S x=donorValue b.tag :=
    paint_high S (low w) (low_lt w) (low_par w) hb hv
  have ey : (y:Int)=addr w a+((n:Int)-addr w a)-(addr w b+j)-removal w := by omega
  have eu : Unmarked w y := by
    intro m hm
    rw [ey,col_partner hi hj]
    exact partner_unmarked w a b m ha hb hm z hw
  have hlow : lab S y=donorValue b.tag^^^z := by
    rw [lab_regular S py eu,nominal,ey,bg_partner ha hb hi hj (.witnessAt hw)]
    have hz : eta a.tag=0 := by
      unfold eta
      split <;> first | rfl | contradiction | exact (hs.2.2.2 (by assumption)).elim
    rw [donorNeed,hz,Nat.xor_zero,Nat.xor_assoc _ (eta b.tag) (eta b.tag),Nat.xor_self,Nat.xor_zero]
  have top (m : Nat) : lab S m < 16 := by
    have : lab S m ≤ 14 := (paint S _ (low_lt w) (low_par w)).bounds m
    omega
  refine .inr (.inr ⟨d,x,y,gd,px,py,size,top x,top y,?_⟩)
  rw [hh,hlow,←Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]

theorem crown_supply (S : Signals w)
    (g : allow G 1 (Numerical.periodIndex w*(layout w).R).toNat)
    (ha : legal a) (hq : a.tag=.Q)
    (hi : Occurs (layout w).R (layout w).C a.tag ((n:Int)-addr w a)) :
    Cheap G (lab S) n 4 := by
  let b : Site w := ⟨.N,none,none⟩
  have hb : legal b := ⟨rfl,rfl⟩
  have same : addr w a=addr w b := by
    have hp : a.primary=none := by simpa [hq,pSlot] using ha.1
    have hj : a.auxiliary=none := by simpa [hq,aSlot] using ha.2
    simp only [addr,evalAt,value,hq,hp,hj]
    rfl
  rw [hq] at hi
  change (n:Int)-addr w a=0 at hi
  let j := Numerical.periodIndex w*(layout w).R
  have hj : Occurs (layout w).R (layout w).C b.tag (-j) := by
    have h := Numerical.period_size w
    exact ⟨Numerical.periodIndex w,by omega,(Numerical.tower_range w).mpr (by omega),h.2,rfl⟩
  have hpos : 0≤j := by
    have h := Numerical.split_bounds w
    have := (layout w).rpos
    unfold j
    omega
  have a₁ := (Numerical.timed w b hb).site (Numerical.frame w) hj
  have a₂ := (Numerical.frame w).scale
  have pre : j.toNat<n := by omega
  have hv : paintValue S b (-j)=some 4 := by
    classical
    rw [paintValue,ite_eq_left hj]
    rfl
  have e : lab S (addr w b+(-j)).toNat=4 :=
    paint_high S _ (low_lt w) (low_par w) hb hv
  refine .inr (.inl ⟨j.toNat,g,pre,?_⟩)
  rw [show n-j.toNat=(addr w b+(-j)).toNat by omega,e]

theorem paint_witnesses (S : Signals w) (gd : allow G 2 d) (hd : (d:Int)=removal w)
    (g : allow G 1 (Numerical.periodIndex w*(layout w).R).toNat)
    (hXY : ∀ (a : Site w) (n : Nat), legal a →
      (∃r, a.tag=.lane .X r ∨ a.tag=.lane .Y r) →
      paintValue S a ((n:Int)-addr w a)=some 11 → Cheap G (lab S) n 8)
    (n z : Nat) (lo : 4≤z) (hi : z<lab S n) :
    Cheap G (lab S) n z := by
  have hh : 4≤lab S n := by omega
  obtain ⟨a,ha,hv⟩ := (paint S (low w) (low_lt w) (low_par w)).label_high hh
  change paintValue S a ((n:Int)-addr w a)=some (lab S n) at hv
  have occ := paintValue_occ S hv
  rcases classified (occurs_awake occ) (pv_labels S hv) lo hi with ⟨u,hu⟩|⟨eq,rfl⟩|⟨hx,e,rfl⟩
  · exact donor_split S gd hd ha (ready_legal w u (witness_info hu).1) occ hu
  · exact crown_supply S g ha eq occ
  · rw [e] at hv
    exact hXY a n ha hx hv

end FixedOctal.Board
