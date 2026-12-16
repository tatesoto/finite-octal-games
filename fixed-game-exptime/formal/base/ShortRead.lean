import ShortRawGame
import ShortRun

/-! The high value 4 on the output rail is the only signal that can
    suppress a zero of the split-free sequence.  No time limit and
    no assumptions on the signals are needed for this comparison. -/
namespace FixedOctal.Board

open Octal.Binary.Short Octal.Binary.Short.Board Octal.Binary.Short.Board.Literal
open Octal.Binary.Short.Board.Timing Numerical
open StopOctal

variable {w n k : Nat} {a : Site w}

theorem siteZ_legal (w : Nat) : legal (outputSite w) := ⟨rfl,rfl⟩

theorem siteZ_id (ha : legal a) (hz : a.tag=.Z) : a=outputSite w := by
  rcases a with ⟨t,p,z⟩
  change t=.Z at hz
  subst t
  cases p <;> cases z <;> first | rfl | simp_all [legal,pSlot,aSlot]

theorem only_Z {t : Shape} (hr : retain t≠true) (hd : defaultLow t=0) : t=.Z := by
  have all : (shapes.all fun a => decide (retain a≠true → defaultLow a=0 → a=.Z))=true :=
    by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp all t (all_shapes t)) hr hd

theorem even_unretained {t : Shape} (p : paired t=true)
    (h : Octal.Binary.Short.Board.paint par t%2=0) : retain t=true := by
  have all : (shapes.all fun a => decide (paired a=true →
    Octal.Binary.Short.Board.paint par a%2=0 → retain a=true))=true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp all t (all_shapes t)) p h

theorem low_fixed (hn : 0<n) (h : ¬ Kept w n) (even : n%2=0) : low w n=raw w n := by
  rw [raw_nominal hn h]
  rcases low_stable w n hn with u|⟨a,ha,hc,e⟩
  · exact u
  exfalso
  apply h
  apply (kept_at ha e).mpr
  rcases hc with hx|hx
  · rw [hx];rfl
  apply even_unretained hx
  have u := mark_parity w a ha
  have c := Phase.column_parity (layout w).R n (layout w).r_even
  have d := Phase.column_parity (layout w).R (addr w a) (layout w).r_even
  change Phase.column (layout w).R n=Phase.column (layout w).R (addr w a) at e
  omega

theorem nominal_occurrence (ha : legal a) (nn : a.tag≠.N)
    (h : Occurs (layout w).R (layout w).C a.tag ((n:Int)-addr w a)) :
    nominal w n=defaultLow a.tag := by
  have t := background_req w .base a a _ ha ha (.base nn)
  change Phase.background (layout w).R (J w) (addr w a)=defaultLow a.tag at t
  have e := background_on (x:=addr w a) h
  have p : eta a.tag=0 := by unfold eta;split <;> simp_all
  rw [show addr w a+((n:Int)-addr w a)=n by omega,t,p,Nat.xor_zero] at e
  exact e

theorem output_at (S : Signals w) (e : (n:Int)=addr w (outputSite w)+Direct.base w k) :
    lab S n=(if S.on (outputSite w) k then 4 else 0) ∧ raw w n=0 := by
  let a := outputSite w
  have ha := siteZ_legal w
  have hk : (n:Int)-addr w a=Direct.base w k := by unfold a;omega
  have h : Occurs (layout w).R (layout w).C a.tag ((n:Int)-addr w a) := by
    rw [hk]
    exact Direct.main_eq.mpr ⟨k,rfl⟩
  have c := occurrence_col h
  have nc : ¬Kept w n := fun t => by have v := (kept_at ha c).mp t; contradiction
  have no := mt kept_crown nc
  have hn : 0<n := by
    have := (timed w a ha).site (frame w) h
    have := (frame w).scale
    omega
  have u : nominal w n=0 := nominal_occurrence ha (by intro t; cases t) h
  have ev : n%2=0 := by have := nominal_spec w n;omega
  have z := (raw_nominal hn nc).trans u
  refine ⟨?_,z⟩
  rw [lab_at_mark S ha c no,paintValue,ite_eq_left h,hk,low_fixed hn nc ev,z]
  simp only [potential,Direct.bidx,outputSite]
  split <;> rename_i hh <;> simp [hh]

theorem on_unretained (S : Signals w) (hn : 0<n) (nkept : ¬Kept w n) (z : raw w n=0)
    (h : 4≤lab S n) : ∃ k : Nat,(n:Int)=addr w (outputSite w)+Direct.base w k ∧
      S.on (outputSite w) k=true := by
  obtain ⟨x,hx,v⟩ := (paint S (low w) (low_lt w) (low_par w)).label_high h
  have o := paintValue_occ S v
  have c := occurrence_col o
  have nr : retain x.tag≠true := mt (kept_at hx c).mpr nkept
  have nn : x.tag≠.N := off_crown hx c (mt kept_crown nkept)
  have e := nominal_occurrence hx nn o
  have u := raw_nominal hn nkept
  have tag := only_Z nr (e.symm.trans (u.symm.trans z))
  have oc : Main (layout w).C ((n:Int)-addr w (outputSite w)) := by
    rw [siteZ_id hx tag] at o
    exact o
  obtain ⟨k,hk⟩ := Direct.main_eq.mp oc
  have he : (n:Int)=addr w (outputSite w)+Direct.base w k := by omega
  refine ⟨k,he,?_⟩
  rw [(output_at S he).1] at h
  split at h <;> simp_all

theorem output_comparison (S : Signals w) (n : Nat) :
    lab S n=0 ↔ raw w n=0 ∧ ¬∃ k : Nat,
      (n:Int)=addr w (outputSite w)+Direct.base w k ∧ S.on (outputSite w) k=true := by
  let P := paint S (low w) (low_lt w) (low_par w)
  have same : lab S n<4 → (lab S n=0 ↔ raw w n=0) := by
    intro sm
    by_cases h : n=0
    · rw [←raw_early S (by omega)]
    have hn : 0<n := by omega
    by_cases u : col w n=crownCol w
    · rw [raw_crown S hn u]
    by_cases q : Kept w n
    · rw [raw_ordinary S hn q u]; omega
    by_cases e : n%2=0
    · have t : lab S n=low w n := P.label_low sm
      rw [t,low_fixed hn q e]
    · have t : lab S n%2=n%2 := P.parity sm
      have k := nominal_spec w n
      rw [raw_nominal hn q]
      omega
  constructor
  · intro h
    refine ⟨(same (by omega)).mp h,?_⟩
    rintro ⟨k,e,u⟩
    rw [(output_at S e).1,ite_eq_left u] at h
    omega
  · rintro ⟨z,no⟩
    by_cases sm : lab S n<4
    · exact (same sm).mpr z
    exfalso
    by_cases h : n=0
    · rw [←raw_early S (by omega)] at sm;omega
    have p : 0<n := by omega
    by_cases u : col w n=crownCol w
    · rw [raw_crown S p u] at z;omega
    by_cases q : Kept w n
    · rw [raw_ordinary S p q u] at z; omega
    exact no (on_unretained S p q z (by omega))

end FixedOctal.Board
