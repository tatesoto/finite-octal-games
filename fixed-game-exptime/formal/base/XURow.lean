import XFeed
import ShortRun

namespace FixedOctal.Board
open Octal.Binary.Short Octal.Binary.Short.Board Octal.Binary.Short.Board.Literal
open Octal.Binary.Short.Board.Timing Numerical
open Moving.Bands Direct

theorem u_color {w : Nat} (t : Port w) : defaultLow (lane w .U t).tag=1 := by
  rw [lane_tag]
  cases t with
  | key k => cases k <;> rfl
  | prim _ | aux _ => rfl

theorem u_matches_y {w : Nat} {S : Signals w} (run : Run S) (t : Port w) (k : Int) :
    paintValue S (lane w .U t) k=some 8 ↔ paintValue S (lane w .Y t) k=some 8 := by
  have main (n : Nat) : paintValue S (lane w .U t) (base w n)=some 8 ↔
      paintValue S (lane w .Y t) (base w n)=some 8 := by
    rw [u_main,y_main]
    by_cases b : t=.key .master
    · subst t;simp [mode,master,voltage]
    · rw [run.u t n b,(no_master w t).mpr b]
      cases q : S.bit (lane w .Y t) n <;> simp [b,voltage]
  have twins (n : Nat) (hn : 0<n) : paintValue S (lane w .U t) (twin w n)=some 8 ↔
      paintValue S (lane w .Y t) (twin w n)=some 8 := by
    rw [y_twin _ _ _ hn]
    by_cases b : t=.key .master
    · subst t
      rw [u_master]
      constructor
      · intro _;rfl
      · intro _;exact ⟨.inr (twin_eq.mpr ⟨n,hn,rfl⟩),rfl⟩
    · constructor
      · intro h
        have a := paintValue_occ S h
        rw [lane_tag,Occurs,(no_master w t).mpr b] at a
        obtain ⟨j,hj⟩ := main_eq.mp (a.resolve_right (fun p => Bool.noConfusion p.1))
        exact False.elim (tmod w n (hj ▸ bmod w j))
      · rw [(no_master w t).mpr b]
        exact fun q => by cases q
  constructor
  · intro h
    have a := paintValue_occ S h
    rw [lane_tag,Occurs] at a
    rcases a with ma|⟨_,tw⟩
    · obtain ⟨j,rfl⟩ := main_eq.mp ma
      exact (main j).mp h
    · obtain ⟨j,p,rfl⟩ := twin_eq.mp tw
      exact (twins j p).mp h
  · intro h
    have a := paintValue_occ S h
    rw [lane_tag] at a
    rcases pair_eq.mp a with ⟨j,rfl⟩|⟨j,p,rfl⟩
    · exact (main j).mpr h
    · exact (twins j p).mpr h

theorem u_fire {w : Nat} (S : Signals w) (t : Port w) (i : Int) :
    FireAt S (lane w .U t) i ↔ paintValue S (lane w .Y t) (i*(layout w).R)=some 8 := by
  constructor
  · rintro (h|f)
    · rw [lane_tag] at h
      contradiction
    · obtain ⟨f⟩ := f
      have k : supportingShapes (lane w .U t).tag = some (.lane .Y (mode w t),.b .D) := by rw [lane_tag];rfl
      obtain ⟨g,ga,gb⟩ := f.ordered k
      obtain ⟨ay,bd⟩ := lane_feed_id g ga gb
      have ob := g.bp
      rw [bd] at ob
      obtain ⟨bj,bv⟩ := diode_index ob
      have v := (u_color t).symm.trans g.color
      rw [bv] at v
      have vv : g.aVal=8 := by
        have pp := g.ap
        rw [ay] at pp
        have z := pv_labels S pp
        have z' : g.aVal=8 ∨ g.aVal=11 := by simpa [lane_tag,labels] using z
        rcases z' with hh|hh
        · exact hh
        · rw [hh] at v;contradiction
      have t := g.ap
      have i0 := g.time
      rw [bj,Int.add_zero] at i0
      simpa only [ay,←i0,vv] using t
  · intro h
    let a := lane w .Y t
    let c := lane w .U t
    have e : trigger a.tag (diode w).tag=some (c.tag,defaultLow c.tag) := by
      rw [u_color,lane_tag,lane_tag]
      rfl
    have p := lane_same_slots t (k:=.Y) (l:=.U) rfl
    have f := fire_of_pair (lane_legal w .U t) (lane_legal w .Y t) (by exact ⟨rfl,rfl⟩ : legal (diode w)) e
      (⟨.inr rfl,by simpa [diode] using p.1⟩ : Merge a.primary (diode w).primary c.primary)
      (⟨.inr rfl,by simpa [diode] using p.2⟩ : Merge a.auxiliary (diode w).auxiliary c.auxiliary)
      h (diode_value S) (by change defaultLow (lane w .U t).tag=_;rw [u_color];decide)
    rw [Int.add_zero] at f
    exact .inr ⟨f⟩

theorem row_U {w : Nat} {S : Signals w} (run : Run S) {a : Site w} {r : Role}
    (ha : legal a) (h : a.tag=.lane .U r) :
    Pattern (periodIndex w) (Active S a)
      (fun j => paired a.tag=true ∧ center (periodIndex w) j) (FireAt S a) := by
  obtain ⟨t,rfl⟩ := lane_of_tag ha h
  have same : ∀ i,FireAt S (lane w .U t) i↔Active S (lane w .U t) i := by
    intro i
    rw [u_fire,←u_matches_y run]
    constructor
    · exact fun h => ⟨8,h⟩
    · rintro ⟨z,h⟩
      have q := pv_labels S h
      have p : z=8 := by simpa [lane_tag,labels] using q
      subst z
      exact h
  by_cases ht : t=.key .master
  · subst t
    have o : paired (lane w .U (.key .master)).tag=true := rfl
    have a : Active S (lane w .U (.key .master))=ends (periodIndex w) := by
      funext i
      exact propext (active_paired S o i)
    rw [a]
    simp only [o,true_and]
    have e (i : Int) := (same i).trans (active_paired S o i)
    have m := period_size w
    refine propagated m.1 m.2 ((e 0).mpr ⟨by omega,.inl (Int.dvd_zero _)⟩)
      ((e _).mpr ⟨by omega,.inr ⟨1,by omega⟩⟩) (fun i h => (e i).mp h)
  · have hp : paired (lane w .U t).tag=false := by
      rw [lane_tag]
      cases t with
      | key k => cases k <;> first | rfl | contradiction
      | prim _ | aux _ => rfl
    apply isolated_row_of hp ?_ same
    intro i q
    apply active_main_only ?_ q
    intro k o
    rw [lane_tag,Occurs,(no_master w t).mpr ht] at o
    exact o.resolve_right (fun p => Bool.noConfusion p.1)

end FixedOctal.Board
