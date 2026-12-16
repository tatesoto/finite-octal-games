import XFeed

namespace FixedOctal.Board
open Octal.Binary.Short Octal.Binary.Short.Board Octal.Binary.Short.Board.Literal
open Octal.Binary.Short.Board.Timing Numerical
open Moving.Bands Direct

theorem x_11 {w : Nat} (S : Signals w) (t : Port w) {k : Int} :
    paintValue S (lane w .X t) k=some 11 ↔
      ∃ j : Nat,k=base w j ∧ (t=.key .master ∨ S.bit (lane w .X t) j=true) := by
  constructor
  · intro h
    have occ := paintValue_occ S h
    rw [lane_tag] at occ
    rcases pair_eq.mp occ with ⟨n,kp⟩|⟨n,p,kp⟩
    · rw [kp,x_main] at h
      refine ⟨n,kp,?_⟩
      by_cases m : t=.key .master
      · exact .inl m
      · have hm := (no_master w t).mpr m
        cases b : S.bit (lane w .X t) n <;> simp_all [voltage]
    · rw [kp,x_twin _ _ _ p] at h
      contradiction
  · rintro ⟨j,rfl,h|h⟩
    · subst t;rw [x_main];rfl
    · rw [x_main,h];simp [voltage]

theorem t_tag_color {w : Nat} (t : Port w) : defaultLow (lane w .T t).tag=2 := by
  rw [lane_tag]
  rfl

theorem t_active {w : Nat} {S : Signals w} (run : Run S) (t : Port w) (i : Int) :
    Active S (lane w .T t) i ↔
      ∃ j : Nat,i*(layout w).R=base w j ∧ (t=.key .master ∨ S.bit (lane w .X t) j=true) := by
  have hk : ∀ n, (master (mode w t) || (!reserved (mode w t) && S.on (lane w .T t) n))=true ↔
      t=.key .master ∨ S.bit (lane w .X t) n=true := by
    intro n
    by_cases mm : t=.key .master
    · subst t
      simp [mode,master]
    · rw [run.t t n mm,(no_master w t).mpr mm]
      by_cases qr : reserved (mode w t)=true
      · obtain ⟨j,e⟩ : ∃ j,t=.key (.reserve j) := by
          cases t with
          | key k => cases k <;> simp_all [mode,reserved]
          | _ => simp_all [mode,reserved]
        subst t
        have f := (run.t (.key (.reserve j)) n (by intro h;cases h)).symm.trans (run.reserveT j n)
        simp [mode,reserved,f]
      · have ee : reserved (mode w t)=false := by cases hh : reserved (mode w t) <;> simp_all
        simp [ee,mm]
  constructor
  · rintro ⟨z,h⟩
    have o := paintValue_occ S h
    rw [lane_tag] at o
    obtain ⟨j,e⟩ := main_eq.mp o
    refine ⟨j,e,(hk j).mp ?_⟩
    have v := (pv_iff S _ _ _).mp h
    have q := v.2
    rw [e] at q
    simp only [potential,lane_tag,bidx] at q
    split at q
    · assumption
    · contradiction
  · rintro ⟨j,e,g⟩
    have h := (hk j).mpr g
    refine ⟨if principal (mode w t) then 8 else 11,?_⟩
    rw [e,pv_iff]
    refine ⟨?_,?_⟩
    · rw [lane_tag]; exact main_eq.mpr ⟨j,rfl⟩
    · simp only [potential,lane_tag,bidx,ite_eq_left h]

theorem t_fire {w : Nat} (S : Signals w) (t : Port w) (i : Int) :
    FireAt S (lane w .T t) i ↔ paintValue S (lane w .X t) (i*(layout w).R)=some 11 := by
  constructor
  · rintro (h|f)
    · rw [lane_tag] at h
      contradiction
    · obtain ⟨f⟩ := f
      have k : supportingShapes (lane w .T t).tag = some (.lane .X (mode w t),.b .D) := by rw [lane_tag];rfl
      obtain ⟨g,ga,gb⟩ := f.ordered k
      obtain ⟨ax,bd⟩ := lane_feed_id g ga gb
      have ob := g.bp
      rw [bd] at ob
      obtain ⟨bj,bv⟩ := diode_index ob
      have v := (t_tag_color t).symm.trans g.color
      rw [bv] at v
      have vv : g.aVal=11 := by
        have pp := g.ap
        rw [ax] at pp
        have z := pv_labels S pp
        have z' : g.aVal=8 ∨ g.aVal=11 := by simpa [lane_tag,labels] using z
        rcases z' with hh|hh
        · rw [hh] at v; contradiction
        · exact hh
      have t := g.ap
      have i0 := g.time
      rw [bj,Int.add_zero] at i0
      simpa only [ax,←i0,vv] using t
  · intro h
    let a := lane w .X t
    let c := lane w .T t
    have e : trigger a.tag (diode w).tag=some (c.tag,defaultLow c.tag) := by
      rw [t_tag_color,lane_tag,lane_tag]
      rfl
    have p := lane_same_slots t (k:=.X) (l:=.T) rfl
    have f := fire_of_pair (lane_legal w .T t) (lane_legal w .X t) (by exact ⟨rfl,rfl⟩ : legal (diode w)) e
      (⟨.inr rfl,by simpa [diode] using p.1⟩ : Merge a.primary (diode w).primary c.primary)
      (⟨.inr rfl,by simpa [diode] using p.2⟩ : Merge a.auxiliary (diode w).auxiliary c.auxiliary)
      h (diode_value S) (by change defaultLow (lane w .T t).tag=_;rw [t_tag_color];decide)
    rw [Int.add_zero] at f
    exact .inr ⟨f⟩

theorem row_T {w : Nat} {S : Signals w} (run : Run S) {a : Site w} {r : Role}
    (ha : legal a) (h : a.tag=.lane .T r) :
    Pattern (periodIndex w) (Active S a)
      (fun j => paired a.tag=true ∧ center (periodIndex w) j) (FireAt S a) := by
  obtain ⟨t,rfl⟩ := lane_of_tag ha h
  apply isolated_row_of (by simp [lane_tag,paired]) ?_ ?_
  · intro i q
    apply active_main_only (fun k hk => by rw [lane_tag] at hk;exact hk) q
  · intro i
    rw [t_fire,x_11,t_active run]

end FixedOctal.Board
