import ShortRead
import XIsolated

/-! Trigger on the output column and permanent silence of both
    reserve contacts. Here a valid run is only required to copy X
    to the output and to keep the reserve U rails disabled. -/
namespace FixedOctal.Board

open Octal.Binary.Short Octal.Binary.Short.Board Octal.Binary.Short.Board.Literal
open Octal.Binary.Short.Board.Timing Numerical
open Moving.Bands

variable {w : Nat} {S : Signals w} {a b : Site w} {i : Int}

theorem exact_key {k : Kind} {r : Key} (ha : legal a)
    (he : a.tag=.lane k (.fixed r)) : a=lane w k (.key r) := by
  apply row_eq he
  · have u := ha.1
    rw [he] at u
    change a.primary.map Prod.snd=none at u
    simpa [lane] using u
  · have u := ha.2
    rw [he] at u
    change a.auxiliary.map Prod.snd=none at u
    simpa [lane] using u

theorem final_high (e : Run S) {k : Int} :
    paintValue S (lane w .X (.key .final)) k=some 11 ↔
    ∃ n : Nat, k=Direct.base w n ∧ S.on (outputSite w) n=true := by
  constructor
  · intro h
    have m : Pair (layout w).R (layout w).C k := paintValue_occ S h
    rcases Direct.pair_eq.mp m with ⟨j,ej⟩|⟨j,p,ej⟩
    · refine ⟨j,ej,?_⟩
      rw [e.z]
      rw [ej,Direct.x_main] at h
      simpa [voltage,mode,Octal.Binary.Short.Board.master] using h
    · rw [ej,Direct.x_twin S _ _ p] at h
      contradiction
  · rintro ⟨n,eq,h⟩
    rw [e.z] at h
    rw [eq,Direct.x_main,h]; rfl

theorem output_active (S : Signals w) (i : Int) :
    Active S (outputSite w) i ↔
      ∃ n : Nat,i*(layout w).R=Direct.base w n ∧ S.on (outputSite w) n=true := by
  constructor
  · rintro ⟨z,h⟩
    obtain ⟨oc,u⟩ := (Direct.pv_iff S _ _ _).mp h
    obtain ⟨n,e⟩ := Direct.main_eq.mp oc
    refine ⟨n,e,?_⟩
    rw [e] at u
    simp only [potential,Direct.bidx,outputSite] at u
    split at u
    · assumption
    · contradiction
  · rintro ⟨n,e,on⟩
    exact ⟨4,(Direct.pv_iff S _ _ _).mpr
      ⟨Direct.main_eq.mpr ⟨n,e⟩,by rw [e]; simp [potential,Direct.bidx,outputSite]; exact on⟩⟩

theorem fire_Z (e : Run S) (i : Int) :
    FireAt S (outputSite w) i ↔ Active S (outputSite w) i := by
  constructor
  · rintro (v|⟨f⟩)
    · contradiction
    obtain ⟨f⟩ := f
    obtain ⟨g,x,b⟩ := f.ordered (u:=.lane .X (.fixed .final)) (v:=.b .A) rfl
    have l := exact_key g.ha x
    have h := g.ap
    have p := (Direct.pv_iff S _ _ _).mp g.bp
    have t : g.j=0 := by have z := p.1; rwa [b] at z
    have y : g.bVal=11 := by
      have z := p.2
      simpa [potential,b,eq_comm] using z
    have z : 0=(g.aVal^^^g.bVal) := g.color
    have r : g.aVal=11 := ((Moving.Bands.xor_zero).mp z.symm).trans y
    rw [l,r] at h
    rw [output_active,g.time,t,Int.add_zero]
    exact (final_high e).mp h
  · intro u
    have hx := (final_high e).mpr ((output_active S i).mp u)
    let b : Site w := ⟨.b .A,none,none⟩
    have hb : legal b := ⟨rfl,rfl⟩
    have pv : paintValue S b 0=some 11 := (Direct.pv_iff S b 0 11).mpr ⟨rfl,rfl⟩
    have g := fire_of_pair (siteZ_legal w) (lane_legal w .X (.key .final)) hb
      (v:=defaultLow (outputSite w).tag) rfl ⟨.inr rfl,rfl⟩ ⟨.inr rfl,rfl⟩ hx pv rfl
    rw [Int.add_zero] at g
    exact .inr ⟨g⟩

theorem row_Z (e : Run S) (ha : legal a) (hz : a.tag=.Z) :
    Pattern (periodIndex w) (Active S a)
      (fun j => paired a.tag=true ∧ center (periodIndex w) j) (FireAt S a) := by
  have eq := siteZ_id ha hz
  rw [eq]
  exact isolated_row_of rfl (fun _ h => active_main_only (a:=outputSite w) (fun _ k => k) h) (fire_Z e)

theorem reserve_absent (e : Run S) {k : Int} {z : Nat} {j : Bool}
    (ht : a.tag=.lane .T (.fixed (.reserve j)) ∨ a.tag=.lane .U (.fixed (.reserve j)))
    (ha : legal a) (v : paintValue S a k=some z) : False := by
  rcases ht with t|t
  · rw [exact_key ha t,Direct.pv_iff] at v
    have h := v.2
    simp [potential,lane_tag,mode,master,reserved] at h
  · rw [exact_key ha t,Direct.pv_iff] at v
    have h := v.2
    simp [potential,lane_tag,mode,master,e.reserveU] at h

theorem row_dormant (e : Run S) {j : Bool} (h : a.tag=.E j ∨ a.tag=.O j) :
    Pattern (periodIndex w) (Active S a)
      (fun u => paired a.tag=true ∧ center (periodIndex w) u) (FireAt S a) := by
  have p : paired a.tag=false := by rcases h with t|t <;> rw [t] <;> rfl
  have q (i : Int) (u : Active S a i) : False := by
    obtain ⟨z,t⟩ := u
    have f := paintValue_occ S t
    rcases h with t|t <;> rw [t] at f <;> contradiction
  refine isolated_row_of p (fun i u => False.elim (q i u)) ?_
  intro i
  refine ⟨?_,fun u => False.elim (q i u)⟩
  rintro (u|⟨f⟩)
  · rcases h with t|t <;> rw [t] at u <;> contradiction
  exfalso
  obtain ⟨f⟩ := f
  rcases h with t|t
  · obtain ⟨g,x,_⟩ := f.ordered (u:=.lane .T (.fixed (.reserve j))) (v:=.b .D) (by rw [t];rfl)
    exact reserve_absent e (.inl x) g.ha g.ap
  · obtain ⟨g,x,_⟩ := f.ordered (u:=.lane .U (.fixed (.reserve j))) (v:=.b .A) (by rw [t];rfl)
    exact reserve_absent e (.inr x) g.ha g.ap

end FixedOctal.Board
