import XIsolated

namespace FixedOctal.Board
open Octal.Binary.Short Octal.Binary.Short.Board Octal.Binary.Short.Board.Literal
open Octal.Binary.Short.Board.Timing Numerical
open Direct

theorem row_identify {w : Nat} {a b : Site w} (tag : a.tag=b.tag)
    (p : a.primary=b.primary) (q : a.auxiliary=b.auxiliary) : a=b := by
  cases a; cases b; simp_all

theorem legal_slots_empty {w : Nat} {a : Site w} (ha : legal a)
    (p : pSlot a.tag=none) (q : aSlot a.tag=none) :
    a.primary=none ∧ a.auxiliary=none := by
  obtain ⟨x,y⟩ := ha
  rw [p] at x
  rw [q] at y
  exact ⟨by simpa using x,by simpa using y⟩

theorem lane_tag_slots {w : Nat} {s t : Port w} {k l : Kind}
    (h : mode w s=mode w t) (hp : (lane w k s).primary=(lane w l t).primary)
    (hq : (lane w k s).auxiliary=(lane w l t).auxiliary) : s=t := by
  cases s <;> cases t <;> simp_all [mode,lane]

theorem lane_same_slots {w : Nat} (t : Port w) {k l : Kind} (h : yKind k=yKind l) :
    (lane w k t).primary=(lane w l t).primary ∧ (lane w k t).auxiliary=(lane w l t).auxiliary := by
  cases t <;> simp [lane,h]

def diode (w : Nat) : Site w := ⟨.b .D,none,none⟩

theorem is_diode {w : Nat} {a : Site w} (ha : legal a) (h : a.tag=.b .D) : a=diode w := by
  have p := legal_slots_empty ha (by rw [h];rfl) (by rw [h];rfl)
  exact row_identify h p.1 p.2

theorem diode_value {w : Nat} (S : Signals w) :
    paintValue S (diode w) 0=some 9 := ready_value S (rfl : ready (diode w).tag=true)

theorem diode_index {w : Nat} {S : Signals w} {k : Int} {z : Nat}
    (h : paintValue S (diode w) k=some z) : k=0 ∧ z=9 := by
  have hg : k=0 := paintValue_occ S h
  subst k
  exact ⟨rfl,Option.some.inj (h.symm.trans (diode_value S))⟩

theorem lane_feed_id {w : Nat} {S : Signals w} {t : Port w} {k l : Kind} {i : Int} {z : Nat}
    (f : Fires S (lane w l t) i z)
    (ha : f.a.tag=.lane k (mode w t)) (hb : f.b.tag=.b .D) :
    f.a=lane w k t ∧ f.b=diode w := by
  have eqb := is_diode f.hb hb
  obtain ⟨s,hs⟩ := lane_of_tag f.ha ha
  have j := f.join (lane_legal w l t)
  have pp := j.2.1.2
  have qq := j.2.2.2
  rw [hs,eqb] at pp qq
  have pp' : (lane w k s).primary=(lane w l t).primary := by
    cases h : (lane w k s).primary <;> simpa [diode,h] using pp
  have qq' : (lane w k s).auxiliary=(lane w l t).auxiliary := by
    cases h : (lane w k s).auxiliary <;> simpa [diode,h] using qq
  have ed := ha
  rw [hs,lane_tag] at ed
  have e := lane_tag_slots (Shape.lane.inj ed).2 pp' qq'
  exact ⟨hs.trans (congrArg (lane w k) e),eqb⟩

end FixedOctal.Board
