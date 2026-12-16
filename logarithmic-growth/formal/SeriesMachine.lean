import Series
import MarkedBoard

namespace StopOctal.One17
open Listed
set_option maxRecDepth 12288
set_option maxHeartbeats 2500000
variable {q a : Nat}

instance : Listed (Tape.Record q a) where
  all := Tape.records q a
  mem := Tape.records_complete

abbrev panel (U : Marked.Machine q a) :=
  Port.network (I:=Port.Bit (Tape.Wire q a)) (Port.circuit (Marked.rule U)) (.data none)

noncomputable def family (U : Marked.Machine q a) := (panel U).G

theorem family_series (U : Marked.Machine q a) : ∃ F N M I, Series (family U) F N M I := by
  refine ⟨_,_,_,_,Geo.Net.family (panel U) ?_⟩
  intro v hv
  exact Port.uniform (I:=Tape.Wire q a) (Marked.rule U) none hv

theorem family_quiet (U : Marked.Machine q a) {e : Nat}
    (he : 0<e) (hh : (U.run e e).head= -(e:Int)) :
    EventuallyPeriodic (Loss (coded (family U) e)) ↔ Second.Quiet (U.reports e) := by
  have hs : Port.Evolves (Marked.rule U) (mark e) (Marked.recordsAt U e) :=
    Marked.local_rule U he hh
  exact (Port.dedicated (I:=Tape.Wire q a) (R:=Marked.rule U) (f:=Marked.recordsAt U e)
    (v:=mark e) hs (mark_large he) none).trans (Marked.quiet_iff U e).symm

def Universal (H : Nat → Rules) :=
  ∀ (T : Binary.Program) (w : Binary.Bits),
    EventuallyPeriodic (Loss (coded H (Marked.portNo T w))) ↔
      ∃ k, ¬Binary.Accepts T (Second.arg w k)

theorem universal : ∃ H F N M I, Series H F N M I ∧ Universal H := by
  obtain ⟨q,a,U,hU⟩ := Marked.universal
  obtain ⟨F,N,M,I,hF⟩ := family_series U
  refine ⟨family U,F,N,M,I,hF,fun T w => ?_⟩
  exact (family_quiet U (Marked.port_pos T w) (hU T w).1).trans (hU T w).2

end StopOctal.One17
