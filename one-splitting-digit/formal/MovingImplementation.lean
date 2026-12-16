import MovingArms
import MovingStatic

/-! End-to-end composition conditional on two remaining constructions:
a logical driver for the selected source and a proof of the physical
incidence and signal equations of the finite code. -/
namespace Moving.Assembly
open StopOctal Binary WordCode Moving.Early Moving.Serial Moving.Registry Moving.Terminal
open StopOctal.Second.Universal (unrank)

variable {a : Parameters} {s : Nat} {Q : Pulse} {w : Bits}
  {R : Rules} {v : Sig} {d : Driver a s Q w}

structure Incidence (d : Driver a s Q w) (R : Rules) (v : Sig) where
  ι : Type
  indices : List ι
  total : Frame.Network.Covers indices
  places : Switch.Places ι
  N : Switch.Program ι
  del : ι
  pair : Bool → ι
  groups : Layout
  hits : Switch.Contacts places a s N R del groups v pair
  low : Rows.low R
  pulse : ι → Sig
  solved : Switch.Solves (27*s) (8*(s+a.beta)) N pulse
  erase : pulse del=d.circuit.signals.del
  record : pulse (pair false)=d.circuit.signals.recs
  match_all : ∀ X, X∈d.circuit.wires ↔ ∃ i, X=pulse i

namespace Incidence
variable (e : Incidence d R v)

theorem names :
    Switch.Names a s e.N e.del e.pair d.circuit.signals e.pulse := by
  refine ⟨e.solved,e.erase,e.record,?_,?_⟩
  · intro j
    rcases coordinate d.circuit.wires j with h|⟨X,hx,he⟩
    · exact .inl h
    · obtain ⟨i,rfl⟩ := (e.match_all X).mp hx
      exact .inr ⟨i,he⟩
  · exact fun i => member ((e.match_all _).mpr ⟨i,rfl⟩)

def toCircuit : Circuit d.circuit R where
  ι := e.ι
  keys := e.indices
  total := e.total
  p := e.places
  count := e.hits.scale
  N := e.N
  pulses := e.pulse
  wiring := e.solved
  options := e.hits.switches
  includes := fun X => (e.match_all X).mp
  key := e.del
  reads := e.erase.symm
  erase := e.hits.eraser

def toLocal : LocalData d R v where
  circuit := e.toCircuit
  observed := fun i => (e.match_all _).mpr ⟨i,rfl⟩
  reference := e.hits.background
  layout := e.groups
  period := e.hits.terminal_scale
  distance := e.hits.terminal_split
  groups :=
    let t := (Switch.board e.hits e.names).terminal
    ⟨t.outside,t.contacts⟩
  low := e.low
  fixed := (Switch.board e.hits e.names).fixed

include e in
theorem readout :
    Events a s (game R) v (Q.stats w) ∧ Timed Q w 49 (game R) (diff v (Loss (game R)) (a.T s)) :=
  e.toLocal.panel.event_readout

end Incidence

/-- No conclusion here asserts that these data have been constructed.
The type permits separate circuit descriptions at different addresses;
the actual split-free prefix and progression are fixed across them. -/
structure Implementation (L : Line) (Q : Pulse) : Prop where
  base : (∀ n, game (parse L.U) n≤5) ∧ ∃ n, game (parse L.U) n=5
  reference : PeriodFrom L.reference 0 L.a.C
  marks : ∀ e, Nonempty (Inert.Isolated (L.G e) (L.pos e))
  inputs : ∀ e, ∃ d : Driver L.a (L.s e) Q (unrank e),
    Nonempty (Incidence d (parse (L.word e 4)) L.reference)

theorem Implementation.data {L : Line} (h : Implementation L Q) : Inputs L Q := by
  refine ⟨h.base,h.reference,h.marks,fun e => ?_⟩
  obtain ⟨u,⟨p⟩⟩ := h.inputs e
  exact ⟨u,⟨p.toLocal⟩⟩

theorem fixed_source :
    ∃ (Q : Pulse) (M : Binary.Program), Pulse.realizes M Q ∧ Lookup.Preserves Q ∧
      ∀ L, Implementation L Q →
        Classifies L ∧ L.a.floor=49 ∧ OnsetDegrees L ∧
        SlowLine L ∧ RowCounts L Q ∧ Base L := by
  obtain ⟨Q,M,hM,h,t⟩ := from_local
  exact ⟨Q,M,hM,h,fun L b => t L b.data⟩

end Moving.Assembly
