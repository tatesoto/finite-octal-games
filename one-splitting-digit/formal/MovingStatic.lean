import MovingPanel
import MovingColumns

/-! The generic painted-column requirement of Panel is redundant when
all moving residues are among the actual switch columns, and every
switch is retained in the observable vector. -/
namespace Moving.Assembly
open StopOctal Binary WordCode Moving.Early Moving.Serial Moving.Registry Moving.Terminal
open StopOctal.Second.Universal (unrank)

theorem member {u : List Sig} {X : Sig} (h : X∈u) :
    ∃ i, ∀ w, display u w i ↔ X w := by
  induction u with
  | nil => cases h
  | cons Y u ih =>
    rcases List.mem_cons.mp h with rfl|e
    · exact ⟨0,fun _ => Iff.rfl⟩
    · obtain ⟨i,hi⟩ := ih e
      exact ⟨i+1,hi⟩

variable {a : Parameters} {s : Nat} {P : Pulse} {w : Bits}
  {R : Rules} {v : Sig} {d : Driver a s P w}

/-- The index and input vary; LocalData supplies only facts used at
that index. In particular this does not provide a global allocation of
addresses, nor does it hide an assumption about periods of SG. -/
structure LocalData (d : Driver a s P w) (R : Rules) (v : Sig) where
  circuit : Circuit d.circuit R
  observed : ∀ i, circuit.pulses i∈d.circuit.wires
  reference : Switch.Background a s (game R) v
  layout : Layout
  period : layout.C=a.C
  distance : layout.d=a.d
  groups : Contacts layout s d.circuit.signals.recs R
  low : Rows.low R
  fixed : Switch.Fixed circuit.p a.Z s layout d.circuit.signals.recs (game R)

namespace LocalData
variable (h : LocalData d R v)

theorem reads : Switch.Displays h.circuit.pulses d.circuit.signals := by
  intro i
  rcases coordinate d.circuit.wires i with e|⟨X,hx,he⟩
  · exact .inl e
  · obtain ⟨j,rfl⟩ := h.circuit.includes X hx
    exact .inr ⟨j,he⟩

theorem all : Switch.Taps d.circuit.signals h.circuit.pulses :=
  fun i => member (h.observed i)

theorem board : Switch.Board h.circuit.p a s h.circuit.N R h.circuit.key
    h.layout v d.circuit.signals h.circuit.pulses :=
  ⟨h.circuit.count,h.period,h.distance,h.circuit.options,h.circuit.erase,h.reference,
    d.circuit.ledger h.groups,h.fixed,h.circuit.wiring,h.circuit.reads.symm,h.reads,h.all⟩

def panel : Panel d R v where
  circuit := h.circuit
  reference := by
    refine ⟨h.reference.base,h.reference.mark,?_,?_⟩
    · rintro n ⟨t,_,rfl⟩
      exact h.reference.zero _
    · intro n hn off
      apply h.reference.outside _ hn
      rintro ⟨j,rfl⟩
      have hj := Nat.le_of_mul_le_mul_right (Nat.le_of_add_le_add_left hn) a.pos
      exact off ⟨j+19*s,by omega,by rw [addr,Nat.add_sub_cancel]⟩
  layout := h.layout
  period := h.period
  distance := h.distance
  groups := h.groups
  low := h.low
  paint := (Switch.assemble h.board).write

end LocalData

structure Inputs (L : Line) (Q : Pulse) : Prop where
  base : (∀ n, game (parse L.U) n≤5) ∧ ∃ n, game (parse L.U) n=5
  reference : PeriodFrom L.reference 0 L.a.C
  marks : ∀ e, Nonempty (Inert.Isolated (L.G e) (L.pos e))
  inputs : ∀ e, ∃ d : Driver L.a (L.s e) Q (unrank e),
    Nonempty (LocalData d (parse (L.word e 4)) L.reference)

theorem Inputs.toSpec {L : Line} {Q : Pulse} (h : Inputs L Q) : Specification L Q := by
  refine ⟨h.base,h.reference,h.marks,fun e => ?_⟩
  obtain ⟨d,⟨t⟩⟩ := h.inputs e
  exact ⟨d,⟨t.panel⟩⟩

theorem from_local :
    ∃ (Q : Pulse) (M : Binary.Program), Pulse.realizes M Q ∧ Lookup.Preserves Q ∧
      ∀ L, Inputs L Q →
        Classifies L ∧ L.a.floor=49 ∧ OnsetDegrees L ∧
        SlowLine L ∧ RowCounts L Q ∧ Base L := by
  obtain ⟨Q,M,hM,h,t⟩ := main
  exact ⟨Q,M,hM,h,fun L b => t L b.toSpec⟩

end Moving.Assembly
