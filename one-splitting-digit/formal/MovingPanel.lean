import MovingDriver

/-! A single entry point with local game conditions and a reader-aware
logical program. No whole board is supplied by these implications. -/
namespace Moving.Assembly
open StopOctal Binary WordCode Moving.Registry Moving.Serial Moving.Terminal
open StopOctal.Second.Universal (unrank)

structure Panel {a : Parameters} {s : Nat} {P : Pulse} {w : Bits}
    (d : Driver a s P w) (R : Rules) (v : Nat → Prop) where
  circuit : Circuit d.circuit R
  reference : Background a s v R
  layout : Layout
  period : layout.C=a.C
  distance : layout.d=a.d
  groups : Contacts layout s d.circuit.signals.recs R
  low : Rows.low R
  paint : (size d.circuit.signals.recs).finite →
    ∀ j, j<a.C → Lift.Paint d.circuit.signals (Lift.column (game R) a.C j)

namespace Panel

variable {a : Parameters} {s : Nat} {P : Pulse} {w : Bits}
    {d : Driver a s P w} {R : Rules} {v : Nat → Prop}

theorem correct (e : Panel d R v) : Local a s d.circuit.signals R v :=
  local_of_ports e.circuit e.reference e.period e.distance e.groups e.paint

theorem all_periods (e : Panel d R v) :
    (∀ h, Per (Loss (game R)) h ↔ a.C∣h ∧ Per d.circuit.signals.del (h/a.C)) ∧
    (∀ h, Per (game R) h ↔ (size d.circuit.signals.recs).finite ∧ a.C∣h ∧
      Per d.circuit.signals.gates (h/a.C)) :=
  Lift.both_periods (d.circuit.lifted e.correct)

theorem event_readout (e : Panel d R v) :
    Events a s (game R) v (P.stats w) ∧
      Timed P w 49 (game R) (diff v (Loss (game R)) (a.T s)) := by
  have h := d.circuit.lifted e.correct
  exact d.circuit.result (Lift.compiled h) (d.circuit.local_ceiling h)

end Panel

structure Specification (L : Line) (Q : Pulse) : Prop where
  base : (∀ n, game (parse L.U) n≤5) ∧ ∃ n, game (parse L.U) n=5
  reference : PeriodFrom L.reference 0 L.a.C
  marks : ∀ e, Nonempty (Inert.Isolated (L.G e) (L.pos e))
  inputs : ∀ e, ∃ d : Driver L.a (L.s e) Q (unrank e),
    Nonempty (Panel d (parse (L.word e 4)) L.reference)

def RowCounts (L : Line) (Q : Pulse) :=
  ∀ e, let R := parse (L.word e 4)
       let amounts := (outcomes Q e).u
       (∀ k, amounts=Count.of k → Rows.Bijection R (fun i => i<30+2*k)) ∧
       (¬amounts.finite → Rows.Bijection R (fun _ => True))

variable {Q : Pulse} {G : Line}

theorem Specification.certificate (h : Specification G Q) : Certificate G Q := by
  refine ⟨h.base,h.reference,h.marks,fun e => ?_⟩
  obtain ⟨d,⟨p⟩⟩ := h.inputs e
  exact ⟨d.circuit,p.correct⟩

theorem Specification.rows (h : Specification G Q) : RowCounts G Q := by
  intro e
  obtain ⟨_,⟨p⟩⟩ := h.inputs e
  exact h.certificate.rows e p.low

theorem Specification.clock (h : Specification G Q) (i : Nat) :
    G.a.M=256 ∧ 1<G.a.beta ∧ Clock.Fits G.a (G.s i) := by
  obtain ⟨d,_⟩ := h.inputs i
  refine ⟨d.mult,d.fits.hβ,?_⟩
  have e := d.fits.hbound
  rw [d.fits.hb,d.fits.hl] at e
  unfold Clock.Fits Clock.widths Clock.copies Clock.pad
  rw [d.mult]
  exact e

/-- The finite stand-alone reader at every calibrated address. For a
reader embedded in a halting program, use Driver.before/Reader.before_stop
only through the last available prefix. -/
theorem Specification.reader (h : Specification G Q) (m n : Nat) :
    ∃ X Y, Frame.System.Physical (27*G.s (code m n))
      (Clock.widths G.a (G.s (code m n))) (Clock.pad G.a) Reader.table X Y ∧
      Reader.Receives G m n (Clock.widths G.a (G.s (code m n))) X := by
  obtain ⟨hm,hb,hf⟩ := h.clock (code m n)
  exact Reader.decode hm hb hf

theorem main :
    ∃ (Q : Pulse) (M : Binary.Program), Pulse.realizes M Q ∧ Lookup.Preserves Q ∧
      ∀ L, Specification L Q →
        Classifies L ∧ L.a.floor=49 ∧ OnsetDegrees L ∧
        SlowLine L ∧ RowCounts L Q ∧ Base L := by
  obtain ⟨Q,M,hM,h,t⟩ := checked_reduction
  refine ⟨Q,M,hM,h,fun L b => ?_⟩
  obtain ⟨a,c,e,f,_,i⟩ := t L b.certificate
  exact ⟨a,c,e,f,b.rows,i⟩

end Moving.Assembly
