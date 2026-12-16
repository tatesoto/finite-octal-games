import MovingCertificate

/-! Composition with the local option ledger. This is the intermediate
conditional theorem in the package. There is still no proof that the
particular octal address pattern satisfies the following certificate. -/
namespace Moving.Assembly
open StopOctal Binary WordCode Moving.Registry Moving.Serial Moving.Terminal
open StopOctal.Second.Universal (unrank)
open StopOctal.Transducer (ReducesTo)

structure Local (a : Parameters) (s : Nat) (V : Signals) (R : Rules)
    (p : Nat → Prop) : Prop where
  groups : ∃ l : Layout, l.C=a.C ∧ l.d=a.d ∧ Contacts l s V.recs R
  lost : Lift.Erasures a s V.del p (game R)
  read : Lift.Reads a s V (game R)
  paint : (size V.recs).finite → ∀ j, j<a.C → Lift.Paint V (Lift.column (game R) a.C j)

theorem Run.lifted {a : Parameters} {s : Nat} {P : Pulse} {w : Bits}
    {R : Rules} {p : Nat → Prop} (r : Run a s P w)
    (b : Local a s r.signals R p) : Lift.Ledger a s r.signals R p := by
  obtain ⟨l,hc,hd,h⟩ := b.groups
  exact ⟨⟨l,hc,hd,r.ledger h⟩,b.lost,b.read,b.paint⟩

structure Certificate (L : Line) (Q : Pulse) : Prop where
  base : (∀ n, game (parse L.U) n≤5) ∧ ∃ n, game (parse L.U) n=5
  periodic : PeriodFrom L.reference 0 L.a.C
  marks : ∀ e, Nonempty (Inert.Isolated (L.G e) (L.pos e))
  gates : ∀ e, ∃ r : Run L.a (L.s e) Q (unrank e),
    Local L.a (L.s e) r.signals (parse (L.word e 4)) L.reference

def RowLaw (L : Line) (Q : Pulse) := ∀ e, let R := parse (L.word e 4)
  let amounts := (outcomes Q e).u
  Rows.low R →
    (∀ k, amounts=Count.of k → Rows.Bijection R (fun i => i<30+2*k)) ∧
    (¬amounts.finite → Rows.Bijection R (fun _ => True))

def OnsetDegrees (L : Line) :=
  ∀ X : Bits → Prop, Transducer.SigmaOne X → (∃ w, X w) → (∃ w, ¬X w) →
    ∃ a, Single.Witness L a X ∧ Transducer.SigmaOne (OnsetSet (L.family (code a))) ∧
      ReducesTo X (OnsetSet (L.family (code a))) ∧ ReducesTo (OnsetSet (L.family (code a))) X ∧
      (¬Transducer.SigmaOne (fun w => ¬X w) → ¬Single.Dominated (L.family (code a)))

variable {Q : Pulse} {L : Line}

theorem Certificate.implementation (c : Certificate L Q) : LocalBoard L Q := by
  refine ⟨⟨c.base,fun e => ?_⟩,fun e => ?_⟩
  · obtain ⟨h⟩ := c.marks e
    exact Inert.inert (L.beyond e) h
  · obtain ⟨r,b⟩ := c.gates e
    have h := r.lifted b
    exact ⟨r,Lift.compiled h,r.local_ceiling h⟩

theorem Certificate.rows (c : Certificate L Q) : RowLaw L Q := by
  intro e
  obtain ⟨r,b⟩ := c.gates e
  exact r.rows (r.lifted b)

theorem Certificate.degree (c : Certificate L Q) (hp : Lookup.Preserves Q) :
    OnsetDegrees L := by
  intro X
  exact Single.degree (c.implementation.board.physical.implements hp.universal) c.periodic

/-- No premise posits a prescribed SG height, terminal rank, period
lift, clock period, sparse bound, universal enumeration or schedule.
All remaining hypotheses are visible in Certificate, Local and Run. -/
theorem checked_reduction :
    ∃ (Q : Pulse) (M : Binary.Program), Pulse.realizes M Q ∧ Lookup.Preserves Q ∧
      ∀ L, Certificate L Q → Classifies L ∧ L.a.floor=49 ∧
        OnsetDegrees L ∧ SlowLine L ∧ RowLaw L Q ∧ Base L := by
  obtain ⟨Q,M,hM,h⟩ := Lookup.table
  refine ⟨Q,M,hM,h,fun L c => ?_⟩
  have e := c.implementation
  exact ⟨sufficient h.universal e.board.physical,e.board.parameters.2.2,c.degree h,
    e.slow h,c.rows,e.1⟩

end Moving.Assembly
