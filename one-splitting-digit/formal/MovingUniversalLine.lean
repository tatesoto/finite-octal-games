import MovingMarkedMex

/-!
# A universal line of ordinary finite octal games

This is the closed composition.  First discharge the move ledger for
every issued word, then instantiate a fixed finite source, interpreter,
table and network. All previous compiler, placement and painting
interfaces used below are proved, not extra hypotheses of the result.
-/
namespace Moving.AddressBook
open StopOctal Binary WordCode Moving.Addr Moving.Uniform Moving.Serial Moving.Lattice
open Moving.Assembly Moving.Registry

variable {ι : Type} {D : Design ι} {K : Fabric D} {L : Line}
  {A : Catalogue.Index K.erase (K.raise false) (K.raise true)}
  {β B k : Nat} {h : top A.n<β} {U : OctalWord}

theorem Issued.mex (m : Issued K A (Demand.J A.n) β h U B k L) :
    MarkCheck K A L ∧ Checks K A (Demand.J A.n) L ∧ Nonempty (Palette L D K) := by
  obtain ⟨P⟩ := m.1
  have hb : top A.n<L.a.beta := by rw [m.2.1];exact h
  have hs : ∀e, top A.n<L.s e := fun e => by have := m.2.2.2.2.2.2.1 e;omega
  have q := local_checks P hb hs (P.complete_checks hb hs)
  exact ⟨P.mark_check hb,q,⟨P.palette (remaining P hs q)⟩⟩

theorem classified {Q : Pulse} (p : Lookup.Preserves Q) (s : Specification L Q) :
    Physical L (outcomes Q) ∧ Implements L ∧ Feed.Conclusions Q L := by
  have c := s.certificate
  have e := c.implementation
  have f := e.board.physical
  exact ⟨f,f.implements p.universal,sufficient p.universal f,e.board.parameters.2.2,
    c.degree p,e.slow p,s.rows,e.1⟩

/-- The construction is simultaneous. The prefix is chosen before
the minimum separation B. All sufficiently large exponents work. -/
theorem universal_board :
    ∃ (Q : Pulse) (M : Binary.Program), Pulse.realizes M Q ∧ Lookup.Preserves Q ∧
    ∃ (q a : Nat) (d : Device q a), d.Interpreter Q ∧
    ∃ (K : Fabric d.design) (A : Catalogue.Index K.erase (K.raise false) (K.raise true)),
      ∀ β (h : top A.n<β), ∃ U, Clean U ∧
      ∀ B, ∃ k₀, ∀ k, k₀≤k → ∃ L, Issued K A (Demand.J A.n) β h U B k L ∧
        MarkCheck K A L ∧ Checks K A (Demand.J A.n) L ∧ Specification L Q ∧
        Physical L (outcomes Q) ∧ Implements L ∧ Feed.Conclusions Q L := by
  obtain ⟨Q,M,u,f⟩ := Lookup.table
  obtain ⟨q,a,d,p⟩ := Feed.interpreter Q
  obtain ⟨K⟩ := weave d.design.B d.design.allKeys d.design.D d.design.R
  obtain ⟨A⟩ := Catalogue.catalogue (J:=d.design) K
  refine ⟨Q,M,u,f,q,a,d,p,K,A,fun β hb => ?_⟩
  obtain ⟨U,c,r⟩ := issue (D:=d.design) K A (Demand.book A.many A.odd) β hb
  refine ⟨U,c,fun B => ?_⟩
  obtain ⟨k₀,t⟩ := r B
  refine ⟨k₀,fun k hk => ?_⟩
  obtain ⟨L,m⟩ := t k hk
  obtain ⟨w,g,⟨picture⟩⟩ := m.mex
  have s := (picture.implementation (d.machine m.2.2.2.2.2.1 p)).data.toSpec
  exact ⟨L,m,w,g,s,classified f s⟩

/-- A compact, assumption-free statement for use by subsequent work. -/
theorem universal_line :
    ∃ (L : Line) (Q : Pulse), Implements L ∧ Feed.Conclusions Q L ∧
      Least L.reference L.a.C ∧ PeriodFrom L.reference 0 L.a.C ∧
      ∀ e (b : Fin 8), 4≤b.val →
        game (parse (L.word e b))=L.G e ∧
        ∀ d, allow (parse (L.word e b)) 2 d ↔ d=L.pos e := by
  obtain ⟨Q,_,_,_,_,_,_,_,_,A,f⟩ := universal_board
  obtain ⟨_,_,r⟩ := f (top A.n+1) (Nat.lt_succ_self _)
  obtain ⟨k,t⟩ := r 0
  obtain ⟨L,m,_,_,s,_,u,g⟩ := t k (Nat.le_refl k)
  exact ⟨L,Q,u,g,m.2.2.2.2.2.2.2.2.2.1,s.reference,fun e b h => ⟨g.2.2.2.2.2.2 e b h,L.split e h⟩⟩

/-- Joint qualitative classification with actual one-heap normal play. -/
theorem joint_normal :
    ∃ L : Line, L.a.floor=49 ∧ Base L ∧
    ∀ A B D, (∃ r, Subprogression L r ∧
      (∀ w, EP (SG (physicalFamily L r) w) ↔ A w) ∧
      (∀ w, Bounded (SG (physicalFamily L r) w) ↔ B w) ∧
      (∀ w, EP (fun n => NormalPlay.losing (parse (physicalFamily L r w)) [n]) ↔ D w)) ↔
      Admissible A B D := by
  obtain ⟨L,_,_,g,_⟩ := universal_line
  refine ⟨L,g.2.1,g.2.2.2.2.2,fun A B D => ?_⟩
  rw [←g.1.1 A B D]
  constructor
  · rintro ⟨r,t,h,j,k⟩
    refine ⟨r,t,h,j,fun w => ?_⟩
    change EP (fun n => game (parse (physicalFamily L r w)) n=0) ↔ D w
    simpa only [NormalPlay.single] using k w
  · rintro ⟨r,t,h⟩
    exact ⟨r,t,h.sg,h.bounded,h.normal⟩

end Moving.AddressBook
