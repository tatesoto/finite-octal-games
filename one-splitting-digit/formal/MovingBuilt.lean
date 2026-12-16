import MovingAssembly

/-! Last composition. There is one universal total source, independently
of the choice of word and split locations. It suffices to implement its
logical runs and prove the board properties. Neither the existence of
the board nor a particular interpreter on the logical grid is asserted. -/
namespace Moving.Assembly
open StopOctal Binary WordCode Moving.Registry Moving.Lookup Moving.Serial
open StopOctal.Second.Universal (unrank)

def Base (L : Line) :=
  ((∀ n, game (parse L.U) n≤5) ∧ ∃ n, game (parse L.U) n=5) ∧
  ∀ i (b : Fin 8), 4≤b.val → game (parse (L.word i b))=L.G i

def Board (L : Line) (Q : Pulse) := Base L ∧
  ∀ e, ∃ r : Run L.a (L.s e) Q (unrank e),
    Compiled L.a (L.s e) r.signals (L.G e) L.reference

def LocalBoard (L : Line) (Q : Pulse) := Base L ∧
  ∀ e, ∃ r : Run L.a (L.s e) Q (unrank e),
    Compiled L.a (L.s e) r.signals (L.G e) L.reference ∧
    Ceiling L.a (L.s e) r.signals (L.G e)

variable {Q : Pulse} {L : Line}

theorem Board.physical (h : Board L Q) : Physical L (outcomes Q) := by
  refine ⟨h.1.1,h.1.2,fun e => ?_⟩
  obtain ⟨r,hr⟩ := h.2 e
  exact ⟨r.signals,hr,r.programmed⟩

theorem Board.parameters (h : Board L Q) :
    L.a.M=256 ∧ L.a.seed=9 ∧ L.a.floor=49 := by
  obtain ⟨r,_⟩ := h.2 0
  exact ⟨r.mult,r.seed,L.a.guarded r.seed⟩

theorem LocalBoard.board (h : LocalBoard L Q) : Board L Q := by
  refine ⟨h.1,fun e => ?_⟩
  obtain ⟨r,hr,_⟩ := h.2 e
  exact ⟨r,hr⟩

theorem LocalBoard.timed (h : LocalBoard L Q) : OnePhysical L Q := by
  refine ⟨h.board.physical,fun e => ?_⟩
  obtain ⟨r,hr,hz⟩ := h.2 e
  exact r.timed hr hz

def SlowLine (L : Line) :=
  ∀ (r : Rate) {A : Bits → Prop} {u v : Profile}, Prescribable A u v →
    ∃ a, L.Exact (code a) A u v ∧ ∀ w,
      let g := SG (L.family (code a)) w
      Slow r 49 g (diff L.reference (Loss g) (L.cutoffAt (code a) w))

theorem LocalBoard.slow (h : LocalBoard L Q) (p : Preserves Q) : SlowLine L := by
  intro r A u v hp
  obtain ⟨a,h1,h2⟩ := slow_line (p.timed h.timed) r hp
  rw [h.board.parameters.2.2] at h2
  exact ⟨a,h1,h2⟩

theorem reduction :
    ∃ (Q : Pulse) (M : Binary.Program), Pulse.realizes M Q ∧ Preserves Q ∧
      ∀ L, (Board L Q → Classifies L ∧ L.a.floor=49) ∧
        (LocalBoard L Q → SlowLine L) := by
  obtain ⟨Q,M,hM,h⟩ := Lookup.table
  exact ⟨Q,M,hM,h,fun _ => ⟨fun b => ⟨sufficient h.universal b.physical,
    b.parameters.2.2⟩,fun b => b.slow h⟩⟩

end Moving.Assembly
