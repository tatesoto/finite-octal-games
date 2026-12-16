import XPacket

/-! The simulation phase processes one transition of the target per
transition of a literal finite-alphabet one-tape machine. No input marker
or distinguishability assumption on the target letters is used. -/
set_option autoImplicit false
namespace FixedOctal.Packet
open StopOctal Steps Listed FixedOctal Bits Standard Tape

inductive Phase where
  | scan | last | back
  deriving DecidableEq

instance : Listed Phase where
  all := [.scan,.last,.back]
  mem p := by cases p <;> simp

variable (A : Format) (D : Decider)

abbrev State := Sum Phase (Fin D.machine.q × Fin A.K)
abbrev Cell := Bool × (Fin A.K → Fin D.machine.a)
abbrev Conf := Single.Conf (State A D) (Cell A D)
abbrev Act := State A D × Cell A D × Move

instance cells : Listed (Cell A D) := by
  letI : Inhabited (Fin D.machine.a) := ⟨D.machine.low⟩
  exact inferInstanceAs (Listed (Bool × (Fin A.K → Fin D.machine.a)))

def blank : Cell A D := (false, fun _ => D.machine.control.blank)

def sym (w : Word) (p : Int) : Fin D.machine.a :=
  if 0≤p then ((D.machine.input w)[p.toNat]?).getD D.machine.control.blank
  else D.machine.control.blank

def raw (w : Word) : Cell A D :=
  (true,fun j => sym D w j.val)

def front : Cell A D := (false,fun j => sym D A.front (slot A (-1) j))

def transit (j : Fin A.K) (x : Cell A D) (d : Action D.machine.q D.machine.a) : Act A D :=
  (.inr (d.state,(advance A j d.move).1),
    (false,put x.2 j d.write),(advance A j d.move).2)

def cpu : Single.CPU (State A D) (Cell A D) where
  start := .inl .scan
  blank := blank A D
  letter b := raw A D (A.data b)
  instr
  | .inl .scan,x =>
    if x.1 then some (.inl .scan,x,.right) else some (.inl .last,raw A D (A.data false),.right)
  | .inl .last,_ => some (.inl .back,raw A D A.trail,.left)
  | .inl .back,x =>
    if x.1 then some (.inl .back,x,.left)
    else some (.inr (D.machine.control.start,first A),front A D,.stay)
  | .inr (q,j),x =>
    (D.machine.control.spec.transition q (x.2 j)).map (transit A D j x)

def Sim (s : Conf A D) (c : Config D.machine.q D.machine.a) :=
  ∃ j : Fin A.K, s.pc=.inr (c.state,j) ∧ slot A s.pos j=c.head ∧
    ∀ p i,(s.tape p).2 i=c.tape (slot A p i)

variable {A D} {s : Conf A D} {c : Config D.machine.q D.machine.a}

theorem sim_tick (h : Sim A D s c) {y : Config D.machine.q D.machine.a}
    (e : Partial.tick D.machine.control.spec c=some y) :
    ∃ t,Single.step (cpu A D) s=some t ∧ Sim A D t y := by
  obtain ⟨j,hq,hp,ht⟩ := h
  unfold Partial.tick at e
  cases a : Partial.instruction D.machine.control.spec c with
  | none => rw [a] at e;contradiction
  | some d =>
    rw [a,Option.map_some,Option.some.injEq] at e
    subst y
    refine ⟨Single.act s (transit A D j (s.tape s.pos) d),?_,
      (advance A j d.move).1,rfl,?_,?_⟩
    · rw [Single.step,hq]
      change ((D.machine.control.spec.transition c.state ((s.tape s.pos).2 j)).map
        (transit A D j (s.tape s.pos))).map (Single.act s) = _
      rw [ht,hp,show D.machine.control.spec.transition c.state (c.tape c.head)=some d from a]
      rfl
    · change slot A (s.pos+delta (advance A j d.move).2) _ = c.head+delta d.move
      rw [slide,hp]
    · intro p i
      change (put s.tape s.pos (false,put (s.tape s.pos).2 j d.write) p).2 i =
        if slot A p i=c.head then d.write else c.tape (slot A p i)
      simp only [←hp,slot_inj]
      by_cases pp : p=s.pos
      · subst p
        by_cases ij : i=j <;> simp [put,ij,ht]
      · simp [put,pp,ht]

theorem sim_halt (h : Sim A D s c) (e : Partial.instruction D.machine.control.spec c=none) :
    Single.step (cpu A D) s=none := by
  obtain ⟨j,hq,hp,ht⟩ := h
  rw [Single.step,hq]
  change ((D.machine.control.spec.transition c.state ((s.tape s.pos).2 j)).map
        (transit A D j (s.tape s.pos))).map (Single.act s) = _
  rw [ht,hp,show D.machine.control.spec.transition c.state (c.tape c.head)=none from e]
  rfl

theorem sim_iter (h : Sim A D s c) {y : Config D.machine.q D.machine.a} {n : Nat}
    (e : iter (Partial.tick D.machine.control.spec) c n=some y) :
    ∃ t, iter (Single.step (cpu A D)) s n=some t ∧ Sim A D t y := by
  induction n generalizing y with
  | zero => cases e;exact ⟨s,rfl,h⟩
  | succ n ih =>
    rw [iter] at e
    cases a : iter (Partial.tick D.machine.control.spec) c n with
    | none => rw [a] at e;contradiction
    | some z =>
      rw [a,Option.bind_some] at e
      obtain ⟨v,hv,f⟩ := ih a
      obtain ⟨t,ht,g⟩ := sim_tick f e
      exact ⟨t,by rw [iter,hv,Option.bind_some];exact ht,g⟩

variable (A D)
def label : State A D → Bool
  | .inl _ => false
  | .inr (q,_) => D.label q

def wrapperMachine : Decider where
  machine := Single.compile (cpu A D)
  label q := label A D (Listed.decode q)

end FixedOctal.Packet
