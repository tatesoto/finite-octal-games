import XConcreteSource
import XTape

set_option autoImplicit false
namespace FixedOctal.Standard
open StopOctal Tape Partial Steps
open FixedOctal Bits

def corner (D : Decider) := D.machine.q+2

def normal (D : Decider) (q : Fin D.machine.q) : Fin (corner D) :=
  ⟨q.val+2,by unfold corner;omega⟩

def finished (D : Decider) (b : Bool) : Fin (corner D) :=
  ⟨if b then 1 else 0,by cases b <;> simp [corner] <;> omega⟩

def liftAction (D : Decider) (d : Action D.machine.q D.machine.a) :
    Action (corner D) D.machine.a :=
  ⟨normal D d.state,d.write,d.move⟩

def latch (D : Decider) : Machine (corner D) D.machine.a where
  start := normal D D.machine.control.start
  blank := D.machine.control.blank
  transition q v :=
    if h : 2≤q.val then
      let i : Fin D.machine.q := ⟨q.val-2,by have := q.isLt;unfold corner at this;omega⟩
      match D.machine.control.spec.transition i v with
      | some d => liftAction D d
      | none => ⟨finished D (D.label i),v,.stay⟩
    else ⟨q,v,.stay⟩
  report q := decide (q.val=1)

def embed (D : Decider) (c : Config D.machine.q D.machine.a) :
    Config (corner D) D.machine.a :=
  ⟨normal D c.state,c.head,c.tape⟩

def latched (D : Decider) (b : Bool) (c : Config D.machine.q D.machine.a) :
    Config (corner D) D.machine.a :=
  ⟨finished D b,c.head,c.tape⟩

theorem latch_action (D : Decider) (c : Config D.machine.q D.machine.a) :
    Tape.action (latch D) (embed D c)=
      match Partial.instruction D.machine.control.spec c with
      | some d => liftAction D d
      | none => ⟨finished D (D.label c.state),c.tape c.head,.stay⟩ := by
  have e : 2≤(normal D c.state).val := by simp [normal]
  have h : (⟨(normal D c.state).val-2,by have := c.state.isLt;simp [normal]⟩ : Fin D.machine.q)=c.state := by
    apply Fin.ext
    simp [normal]
  simp [Tape.action,latch,embed,e,Partial.instruction,h]

theorem latch_nonterm (D : Decider) (c : Config D.machine.q D.machine.a)
    {d : Action D.machine.q D.machine.a}
    (h : Partial.instruction D.machine.control.spec c=some d) :
    Tape.advance (latch D) (embed D c)=embed D (Partial.execute c d) := by
  unfold Tape.advance
  rw [latch_action,h];rfl

theorem latch_term (D : Decider) (c : Config D.machine.q D.machine.a)
    (h : Partial.instruction D.machine.control.spec c=none) :
    Tape.advance (latch D) (embed D c)=latched D (D.label c.state) c := by
  unfold Tape.advance
  rw [latch_action,h]
  simp only [latched,embed,delta,Int.add_zero,Config.mk.injEq,true_and]
  funext i
  by_cases hi : i=c.head <;> simp [hi]

theorem frozen (D : Decider) (b : Bool) (c : Config D.machine.q D.machine.a) :
    Tape.advance (latch D) (latched D b c)=latched D b c := by
  have e : ¬2≤(finished D b).val := by cases b <;> simp [finished]
  simp only [Tape.advance,Tape.action,latch,latched,e,dite_false,delta,Int.add_zero,
    Config.mk.injEq,true_and]
  funext i
  by_cases hi : i=c.head <;> simp [hi]

def seed (D : Decider) (w : Word) := Partial.loaded D.machine.control.spec (D.machine.input w) w.length

theorem latch_prefix (D : Decider) (w : Word) {n : Nat} {c : Config D.machine.q D.machine.a}
    (h : Partial.run D.machine.control.spec (D.machine.input w) n=some c) :
    FixedOctal.Tape.evolve (latch D) (seed D w) n=embed D c := by
  induction n generalizing c with
  | zero =>
    cases h
    simp only [FixedOctal.Tape.evolve,FixedOctal.Tape.started,embed,Partial.initial,seed,latch,
      Binary.input_length]
    rfl
  | succ n ih =>
    rw [Partial.run] at h
    cases e : Partial.run D.machine.control.spec (D.machine.input w) n with
    | none => simp [e] at h
    | some u =>
      rw [FixedOctal.Tape.evolve,ih e]
      simp only [e,Option.bind_some,Partial.tick] at h
      cases e' : Partial.instruction D.machine.control.spec u with
      | none => simp [e'] at h
      | some d =>
        rw [e',Option.map_some,Option.some.injEq] at h
        rw [←h]
        exact latch_nonterm D u e'

theorem latch_after (D : Decider) (w : Word) {n : Nat} {c : Config D.machine.q D.machine.a}
    (h : Partial.run D.machine.control.spec (D.machine.input w) n=some c)
    (h' : Partial.instruction D.machine.control.spec c=none) (k : Nat) :
    FixedOctal.Tape.evolve (latch D) (seed D w) (n+1+k)=latched D (D.label c.state) c := by
  induction k with
  | zero =>
    simp only [FixedOctal.Tape.evolve,latch_prefix D w h,latch_term D c h']
  | succ k ih =>
    rw [show n+1+(k+1)=n+1+k+1 by omega,FixedOctal.Tape.evolve,ih]
    exact frozen D _ _

theorem report_from_origin (D : Decider) (w : Word)
    {n t : Nat} {c : Config D.machine.q D.machine.a} {b : Bool}
    (h : Partial.run D.machine.control.spec (D.machine.input w) n=some c)
    (h' : Partial.instruction D.machine.control.spec c=none)
    (answer : D.label c.state=b) (at_origin : c.head=0) (enough : n+1≤t) :
    let out := FixedOctal.Tape.evolve (latch D) (seed D w) t
    out.head=0 ∧ (latch D).report out.state=b := by
  rw [←Nat.add_sub_of_le enough,latch_after D w h h',answer]
  exact ⟨at_origin,by cases b <;> rfl⟩

/-- A finite-state latch with a general (not necessarily finite) tape seed. -/
theorem latch_iter (D : Decider) (u : Int→Fin D.machine.a) {n : Nat}
    {c : Config D.machine.q D.machine.a}
    (h : iter (Partial.tick D.machine.control.spec)
      ⟨D.machine.control.start,0,u⟩ n=some c) :
    FixedOctal.Tape.evolve (latch D) u n=embed D c := by
  induction n generalizing c with
  | zero => cases h;rfl
  | succ n ih =>
    rw [iter] at h
    cases e : iter (Partial.tick D.machine.control.spec) ⟨D.machine.control.start,0,u⟩ n with
    | none => simp [e] at h
    | some x =>
      rw [FixedOctal.Tape.evolve,ih e]
      simp only [e,Option.bind_some,Partial.tick] at h
      cases e' : Partial.instruction D.machine.control.spec x with
      | none => simp [e'] at h
      | some d =>
        rw [e',Option.map_some,Option.some.injEq] at h
        rw [←h]
        exact latch_nonterm D x e'

theorem latch_forever (D : Decider) (u : Int→Fin D.machine.a)
    {n : Nat} {c : Config D.machine.q D.machine.a}
    (h : iter (Partial.tick D.machine.control.spec) ⟨D.machine.control.start,0,u⟩ n=some c)
    (h' : Partial.instruction D.machine.control.spec c=none) (k : Nat) :
    FixedOctal.Tape.evolve (latch D) u (n+1+k)=latched D (D.label c.state) c := by
  induction k with
  | zero => rw [Nat.add_zero,FixedOctal.Tape.evolve,latch_iter D u h,latch_term D c h']
  | succ k ih =>
    rw [show n+1+(k+1)=n+1+k+1 by omega,FixedOctal.Tape.evolve,ih]
    exact frozen D _ _

end FixedOctal.Standard

namespace FixedOctal.Absorb
open StopOctal Steps Standard

variable {Q A : Type} [Listed Q] [DecidableEq Q] [Listed A] [DecidableEq A]

def decoder (M : Single.CPU Q A) (label : Q→Bool) : Decider where
  machine := Single.compile M
  label p := label (Listed.decode p)

def compiled (M : Single.CPU Q A) (label : Q→Bool) :
    StopOctal.Tape.Machine (Listed.size Q+2) (Listed.size A) := latch (decoder M label)

theorem trace (M : Single.CPU Q A) (label : Q→Bool)
    (u : Int→A) {n:Nat} {c:Single.Conf Q A}
    (h : iter (Single.step M) ⟨M.start,0,u⟩ n=some c) :
    Tape.evolve (compiled M label) (fun z=>Listed.code (u z)) n=
      embed (decoder M label) (Single.pack c) := by
  apply latch_iter
  change iter (Partial.tick (Single.machine M).table.spec)
    (Single.pack ⟨M.start,0,u⟩) n=some (Single.pack c)
  rw [Partial.table_equiv,Single.packed_iter,h,Option.map_some]

theorem reported (M : Single.CPU Q A) (label : Q→Bool)
    (u : Int→A) {n t:Nat} {c:Single.Conf Q A}
    (h : iter (Single.step M) ⟨M.start,0,u⟩ n=some c)
    (halt : Single.step M c=none) (here : c.pos=0) (time : n<t) :
    let out := Tape.evolve (compiled M label) (fun z=>Listed.code (u z)) t
    out.head=0 ∧ (compiled M label).report out.state=label c.pc := by
  have h₁ : iter (Partial.tick (Single.machine M).table.spec)
      (Single.pack ⟨M.start,0,u⟩) n=some (Single.pack c) := by
    rw [Partial.table_equiv,Single.packed_iter,h,Option.map_some]
  have h₂ : Partial.instruction (Single.machine M).table.spec (Single.pack c)=none := by
    rw [Partial.table_equiv]
    have e : Partial.tick (Single.machine M) (Single.pack c)=none := by
      rw [Single.packed_step,halt,Option.map_none]
    unfold Partial.tick at e
    cases u : Partial.instruction (Single.machine M) (Single.pack c) with
    | none => rfl
    | some d => simp [u] at e
  have he := latch_forever (decoder M label) (fun z=>Listed.code (u z)) h₁ h₂ (t-(n+1))
  rw [Nat.add_sub_of_le time] at he
  have hb : (decoder M label).label (Single.pack c).state=label c.pc :=
    congrArg label (Listed.decode_code c.pc)
  rw [hb] at he
  unfold compiled
  erw [he]
  exact ⟨here,by cases label c.pc <;> rfl⟩

end FixedOctal.Absorb


