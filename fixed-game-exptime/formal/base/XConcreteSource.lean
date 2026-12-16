import XClockStream
import XTimeBase

set_option autoImplicit false
namespace FixedOctal.Standard
open StopOctal Tape Partial Steps
open FixedOctal Bits

/-! A deterministic binary-input Turing decider is a literal finite table
with one bit distinguishing the two kinds of halting state. The input is
on cells 0 through length-1. The definitions here use a single tape. -/
structure Decider where
  machine : Binary.Program
  label : Fin machine.q → Bool

def Life (D : Decider) (w : Word) (b : Bool) (n : Nat) : Prop :=
  ∃ t ≤ n, ∃ c, Partial.run D.machine.control.spec (D.machine.input w) t=some c ∧
    instruction D.machine.control.spec c = none ∧ D.label c.state=b

def ATime (f : Word → Bool) (T : Nat → Nat) : Prop :=
  ∃ D : Decider, ∀ w, Life D w (f w) (T w.length)

def EXP (f : Word → Bool) : Prop :=
  ∃ C d, ATime f (fun n => 2^(C*(n+1)^d))

def E (f : Word → Bool) : Prop :=
  ∃ C, ATime f (fun n => 2^(C*(n+1)))

def stopReject (D : Decider) : Partial.Spec D.machine.q D.machine.a where
  start := D.machine.control.start
  blank := D.machine.control.blank
  transition s v :=
    match D.machine.control.spec.transition s v with
    | some d => some d
    | none => if D.label s then none else some ⟨s,v,.stay⟩

def accepting (D : Decider) : Binary.Program :=
  { D.machine with control := (stopReject D).table }

def strict (name w : Word) (n : Nat) : Bool :=
  match Binary.decode name with
    | none => false
    | some M => (Partial.run M.control.spec (M.input w) (n+1)).isNone

theorem strict_law (M : Binary.Program) (w : Word) (n : Nat) :
    strict (Binary.encode M) w n = (Partial.run M.control.spec (M.input w) (n+1)).isNone := by
  simp [strict,Binary.decode_encode]

theorem accept_input (D : Decider) (w : Word) :
    (accepting D).input w=D.machine.input w := rfl

theorem accept_init (D : Decider) (w : Word) :
    Partial.initial (stopReject D) (D.machine.input w)=
    Partial.initial D.machine.control.spec (D.machine.input w) := rfl

theorem step_if_normal (D : Decider) {c d : Config D.machine.q D.machine.a}
    (h : tick D.machine.control.spec c=some d) : tick (stopReject D) c=some d := by
  have hp : (instruction D.machine.control.spec c).isSome = true := by
    unfold tick at h
    cases e : instruction D.machine.control.spec c
    · simp [e] at h
    · rfl
  cases e : instruction D.machine.control.spec c
  · simp [e] at hp
  · unfold tick
    have hg : instruction (stopReject D) c=instruction D.machine.control.spec c := by
      change (match instruction D.machine.control.spec c with | some d => some d | none => if D.label c.state then none else some ⟨c.state,c.tape c.head,.stay⟩)=instruction D.machine.control.spec c
      rw [e]
    rw [hg]
    exact h

theorem run_if_live (D : Decider) (w : Word) {n : Nat} {c : Config D.machine.q D.machine.a}
    (h : Partial.run D.machine.control.spec (D.machine.input w) n=some c) :
    Partial.run (stopReject D) (D.machine.input w) n=some c := by
  induction n generalizing c with
  | zero => simpa only [Partial.run,accept_init D] using h
  | succ n ih =>
    simp only [Partial.run] at h ⊢
    cases e : Partial.run D.machine.control.spec (D.machine.input w) n with
    | none => simp [e] at h
    | some p =>
      rw [ih e]
      simp only [e,Option.bind_some] at h
      exact step_if_normal D h

theorem rejects_stutter (D : Decider) (c : Config D.machine.q D.machine.a)
    (h : instruction D.machine.control.spec c=none) (e : D.label c.state=false) :
    tick (stopReject D) c = some c := by
  unfold tick instruction stopReject
  unfold instruction at h
  dsimp only
  rw [h,e]
  simp only [Bool.false_eq_true,ite_false,Option.map_some]
  congr 1
  rcases c with ⟨s,i,t⟩
  simp only [Partial.execute,delta,Int.add_zero,Config.mk.injEq,true_and]
  funext z
  split <;> simp_all

theorem stutter {α : Type} {f : α → Option α} {x : α} (h : f x=some x) (k : Nat) :
    iter f x k=some x := by
  induction k with
  | zero => rfl
  | succ k ih => rw [iter,ih];exact h

theorem strict_correct (D : Decider) (w : Word) (b : Bool) {N : Nat}
    (h : Life D w b N) :
    strict (Binary.encode (accepting D)) w N=b := by
  obtain ⟨t,ht,c,hc,hi,hr⟩ := h
  have g := run_if_live D w hc
  have e : (accepting D).control.spec = stopReject D := table_equiv _
  rw [strict_law,e,accept_input]
  change (Partial.run (stopReject D) (D.machine.input w) (N+1)).isNone=b
  have lf := Steps.partial_iter (stopReject D) (D.machine.input w)
  cases b with
  | false =>
    have s := rejects_stutter D c hi hr
    rw [lf] at g
    rw [lf,←Nat.add_sub_of_le (show t≤N+1 by omega),iter_add,g,Option.bind_some,stutter s]
    rfl
  | true =>
    have n : tick (stopReject D) c=none := by
      unfold instruction at hi
      simp [tick,instruction,stopReject,hi,hr]
    have j : Partial.run (stopReject D) (D.machine.input w) (t+1)=none := by
      rw [Partial.run,g];exact n
    rw [lf] at j
    rw [lf,Timed.done_le j (by omega)]
    rfl

def flip (D : Decider) : Decider := ⟨D.machine,fun q => !D.label q⟩

theorem flip_time {f : Word → Bool} {T : Nat → Nat} (h : ATime f T) :
    ATime (fun w => !f w) T := by
  rcases h with ⟨D,hD⟩
  refine ⟨flip D,fun w => ?_⟩
  rcases hD w with ⟨t,ht,c,hc,hi,hl⟩
  exact ⟨t,ht,c,hc,hi,congrArg (!·) hl⟩

theorem EXP.compl {f : Word → Bool} (h : EXP f) : EXP (fun w => !f w) := by
  rcases h with ⟨C,d,h⟩
  exact ⟨C,d,flip_time h⟩

theorem E.toEXP {f : Word → Bool} (h : E f) : EXP f := by
  rcases h with ⟨C,h⟩
  exact ⟨C,1,by simpa using h⟩

def completeInput (D : Decider) (C d : Nat) (x : Word) :=
  Mass.reduce (Binary.encode (accepting D)) x (C*(x.length+1)^d)

theorem completeInput_law (f : Word → Bool) {C d : Nat} (D : Decider)
    (hD : ∀ w,Life D w (f w) (2^(C*(w.length+1)^d))) (b : Nat) (w : Word) :
    Mass.lang strict b (completeInput D C d w)=f w := by
  simpa only [completeInput,Mass.reduce_correct] using strict_correct D w (f w) (hD w)

theorem completeInput_stream (D : Decider) (C d : Nat) :
    Stream.Prints 0 (Stream.encodeBlock (Binary.encode (accepting D)) d C [] [] (fun b => [b]))
      (completeInput D C d) := by
  have eq (w : Word) : w.flatMap (fun b => [b])=w := by
    induction w with
    | nil => rfl
    | cons b w ih => simp [ih]
  unfold completeInput
  simpa only [eq,List.nil_append,List.append_nil] using
    Stream.encodeBlock_print (Binary.encode (accepting D)) d C [] [] (fun b => [b])

/-- The physical interface supplied by the compiler composes with the
concrete finite-table simulator and the deterministic clock transducer.
The complete physical interface hS is supplied externally. -/
theorem reduce_game {ed : Edits} {c Z J : Nat} {S : Nat → Prop}
    (P : Port ed Z J S) (hc : 0<c) (hj : 65*J<FixedOctal.Block.Q c) (hz : Z<FixedOctal.Block.Q c)
    (b : Nat) (hS : Port.Selects c S (fun w => Mass.lang strict b w=true))
    {f : Word → Bool} (h : EXP f) :
    ∃ d, ∃ B : Stream.Block (d+1), ∃ F : Word → Word,
      Stream.Prints 0 B F ∧
      (∀ w, FixedOctal.Wins (ed.rules true true) (F w) ↔ f w=true) := by
  rcases h with ⟨C,d,D,hD⟩
  refine ⟨d,Stream.octalReduction (Binary.encode (accepting D)) d C c Z J,
    fun w => FixedOctal.Block.encode c Z J (completeInput D C d w),?_,?_⟩
  · exact Stream.octalReduction_print _ _ _ _ _ _
  · intro w
    rw [←completeInput_law f D hD b w]
    exact (P.reduction hc hj hz hS _).1

end FixedOctal.Standard

