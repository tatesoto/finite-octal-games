import BinaryTable
import MacroSteps
import FiniteNames

/-!
A finite-control abstraction compiled to the exact binary-input
partial table format. Both state and tape-symbol lists are finite;
multiple names for one label are harmless because generated runs
only use the canonical name.
-/
namespace StopOctal.Single
open StopOctal.Steps StopOctal.Listed StopOctal.Tape

structure CPU (Q A : Type) where
  start : Q
  blank : A
  letter : Bool → A
  instr : Q → A → Option (Q × A × Move)

structure Conf (Q A : Type) where
  pc : Q
  pos : Int
  tape : Int → A

variable {Q A : Type}

def initial (M : CPU Q A) (w : Binary.Bits) : Conf Q A :=
  ⟨M.start,0,fun i =>
    if 0≤i then (w[i.toNat]?.map M.letter).getD M.blank else M.blank⟩

def act (c : Conf Q A) (d : Q × A × Move) : Conf Q A :=
  ⟨d.1,c.pos+delta d.2.2,put c.tape c.pos d.2.1⟩

def step (M : CPU Q A) (c : Conf Q A) : Option (Conf Q A) :=
  (M.instr c.pc (c.tape c.pos)).map (act c)

variable [Listed Q] [DecidableEq Q] [Listed A] [DecidableEq A]

def actionCode (d : Q × A × Move) : Tape.Action (size Q) (size A) :=
  ⟨code d.1,code d.2.1,d.2.2⟩

def machine (M : CPU Q A) : Partial.Spec (size Q) (size A) where
  start := code M.start
  blank := code M.blank
  transition q a := (M.instr (decode q) (decode a)).map actionCode

abbrev compile (M : CPU Q A) : Binary.Program :=
  ⟨size Q,size A,(machine M).table,code (M.letter false),code (M.letter true)⟩

def pack (c : Conf Q A) : Tape.Config (size Q) (size A) :=
  ⟨code c.pc,c.pos,fun i => code (c.tape i)⟩

theorem packed_act (c : Conf Q A) (d : Q × A × Move) :
    Partial.execute (pack c) (actionCode d)=pack (act c d) := by
  unfold Partial.execute pack actionCode act
  simp
  funext i
  by_cases h : i=c.pos <;> simp [put,h]

theorem packed_step (M : CPU Q A) (c : Conf Q A) :
    Partial.tick (machine M) (pack c)=(step M c).map pack := by
  simp only [Partial.tick,Partial.instruction,machine,pack,decode_code,step]
  cases M.instr c.pc (c.tape c.pos) with
  | none => rfl
  | some d => exact congrArg some (packed_act c d)

theorem packed_input (M : CPU Q A) (w : Binary.Bits) :
    (compile M).input w=w.map (fun b => code (M.letter b)) := by
  apply List.map_inj_left.mpr
  intro b _
  cases b <;> rfl

theorem packed_init (M : CPU Q A) (w : Binary.Bits) :
    Partial.initial (machine M) ((compile M).input w) = pack (initial M w) := by
  rw [packed_input]
  simp only [Partial.initial,machine,pack,initial,List.length_map]
  congr 1
  funext i
  simp only [Partial.loaded,List.getElem?_map]
  by_cases h : 0≤i
  · by_cases hi : i.toNat<w.length
    · simp [h,show i<(w.length:Int) by omega]
    · simp [h,show ¬i<(w.length:Int) by omega]
  · simp [h]

theorem packed_iter (M : CPU Q A) (c : Conf Q A) (n : Nat) :
    iter (Partial.tick (machine M)) (pack c) n=(iter (step M) c n).map pack := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [iter,iter,ih]
    cases iter (step M) c n with
    | none => rfl
    | some d => exact packed_step M d

theorem correct (M : CPU Q A) (w : Binary.Bits) :
    Binary.Accepts (compile M) w ↔ Stops (step M) (initial M w) := by
  change Partial.Halts (machine M).table.spec ((compile M).input w) ↔ _
  rw [Partial.table_equiv,partial_halts,packed_init]
  simp [Stops,packed_iter]

end StopOctal.Single


