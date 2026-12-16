import TransducerRegister

/-! A one-cell final transition erases the origin mark. All other
cells are already literal output symbols or blanks. -/
namespace StopOctal.Transducer
open Binary Steps Listed Assembler

open Stack

variable {Q R : Type} [DecidableEq R] (M : Stack.Program Q R)

def cleanBit (x : Stack.Cell R) : Stack.Cell R := (false,x.2)

def finishStep (x : Stack.Cell R) :
    Option (Control Q × Stack.Cell R × Tape.Move) → Option (Option (Control Q) × Stack.Cell R × Tape.Move)
  | none => some (none,cleanBit x,.stay)
  | some (q,y,d) => some (some q,y,d)

def headCPU : Single.CPU (Option (Control Q)) (Stack.Cell R) where
  start := some (cpu M).start
  blank := Stack.blank
  letter := Stack.letter M.input
  instr
    | none, _ => none
    | some q, x => finishStep x ((cpu M).instr q x)

def live (c : CellState Q R) : Single.Conf (Option (Control Q)) (Stack.Cell R) :=
  ⟨some c.pc,c.pos,c.tape⟩

theorem live_step (c c' : CellState Q R) (h : Single.step (cpu M) c=some c') :
    Single.step (headCPU M) (live c)=some (live c') := by
  change (finishStep (c.tape c.pos) ((cpu M).instr c.pc (c.tape c.pos))).map
    (Single.act (live c))=_
  unfold Single.step at h
  cases he : (cpu M).instr c.pc (c.tape c.pos) with
  | none => simp [he] at h
  | some k =>
    rw [he] at h
    obtain rfl := Option.some.inj h
    rfl

omit [DecidableEq R] in
theorem overwrite_tape (t : Int → Stack.Cell R) (h : (t 0).1=false) :
    put (put t 0 (mark (t 0))) 0 (cleanBit (put t 0 (mark (t 0)) 0))=t := by
  funext i
  by_cases hi : i=0
  · subst i
    simp [put,cleanBit,mark,←h]
  · simp [put,hi]

theorem raw_clean (r : R) (w : Bits) :
    put (image (load r w)) 0 (cleanBit (image (load r w) 0))=raw r w := by
  rw [←init_tape]
  apply overwrite_tape
  exact congrArg Prod.fst (raw_pos r w 0)

theorem final_step (q : Q) (w : Bits) (h : M.code q=.halt) :
    Single.step (headCPU M) (live (represent (q,load M.input w)))=
      some (Final (headCPU M) none w) := by
  have hx := macro_halt M (q,load M.input w) (by simp [Stack.step,h,Stack.act])
  have hi := Option.map_eq_none_iff.mp hx
  let c := represent (q,load M.input w)
  change (finishStep (c.tape c.pos) ((cpu M).instr c.pc (c.tape c.pos))).map
    (Single.act (live c))=_
  rw [hi,finishStep]
  change some (Single.Conf.mk none 0
    (put (image (load M.input w)) 0 (cleanBit (image (load M.input w) 0))))=_
  rw [raw_clean]
  rfl

theorem reach_cpu {x y : Stack.State Q R} (h : Reach (Stack.step M) x y) :
    Reach (Single.step (cpu M)) (represent x) (represent y) := by
  obtain ⟨n,hn⟩ := h
  induction n generalizing y with
  | zero =>
    obtain rfl := Option.some.inj hn
    exact .refl _ _
  | succ n ih =>
    rw [iter] at hn
    cases he : iter (Stack.step M) x n with
    | none => simp [he] at hn
    | some z =>
      rw [he] at hn
      exact (ih he).trans (macro_step M z y hn).reach

theorem clean_run {q : Q} {u v : Bits}
    (h : Reach (Stack.step M) (Stack.initial M u) (q,load M.input v)) (hh : M.code q=.halt) :
    Reach (Single.step (headCPU M)) (Single.initial (headCPU M) u)
      (Final (headCPU M) none v) := by
  have hc := (Jump.one (initialize_step M u)).reach.trans (reach_cpu M h)
  exact (lift_reach live (live_step M) hc).trans (Jump.one (final_step M q v hh)).reach

variable [Listed Q] [DecidableEq Q] [Listed R]

def table := Single.compile (headCPU M)

theorem table_clean : Clean (table M) := by
  apply clean_of_letters
  · intro h
    have e := congrArg (fun c => c.2 M.input) h
    simp [headCPU,Stack.letter,put] at e
  · intro b h
    have e := congrArg (fun c => c.2 M.input) h
    simp [headCPU,Stack.letter,Stack.blank,put] at e

theorem table_writes {q : Q} {u v : Bits}
    (h : Reach (Stack.step M) (Stack.initial M u) (q,load M.input v)) (hh : M.code q=.halt) :
    Writes (table M) u v :=
  packed (clean_run M h hh) rfl

/-- Any total reduction previously given as an effective, reusable
stack program also has a conventional finite one-head transducer. -/
theorem of_effective {f : Bits → Bits} (h : Effective.Computes (Effective.inputCtx id) f) :
    Computes f := by
  obtain ⟨B,hB⟩ := block_of_total h
  refine ⟨table (compress B.flow),table_clean _,fun w => ?_⟩
  exact table_writes _ (block_ready (hB w)) rfl

end StopOctal.Transducer

