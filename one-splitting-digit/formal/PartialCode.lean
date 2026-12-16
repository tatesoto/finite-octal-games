import TapeStep

/-!
Source model and effective control-state coding. A transition reads a
state and a symbol, and is either undefined (halting) or an instruction
to write, move by one cell or stay put, and change state. The tape is
bi-infinite. A finite input word occupies cells 0,...,L-1; the head
starts at zero, including when L=0. There are no terminal sentinels.
-/
namespace StopOctal.Partial
open StopOctal.Tape

structure Spec (q a : Nat) where
  start : Fin q
  blank : Fin a
  transition : Fin q → Fin a → Option (Action q a)

variable {q a L : Nat}

/-- A finite external table, if a list of instructions rather than a
finite-domain transition function is preferred. -/
structure Table (q a : Nat) where
  start : Fin q
  blank : Fin a
  instructions : Vector (Vector (Option (Action q a)) a) q

def Table.spec (t : Table q a) : Spec q a where
  start := t.start
  blank := t.blank
  transition s v := (t.instructions[s.val])[v.val]

def Spec.table (P : Spec q a) : Table q a :=
  ⟨P.start,P.blank,Vector.ofFn (fun s => Vector.ofFn (P.transition s))⟩

theorem table_equiv (P : Spec q a) : P.table.spec=P := by
  cases P
  simp [Spec.table,Table.spec]

/-- Contents of the first k copied symbols. -/
def loaded (P : Spec q a) (u : List (Fin a)) (k : Nat) (i : Int) : Fin a :=
  if 0≤i ∧ i<(k:Int) then u[i.toNat]?.getD P.blank else P.blank

def initial (P : Spec q a) (u : List (Fin a)) : Config q a :=
  ⟨P.start,0,loaded P u u.length⟩

def instruction (P : Spec q a) (c : Config q a) :=
  P.transition c.state (c.tape c.head)

def execute (c : Config q a) (d : Action q a) : Config q a :=
  ⟨d.state,c.head+delta d.move,fun z => if z=c.head then d.write else c.tape z⟩

def tick (P : Spec q a) (c : Config q a) : Option (Config q a) :=
  (instruction P c).map (execute c)

def run (P : Spec q a) (u : List (Fin a)) : Nat → Option (Config q a)
  | 0 => some (initial P u)
  | t+1 => (run P u t).bind (tick P)

def Halts (P : Spec q a) (u : List (Fin a)) : Prop :=
  ∃ t c, run P u t=some c ∧ instruction P c=none

theorem halts_iff (P : Spec q a) (u : List (Fin a)) :
    Halts P u ↔ ∃ t, run P u t=none := by
  constructor
  · rintro ⟨t,c,he,hf⟩
    exact ⟨t+1,by rw [run,he];simp [tick,hf]⟩
  · rintro ⟨t,h⟩
    induction t with
    | zero => cases h
    | succ t ih =>
      rw [run] at h
      cases hc : run P u t with
      | none => exact ih hc
      | some c =>
        rw [hc] at h
        exact ⟨t,c,hc,by simpa [tick] using h⟩

/-- Code 0 is the absorbing report, 1,...,q run the original control,
the next L states copy the input and the final L states rewind. -/
inductive State (q L : Nat) where
  | stopped
  | machine : Fin q → State q L
  | copy : Fin L → State q L
  | back : Fin L → State q L

def count (q L : Nat) := 1+q+L+L

def code : State q L → Fin (count q L)
  | .stopped => ⟨0,by unfold count; omega⟩
  | .machine i => ⟨1+i.val,by unfold count;omega⟩
  | .copy i => ⟨1+q+i.val,by unfold count;omega⟩
  | .back i => ⟨1+q+L+i.val,by unfold count;omega⟩

def decode (i : Fin (count q L)) : State q L :=
  if h0 : i.val=0 then .stopped
  else if h : i.val<1+q then .machine ⟨i.val-1,by omega⟩
  else if h : i.val<1+q+L then .copy ⟨i.val-1-q,by omega⟩
  else .back ⟨i.val-1-q-L,by have := i.isLt;unfold count at this;omega⟩

theorem decode_code (s : State q L) : decode (code s)=s := by
  cases s with
  | stopped => rfl
  | machine i =>
    simp [code,decode,show 1+i.val<1+q by omega]
  | copy i =>
    simp [code,decode,show ¬1+q+i.val<1+q by omega,show 1+q+i.val<1+q+L by omega]
    apply Fin.ext; simp;omega
  | back i =>
    simp [code,decode,show ¬1+q+L+i.val<1+q by omega,show ¬1+q+L+i.val<1+q+L by omega]
    apply Fin.ext; simp;omega

theorem code_decode (i : Fin (count q L)) : code (decode i)=i := by
  apply Fin.ext
  unfold decode
  split
  · simp [code, *]
  · split
    · simp [code]; omega
    · split <;> simp [code] <;> omega

def backState (P : Spec q a) (L k : Nat) : State q L :=
  if h : 0<k ∧ k≤L then .back ⟨k-1,by omega⟩ else .machine P.start

def copyState (P : Spec q a) (L k : Nat) : State q L :=
  if h : k<L then .copy ⟨k,h⟩ else backState P L L

def encodeAction (L : Nat) (d : Action q a) : Action (count q L) a :=
  ⟨code (.machine d.state),d.write,d.move⟩

def command (P : Spec q a) (u : List (Fin a)) (s : State q u.length)
    (v : Fin a) : Action (count q u.length) a :=
  match s with
  | .stopped => ⟨code .stopped,v,.stay⟩
  | .machine r =>
    match P.transition r v with
    | none => ⟨code .stopped,v,.stay⟩
    | some d => encodeAction u.length d
  | .copy i =>
    ⟨code (copyState P u.length (i.val+1)), u.get i, .right⟩
  | .back i =>
    ⟨code (backState P u.length i.val),v,.left⟩

def isStopped : State q L → Bool
  | .stopped => true
  | _ => false

/-- Blank-start total machine, with exactly one reporting state. -/
def compile (P : Spec q a) (u : List (Fin a)) : Machine (count q u.length) a where
  start := code (copyState P u.length 0)
  blank := P.blank
  transition s v := command P u (decode s) v
  report s := isStopped (decode s)

theorem transition_code (P : Spec q a) (u : List (Fin a)) (s : State q u.length)
    (v : Fin a) :
    (compile P u).transition (code s) v=command P u s v := by
  simp [compile,decode_code]

theorem report_code (P : Spec q a) (u : List (Fin a)) (s : State q u.length) :
    (compile P u).report (code s)=isStopped s := by
  simp [compile,decode_code]

theorem report_unique (P : Spec q a) (u : List (Fin a)) (s : Fin (count q u.length)) :
    (compile P u).report s=true ↔ s=code .stopped := by
  constructor
  · intro h
    change isStopped (decode s)=true at h
    cases hs : decode s with
    | stopped => exact (code_decode s).symm.trans (congrArg code hs)
    | _ => rw [hs] at h; cases h
  · rintro rfl; exact report_code P u .stopped

end StopOctal.Partial


