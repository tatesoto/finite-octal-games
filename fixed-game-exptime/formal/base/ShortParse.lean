import XTimeBase

set_option autoImplicit false
/-! An ordinary Boolean-stack program with one extra finite-state
instruction reading the next bit. The position counter is not inspectable
by the program. -/
namespace FixedOctal.Parse
open StopOctal Listed

structure Code (Q R : Type) where
  start : Q
  code : Q → Option (Stack.Command Q R)
  read : Q → Bool → Q

abbrev State (Q R : Type) := Q × Nat × Stack.Store R

def step {Q R : Type} [DecidableEq R] (M : Code Q R) (bits : Nat → Bool)
    (z : State Q R) : Option (State Q R) :=
  match M.code z.1 with
  | none => some (M.read z.1 (bits z.2.1),z.2.1+1,z.2.2)
  | some cmd => (Stack.act z.2.2 cmd).map (fun y => (y.1,z.2.1,y.2))

structure Registers (R : Type) where
  width : R
  mirror : R
  temp : R
  wm : width≠mirror
  wt : width≠temp
  mt : mirror≠temp

inductive Q where
  | boot
  | measure
  | extend
  | first (keep : Bool)
  | scan (saved : Option Bool)
  | consume (saved : Option Bool)
  | transfer (saved : Option Bool)
  | last (saved : Option Bool)
  | restore (saved : Option Bool)
  | replace (saved : Option Bool)
  | emit (saved : Option Bool)
  | clear
  | finish
  | write (bit : Bool)
  | done
  deriving DecidableEq

instance : Listed Q where
  all := [.boot,.measure,.extend,.first false,.first true,.clear,.finish,.write false,.write true,.done] ++
    ([none,some false,some true] : List (Option Bool)).flatMap (fun b =>
      [.scan b,.consume b,.transfer b,.last b,.restore b,.replace b,.emit b])
  mem v := by
    cases v
    all_goals try rfl
    all_goals try rename_i b; cases b
    all_goals try rename_i t; cases t
    all_goals decide

variable {R : Type}

def parser (r : Registers R) : Code Q R where
  start := .boot
  code
    | .boot | .measure | .first _ | .consume _ | .last _ => none
    | .extend => some (.push r.width true .measure)
    | .scan b => some (.pop r.width (.last b) (.consume b) (.consume b))
    | .transfer b => some (.push r.mirror true (.scan b))
    | .restore b => some (.pop r.mirror (.emit b) (.replace b) (.replace b))
    | .replace b => some (.push r.width true (.restore b))
    | .emit none => some (.goto (.first true))
    | .emit (some b) => some (.push r.temp b (.first true))
    | .clear => some (.pop r.mirror .finish .clear .clear)
    | .finish => some (.pop r.temp .done (.write false) (.write true))
    | .write b => some (.push r.width b .finish)
    | .done => some .halt
  read
    | .boot,_ => .measure
    | .measure,b => if b then .first false else .extend
    | .first k,b => .scan (if k then some b else none)
    | .consume b,_ => .transfer b
    | .last v,b => if b then .restore v else .clear
    | _,_ => .done

theorem halted (r : Registers R) : (parser r).code .done=some .halt := rfl

end FixedOctal.Parse

