import TapeStep

/-! A marked machine makes an ordinary step first. Only on entry
into the specified positive time e does it change the new state and
the symbol under the *new* head. The mark itself never moves it. -/
namespace StopOctal.Marked

structure Machine (q a : Nat) where
  start : Fin q
  blank : Fin a
  action : Fin q → Fin a → Tape.Action q a
  report : Fin q → Bool
  shock : Fin q → Fin a → Fin q × Fin a

namespace Machine
variable {q a : Nat} (M : Machine q a)

def base : Tape.Machine q a := ⟨M.start,M.blank,M.action,M.report⟩

def inject (c : Tape.Config q a) : Tape.Config q a :=
  let z := M.shock c.state (c.tape c.head)
  ⟨z.1,c.head,fun x => if x=c.head then z.2 else c.tape x⟩

def run (e : Nat) : Nat → Tape.Config q a
  | 0 => Tape.initial M.base
  | t+1 =>
    let c := Tape.advance M.base (run e t)
    if t+1=e then M.inject c else c

def reports (e t : Nat) : Bool := M.report (M.run e t).state

theorem inject_head (c : Tape.Config q a) : (M.inject c).head=c.head := rfl

theorem run_step (e t : Nat) :
    M.run e (t+1) =
      if t+1=e then M.inject (Tape.advance M.base (M.run e t))
      else Tape.advance M.base (M.run e t) := by rw [run]

end Machine
export Machine (base inject run reports)

end StopOctal.Marked
