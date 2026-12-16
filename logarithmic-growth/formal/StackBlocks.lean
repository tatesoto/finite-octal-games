import RegisterNames

/-!
Relocatable stack-machine blocks. A block's local labels are finite.
The distinguished target none exits the block; in an enclosing program
it is replaced by the specified continuation. The executable assembler
preserves all successful finite runs.
-/
namespace StopOctal.Stack

variable {Q U R : Type}

def Command.mapPC (f : Q → U) : Command Q R → Command U R
  | .halt => .halt
  | .goto q => .goto (f q)
  | .push r b q => .push r b (f q)
  | .pop r e x y => .pop r (f e) (f x) (f y)

theorem relabel [DecidableEq R] (s : Store R) (f : Q → U) (c : Command Q R) :
    act s (c.mapPC f)=(act s c).map (fun x => (f x.1,x.2)) := by
  cases c with
  | halt | goto _ | push _ _ _ => rfl
  | pop r e x y =>
    cases h : s r with
    | nil => simp [act,Command.mapPC,h]
    | cons b t => cases b <;> simp [act,Command.mapPC,h]

end StopOctal.Stack

namespace StopOctal.Assembler
open StopOctal.Steps StopOctal.Listed StopOctal.Stack

abbrev Memory := Store Nat

structure Block where
  Label : Type
  [names : Listed Label]
  [dec : DecidableEq Label]
  first : Label
  cmd : Label → Command (Option Label) Nat

attribute [instance] Block.names Block.dec

def Block.flow (B : Block) : Program (Option B.Label) Nat where
  start := some B.first
  code
    | none => .halt
    | some q => B.cmd q
  input := 0

abbrev Block.State (B : Block) := Stack.State (Option B.Label) Nat

def Block.entry (B : Block) (s : Memory) : B.State := (some B.first,s)
def Block.exit (B : Block) (s : Memory) : B.State := (none,s)

def Block.Runs (B : Block) (s t : Memory) :=
  Reach (step B.flow) (B.entry s) (B.exit t)

def link {Q U : Type} (f : Q → U) (k : Option U) : Option Q → Option U
  | none => k
  | some q => some (f q)

variable {B C : Block} {s t : Memory}

theorem lift_reach {α β : Type} {f : α → Option α} {g : β → Option β}
    (m : α → β) (h : ∀ x y, f x=some y → g (m x)=some (m y))
    {x y : α} (p : Reach f x y) : Reach g (m x) (m y) := by
  obtain ⟨n,hn⟩ := p
  refine ⟨n,?_⟩
  induction n generalizing y with
  | zero =>
    cases hn
    rfl
  | succ n ih =>
    rw [iter] at hn
    cases he : iter f x n with
    | none => rw [he] at hn; cases hn
    | some z =>
      rw [he] at hn
      rw [iter,ih he]
      exact h z y hn

theorem Block.Runs.embed (h : B.Runs s t) (C : Block) (f : B.Label → C.Label)
    (k : Option C.Label)
    (he : ∀ q, C.cmd (f q)=(B.cmd q).mapPC (link f k)) :
    Reach (step C.flow) (some (f B.first),s) (k,t) := by
  apply lift_reach (f:=step B.flow)
    (fun x : B.State => (link f k x.1,x.2)) _ (x:=B.entry s) (y:=B.exit t) h
  rintro ⟨o,s⟩ y hy
  cases o with
  | none => cases hy
  | some q =>
    change act s (B.cmd q)=some y at hy
    change act s (C.cmd (f q))=_
    rw [he,relabel,hy]
    rfl

def skip : Block where
  Label := Unit
  first := ()
  cmd _ := .goto none

def push (r : Nat) (b : Bool) : Block where
  Label := Unit
  first := ()
  cmd _ := .push r b none

def seq (B C : Block) : Block where
  Label := Sum B.Label C.Label
  first := .inl B.first
  cmd
    | .inl q => (B.cmd q).mapPC (link Sum.inl (some (.inr C.first)))
    | .inr q => (C.cmd q).mapPC (link Sum.inr none)

theorem skip_run (s : Memory) : skip.Runs s s :=
  (Jump.one (f:=step skip.flow) (x:=skip.entry s) (y:=skip.exit s) rfl).reach

theorem push_run (r : Nat) (b : Bool) (s : Memory) :
    (push r b).Runs s (put s r (b::s r)) :=
  (Jump.one (f:=step (push r b).flow) (x:=(push r b).entry s)
    (y:=(push r b).exit (put s r (b::s r))) rfl).reach

theorem Block.Runs.seq {u : Memory} (h : B.Runs s t) (k : C.Runs t u) :
    (Assembler.seq B C).Runs s u :=
  (h.embed (Assembler.seq B C) Sum.inl (some (.inr C.first)) (fun _ => rfl)).trans
    (k.embed (Assembler.seq B C) Sum.inr none (fun _ => rfl))

/-- Pop r; the empty branch always returns. For nonempty branches,
again=true loops back to the test after execution of the branch. -/
def fork (r : Nat) (empty zero one : Block) (again : Bool) : Block where
  Label := Sum Unit (Sum empty.Label (Sum zero.Label one.Label))
  first := .inl ()
  cmd
    | .inl () => .pop r (some (.inr (.inl empty.first)))
                        (some (.inr (.inr (.inl zero.first))))
                        (some (.inr (.inr (.inr one.first))))
    | .inr (.inl q) => (empty.cmd q).mapPC (link (fun x => .inr (.inl x)) none)
    | .inr (.inr (.inl q)) => (zero.cmd q).mapPC
        (link (fun x => .inr (.inr (.inl x))) (if again then some (.inl ()) else none))
    | .inr (.inr (.inr q)) => (one.cmd q).mapPC
        (link (fun x => .inr (.inr (.inr x))) (if again then some (.inl ()) else none))

variable {r : Nat} {E Z O : Block} {b : Bool} {xs : Binary.Bits}

theorem fork_empty (h : s r=[]) (k : E.Runs s t) (Z O : Block) (a : Bool) :
    (fork r E Z O a).Runs s t := by
  have hh := k.embed (fork r E Z O a) (fun x => .inr (.inl x)) none (fun _ => rfl)
  apply Reach.trans _ hh
  apply Jump.reach
  apply Jump.one
  simp [step,Block.entry,Block.flow,fork,act,h]

theorem fork_test (h : s r=b::xs) (k : (if b then O else Z).Runs (put s r xs) t)
    (E : Block) (a : Bool) :
    let C := fork r E Z O a
    Jump (step C.flow) (C.entry s) (if a then C.entry t else C.exit t) := by
  cases b with
  | false =>
    have hh := k.embed (fork r E Z O a) (fun x => .inr (.inr (.inl x)))
      (if a then some (.inl ()) else none) (fun _ => rfl)
    cases a <;> apply Jump.trans _ hh <;> apply Jump.one <;>
      simp [step,Block.entry,Block.flow,fork,act,h]
  | true =>
    have hh := k.embed (fork r E Z O a) (fun x => .inr (.inr (.inr x)))
      (if a then some (.inl ()) else none) (fun _ => rfl)
    cases a <;> apply Jump.trans _ hh <;> apply Jump.one <;>
      simp [step,Block.entry,Block.flow,fork,act,h]

def branch (r : Nat) (E Z O : Block) := fork r E Z O false
def drain (r : Nat) (Z O : Block) := fork r skip Z O true

theorem branch_empty (h : s r=[]) (k : E.Runs s t) (Z O : Block) :
    (branch r E Z O).Runs s t := fork_empty h k Z O false

theorem branch_bit (h : s r=b::xs) (k : (if b then O else Z).Runs (put s r xs) t)
    (E : Block) : (branch r E Z O).Runs s t :=
  (fork_test h k E false).reach

theorem drain_empty (h : s r=[]) (Z O : Block) :
    (drain r Z O).Runs s s := fork_empty h (skip_run s) Z O true

theorem drain_jump (h : s r=b::xs) (k : (if b then O else Z).Runs (put s r xs) t) :
    Jump (step (drain r Z O).flow) ((drain r Z O).entry s) ((drain r Z O).entry t) :=
  fork_test h k skip true

theorem drain_bit {u : Memory} (h : s r=b::xs)
    (k : (if b then O else Z).Runs (put s r xs) t) (l : (drain r Z O).Runs t u) :
    (drain r Z O).Runs s u :=
  ((drain_jump h k).trans l).reach

theorem Block.Runs.stops (h : B.Runs s t) : Stops (step B.flow) (B.entry s) :=
  Reach.stops_iff h |>.mpr (Stops.now rfl)

end StopOctal.Assembler


