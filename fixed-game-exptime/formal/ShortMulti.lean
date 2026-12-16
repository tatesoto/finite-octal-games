import XConcreteSource

set_option autoImplicit false
/-!
Deterministic multitape machines with a fixed finite number of
two-sided tapes. Heads start at zero; the input begins at zero on
one distinguished tape; the other tapes are blank. Each transition
reads, writes and moves on every tape simultaneously. No bound or
clock is part of a machine.
-/
namespace FixedOctal.Multi
open StopOctal Steps Listed Tape Bits

structure Machine where
  q : Nat
  a : Nat
  k : Nat
  start : Fin q
  blank : Fin a
  letter : Bool → Fin a
  input : Fin k
  transition : Fin q → (Fin k → Fin a) →
    Option (Fin q × (Fin k → Fin a) × (Fin k → Move))
  report : Fin q → Bool

namespace Machine
variable (M : Machine)

abbrev State := Fin M.q
abbrev TapeId := Fin M.k
abbrev Symbol := Fin M.a
abbrev Moves := M.TapeId → Move
abbrev Update := M.State × (M.TapeId → M.Symbol) × M.Moves

structure Config where
  state : M.State
  head : M.TapeId → Int
  tape : M.TapeId → Int → M.Symbol

def startAt (w : Word) : M.Config :=
  ⟨M.start,fun _ => 0,fun i z =>
    if i=M.input ∧ 0≤z then (w[z.toNat]?.map M.letter).getD M.blank else M.blank⟩

def read (c : M.Config) (i : M.TapeId) := c.tape i (c.head i)

def commit (c : M.Config) (u : M.Update) : M.Config :=
  ⟨u.1,fun i => c.head i + delta (u.2.2 i),fun i => put (c.tape i) (c.head i) (u.2.1 i)⟩

def step (c : M.Config) : Option M.Config :=
  (M.transition c.state (M.read c)).map (M.commit c)

def Life (w : Word) (b : Bool) (n : Nat) : Prop :=
  ∃ t ≤ n, ∃ c, iter M.step (M.startAt w) t=some c ∧
    M.transition c.state (M.read c)=none ∧ M.report c.state=b

/-! Each column stores the two cells with relative coordinates
−1−j and j, for all tapes. An absent physical cell is a delimiter.
The forward pass handles all pushes and keeps popped tracks intact;
the return pass handles all pops from their one-cell right neighbors. -/
abbrev Col := M.TapeId → M.Symbol × M.Symbol
abbrev Cell := Option M.Col
def white : M.Col := fun _ => (M.blank,M.blank)

def column (c : M.Config) (j : Nat) : M.Col := fun i =>
  (c.tape i (c.head i-1-j),c.tape i (c.head i+j))

def contains (c : M.Config) (n : Nat) : Prop :=
  0<n ∧ ∀ j,n≤j → M.column c j=M.white

def front (v : M.TapeId → M.Symbol) (a : M.Col) : M.Col :=
  fun i => ((a i).1,v i)

def edited (c : M.Config) (u : M.Update) : Nat → M.Col
  | 0 => M.front u.2.1 (M.column c 0)
  | j+1 => M.column c (j+1)

def shift (r : M.Moves) (p a : M.Col) : M.Col := fun i =>
  match r i with
  | .left => ((a i).1,(p i).2)
  | .stay => a i
  | .right => ((p i).1,(a i).2)

def swap (a : M.Col) : M.Col := fun i => ((a i).2,(a i).1)

def pushed (c : M.Config) (u : M.Update) : Nat → M.Col
  | 0 => M.shift u.2.2 (M.swap (M.edited c u 0)) (M.edited c u 0)
  | j+1 => M.shift u.2.2 (M.edited c u j) (M.edited c u (j+1))

def pop (r : M.Moves) (a z : M.Col) : M.Col := fun i =>
  match r i with
  | .left => ((z i).1,(a i).2)
  | .stay => a i
  | .right => ((a i).1,(z i).2)

theorem commit_column (c : M.Config) (u : M.Update) (j : Nat) :
    M.pop u.2.2 (M.pushed c u j) (M.pushed c u (j+1))=M.column (M.commit c u) j := by
  funext i
  cases j with
  | zero =>
    cases e : u.2.2 i <;>
      simp [pop,pushed,shift,swap,edited,front,column,commit,e,put,delta] <;>
      grind only
  | succ j =>
    cases j with
    | zero =>
      cases e : u.2.2 i <;>
        simp [pop,pushed,shift,edited,front,column,commit,e,put,delta] <;>
        grind only
    | succ j =>
      cases e : u.2.2 i <;>
        simp [pop,pushed,shift,edited,column,commit,e,put,delta] <;>
        grind only

theorem pushed_white {c : M.Config} {n : Nat} (h : M.contains c n) (u : M.Update)
    (j : Nat) (hj : n≤j) : M.pushed c u (j+1)=M.white := by
  have d : M.edited c u j=M.white := by
    have p := h.1
    cases j
    · omega
    · exact h.2 _ hj
  rw [pushed,d,edited,h.2 _ (by omega)]
  funext i
  cases e : u.2.2 i <;> simp [shift,e]

theorem commit_contains {c : M.Config} {n : Nat} (h : M.contains c n) (u : M.Update) :
    M.contains (M.commit c u) (n+1) := by
  refine ⟨by omega,?_⟩
  intro j hj
  cases j
  · omega
  rw [←M.commit_column,M.pushed_white h u _ (by omega),M.pushed_white h u _ (by omega)]
  funext i
  cases e : u.2.2 i <;> simp [pop,e]

theorem start_contains (w : Word) : M.contains (M.startAt w) (max 1 w.length) := by
  refine ⟨by omega,?_⟩
  intro j h
  funext i
  simp [column,startAt,white,List.getElem?_eq_none (by omega : w.length≤j)] <;> grind only

abbrev Pc := Option (M.State ⊕ (Bool × M.State × M.Moves × M.Col))
abbrev Solo := Single.Conf M.Pc M.Cell

def head (q : M.State) : M.Pc := some (.inl q)
def move (b : Bool) (q : M.State) (dir : M.Moves) (a : M.Col) : M.Pc :=
  some (.inr (b,q,dir,a))

def symbol (b : Bool) : M.Col := fun i =>
  (M.blank,if i=M.input then M.letter b else M.blank)

def ctrl : M.Pc → M.Cell → Option (M.Pc × M.Cell × Move)
  | none,s => some (M.head M.start,some (s.getD M.white),.stay)
  | some (.inl q),s => do
    let a := s.getD M.white
    let u ← M.transition q (fun i => (a i).2)
    let z := M.front u.2.1 a
    return (M.move false u.1 u.2.2 z,some (M.shift u.2.2 (M.swap z) z),.right)
  | some (.inr (false,q,d,p)),some a =>
    some (M.move false q d a,some (M.shift d p a),.right)
  | some (.inr (false,q,d,p)),none =>
    some (M.move true q d M.white,some (M.shift d p M.white),.stay)
  | some (.inr (true,q,d,p)),some a =>
    some (M.move true q d a,some (M.pop d a p),.left)
  | some (.inr (true,q,_,_)),none => some (M.head q,none,.right)

def cpu : Single.CPU M.Pc M.Cell := ⟨none,none,fun b => some (M.symbol b),M.ctrl⟩

def label : M.Pc → Bool
  | some (.inl q) => M.report q
  | _ => false

theorem micro {p p' : M.Pc} {x y : Int} {v w : Int → M.Cell} {a : M.Cell} {d : Move}
    (t : M.ctrl p (v x)=some (p',a,d)) (e : put v x a=w) (m : x+delta d=y) :
    Single.step M.cpu ⟨p,x,v⟩=some ⟨p',y,w⟩ := by
  unfold Single.step
  change (M.ctrl p (v x)).map _ = _
  rw [t,Option.map_some]
  simp only [Single.act,e,m]

end Machine

def ATime (f : Word → Bool) (T : Nat → Nat) : Prop :=
  ∃ M : Machine, ∀ w, M.Life w (f w) (T w.length)

def EXP (f : Word → Bool) : Prop :=
  ∃ C d, ATime f (fun n => 2^(C*(n+1)^d))

def E (f : Word → Bool) : Prop :=
  ∃ C, ATime f (fun n => 2^(C*(n+1)))

end FixedOctal.Multi

