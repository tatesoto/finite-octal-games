import Std

/-!
A deterministic, total, single-head machine on a blank bi-infinite tape.
The alphabet and control state sets are finite. Reporting is a Boolean
predicate of the current control state, including at time zero.
-/
namespace StopOctal.Tape

inductive Move where
  | left | stay | right
  deriving DecidableEq

def delta : Move → Int
  | .left => -1 | .stay => 0 | .right => 1

theorem step_bound (d : Move) : -1 ≤ delta d ∧ delta d ≤ 1 := by
  cases d <;> decide

structure Action (q a : Nat) where
  state : Fin q
  write : Fin a
  move : Move

structure Machine (q a : Nat) where
  start : Fin q
  blank : Fin a
  transition : Fin q → Fin a → Action q a
  report : Fin q → Bool

structure Config (q a : Nat) where
  state : Fin q
  head : Int
  tape : Int → Fin a

variable {q a : Nat}
abbrev Cell (q a : Nat) := Fin a × Option (Fin q)

def initial (M : Machine q a) : Config q a :=
  ⟨M.start,0,fun _ => M.blank⟩

def action (M : Machine q a) (c : Config q a) : Action q a :=
  M.transition c.state (c.tape c.head)

def advance (M : Machine q a) (c : Config q a) : Config q a :=
  let d := action M c
  ⟨d.state,c.head+delta d.move,fun x => if x=c.head then d.write else c.tape x⟩

def run (M : Machine q a) : Nat → Config q a
  | 0 => initial M
  | t+1 => advance M (run M t)

def Reports (M : Machine q a) : Prop :=
  ∃ t, M.report (run M t).state = true

def cell (c : Config q a) (x : Int) : Cell q a :=
  (c.tape x, if x=c.head then some c.state else none)

def emptyCell (M : Machine q a) : Cell q a := (M.blank,none)

/-- The old head writes only at its old position. -/
def localWrite (M : Machine q a) (v : Cell q a) : Fin a :=
  match v.2 with
  | none => v.1
  | some p => (M.transition p v.1).write

/-- Ask a neighbor whether its head enters the center cell. -/
def arrival (M : Machine q a) (v : Cell q a) (d : Int) : Option (Fin q) :=
  match v.2 with
  | none => none
  | some p =>
    let r := M.transition p v.1
    if delta r.move=d then some r.state else none

def pickHead (u v w : Option (Fin q)) : Option (Fin q) :=
  match u,v with
  | some p,_ => some p
  | none,some p => some p
  | none,none => w

def localStep (M : Machine q a) (l c r : Cell q a) : Cell q a :=
  (localWrite M c,pickHead (arrival M l 1) (arrival M c 0) (arrival M r (-1)))

theorem write_cell (M : Machine q a) (c : Config q a) (x : Int) :
    localWrite M (cell c x) = (advance M c).tape x := by
  by_cases hx : x=c.head
  · subst x; simp [localWrite,cell,advance,action]
  · simp [localWrite,cell,advance,hx]

theorem arrival_cell (M : Machine q a) (c : Config q a) (x d : Int) :
    arrival M (cell c x) d =
      if x=c.head ∧ delta (action M c).move=d then some (action M c).state else none := by
  by_cases hx : x=c.head
  · subst x; simp [arrival,cell,action]
  · simp [arrival,cell,hx]

theorem pick_three (x h d : Int) (hd : -1≤d ∧ d≤1) (p : Fin q) :
    pickHead (if x-1=h ∧ d=1 then some p else none)
      (if x=h ∧ d=0 then some p else none)
      (if x+1=h ∧ d= -1 then some p else none) =
      if x=h+d then some p else none := by
  grind [pickHead]

/-- Every actual successor tape cell is given by the three-cell rule. -/
theorem step_cell (M : Machine q a) (c : Config q a) (x : Int) :
    localStep M (cell c (x-1)) (cell c x) (cell c (x+1)) =
      cell (advance M c) x := by
  unfold localStep
  rw [write_cell,arrival_cell,arrival_cell,arrival_cell,
    pick_three x c.head _ (step_bound _)]
  rfl

theorem head_bound (M : Machine q a) (t : Nat) :
    -(t:Int) ≤ (run M t).head ∧ (run M t).head ≤ (t:Int) := by
  induction t with
  | zero => simp [run,initial]
  | succ t ih =>
    have hs := step_bound (action M (run M t)).move
    simp only [run,advance]
    omega

theorem symbol_far (M : Machine q a) (t : Nat) (x : Int)
    (h : x < -(t:Int) ∨ (t:Int) < x) :
    (run M t).tape x = M.blank := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have hb := head_bound M t
    have hne : x ≠ (run M t).head := by omega
    simp [run,advance,hne,ih (by omega)]

theorem cell_far (M : Machine q a) (t : Nat) (x : Int)
    (h : x < -(t:Int) ∨ (t:Int) < x) :
    cell (run M t) x = emptyCell M := by
  have hb := head_bound M t
  have hne : x ≠ (run M t).head := by omega
  simp [cell,emptyCell,hne,symbol_far M t x h]

/-- Even diagonals carry one cell; odd diagonals carry an ordered pair. -/
inductive Record (q a : Nat) where
  | single : Cell q a → Record q a
  | pair : Cell q a → Cell q a → Record q a
  deriving DecidableEq

/-- none as an input denotes a missing site. The final two mixed patterns
cannot occur on the actual diagonals but give a total update rule. -/
def update (M : Machine q a) (x y : Option (Record q a)) : Record q a :=
  match x,y with
  | none,none => .single (M.blank,some M.start)
  | some (.single l),some (.single r) => .pair l r
  | none,some (.single r) => .pair (emptyCell M) r
  | some (.single l),none => .pair l (emptyCell M)
  | some (.pair l c),some (.pair _ r) => .single (localStep M l c r)
  | none,some (.pair c r) => .single (localStep M (emptyCell M) c r)
  | some (.pair l c),none => .single (localStep M l c (emptyCell M))
  | _,_ => .single (emptyCell M)

def isReport (M : Machine q a) : Record q a → Bool
  | .single (_,some p) => M.report p
  | _ => false

theorem report_cell (M : Machine q a) (t : Nat) (x : Int) :
    isReport M (.single (cell (run M t) x)) = true ↔
      x=(run M t).head ∧ M.report (run M t).state=true := by
  by_cases h : x=(run M t).head <;> simp [cell,h,isReport]

/-- Explicit finite truth-table alphabet. -/
def heads (q : Nat) : List (Option (Fin q)) :=
  none :: (List.finRange q).map some

def cells (q a : Nat) : List (Cell q a) :=
  (List.finRange a).flatMap fun z => (heads q).map fun h => (z,h)

def records (q a : Nat) : List (Record q a) :=
  (cells q a).map Record.single ++
    (cells q a).flatMap fun x => (cells q a).map fun y => Record.pair x y

def choices (q a : Nat) : List (Option (Record q a)) :=
  none :: (records q a).map some

theorem heads_complete (p : Option (Fin q)) : p ∈ heads q := by
  cases p <;> simp [heads,List.mem_finRange]

theorem cells_complete (c : Cell q a) : c ∈ cells q a := by
  obtain ⟨z,h⟩ := c
  exact List.mem_flatMap.mpr ⟨z,List.mem_finRange _,List.mem_map.mpr ⟨h,heads_complete _,rfl⟩⟩

theorem records_complete (v : Record q a) : v ∈ records q a := by
  apply List.mem_append.mpr
  cases v with
  | single c => exact Or.inl (List.mem_map.mpr ⟨c,cells_complete _,rfl⟩)
  | pair c d => exact Or.inr (List.mem_flatMap.mpr
      ⟨c,cells_complete _,List.mem_map.mpr ⟨d,cells_complete _,rfl⟩⟩)

theorem choices_complete (v : Option (Record q a)) : v ∈ choices q a := by
  cases v <;> simp [choices,records_complete]

end StopOctal.Tape
