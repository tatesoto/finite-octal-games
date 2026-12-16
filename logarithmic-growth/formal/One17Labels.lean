import One17Sound

/-! Local label truth tables. A lower and upper list sandwich *all*
choices of the optional slot-14, slot-15 and slot-11 wires separately.
No independence between the slots of a single source row is assumed. -/
namespace StopOctal.One17.Rows

inductive Tail where
  | yes | initial | afterYes | afterNo
deriving DecidableEq

open Tail
abbrev Row := Bool × Tail
abbrev Mask := Option Bool

def value (r : Row) (i : Nat) : Nat :=
  if i=10 then (if r.1 then 12 else 10) else
  if i=12 then (if r.1 then 10 else 12) else
  if i<13 then i else
  match r.2 with
  | yes => i
  | initial => if i=16 then 13 else i+1
  | afterYes => if i=13 then 15 else if i=14 then 14 else if i=15 then 17 else 13
  | afterNo => if i=13 then 15 else if i=14 then 14 else if i=15 then 16 else 13

def nextTail (p : Option Row) (on : Bool) : Tail :=
  if on then yes else
  match p with
  | none | some (_,initial) => initial
  | some (_,yes) => afterYes
  | _ => afterNo

def row (p : Option Row) (on : Bool) (mask : Mask) : Row :=
  (mask==some true,nextTail p on)

def prior (p : Option Row) (i : Nat) : List Nat :=
  match p with
  | none => []
  | some r => if i<16 then [value r (i+1)] else []

def offWord (on : Bool) (i : Nat) :=
  if on=false ∧ 13≤i ∧ i≤15 then [13] else []

def maskWord (mask : Mask) (i : Nat) : List Nat :=
  if i=10 ∨ i=11 then
    match mask with
    | none => []
    | some m => [if m then 10 else 12]
  else []

def ops (p : Option Row) (on : Bool) (mask : Mask) (i : Nat) :=
  (List.range i).map (value (row p on mask)) ++
    prior p i ++ offWord on i ++ maskWord mask i

def optional (i : Nat) : List Nat :=
  if i=14 ∨ i=15 then [13] else if i=11 then [10,12] else []

def Within (lo extra : List Nat) (a : Nat → Prop) :=
  (∀ z, z∈lo → a z) ∧ (∀ z, a z → z∈lo ++ extra)

def check (lo extra : List Nat) (v : Nat) :=
  !(lo ++ extra).contains v && (List.range v).all lo.contains

theorem checked {lo extra : List Nat} {v : Nat} {a : Nat → Prop}
    (ht : check lo extra v=true) (ha : Within lo extra a) : IsMex a v := by
  simp only [check,Bool.and_eq_true,Bool.not_eq_true',List.all_eq_true,
    List.mem_range,List.contains_iff_mem] at ht
  constructor
  · intro h
    have hh := ha.2 _ h
    have : (lo++extra).contains v=true := List.contains_iff_mem.mpr hh
    exact Bool.false_ne_true (ht.1.symm.trans this)
  · exact fun i hi => ha.1 i (ht.2 i hi)

def states : List Row :=
  [false,true].flatMap fun b => [yes,initial,afterYes,afterNo].map fun t => (b,t)

def inputs : List (Option Row × Bool × Mask) :=
  (none,false,none) ::
    states.flatMap fun r => [false,true].flatMap fun b =>
      [none,some false,some true].map fun m => (some r,b,m)

theorem cases_count : inputs.length=49 := by decide +kernel
theorem state_mem (r : Row) : r ∈ states := by
  rcases r with ⟨b,t⟩
  cases b <;> cases t <;> decide

theorem input_mem {p : Option Row} {on : Bool} {m : Mask}
    (hi : p=none → on=false ∧ m=none) : (p,on,m) ∈ inputs := by
  cases p with
  | none => obtain ⟨rfl,rfl⟩ := hi rfl;exact .head _
  | some r =>
    right
    apply List.mem_flatMap.mpr
    refine ⟨r,state_mem r,List.mem_flatMap.mpr ⟨on,by cases on <;> decide,?_⟩⟩
    exact List.mem_map.mpr ⟨m,by cases m with
      | none => decide
      | some b => cases b <;> decide,rfl⟩

set_option maxHeartbeats 5000000
set_option maxRecDepth 8192
def attempt (e : Option Row × Bool × Mask) (i : Nat) : Bool :=
  check (ops e.1 e.2.1 e.2.2 i) (optional i) (value (row e.1 e.2.1 e.2.2) i)

theorem tests : inputs.all (fun e => (List.range 17).all (attempt e))=true := by
  decide +kernel

theorem transition {p : Option Row} {on : Bool} {m : Mask} {i : Nat} {a : Nat → Prop}
    (h0 : p=none → on=false ∧ m=none) (hi : i<17)
    (ha : Within (ops p on m i) (optional i) a) :
    IsMex a (value (row p on m) i) :=
  checked (List.all_eq_true.mp (List.all_eq_true.mp tests _ (input_mem h0)) i
    (List.mem_range.mpr hi)) ha

def gate (r : Row) := (List.range 13).map (value r)
def report (r : Row) := 0 :: ((List.range 13).filter (· != 10)).map (value r)

theorem gate_test : states.all (fun r =>
    check (gate r) [] 13 && check (report r) [] (if r.1 then 12 else 10) &&
    (List.range 17).all (fun i => (choices i).contains (value r i)))=true := by
  decide +kernel

theorem gate_cert (r : Row) :
    check (gate r) [] 13=true ∧
    check (report r) [] (if r.1 then 12 else 10)=true ∧
    ∀ i, i<17 → value r i∈choices i := by
  have h := List.all_eq_true.mp gate_test _ (state_mem r)
  simp only [Bool.and_eq_true,List.all_eq_true,List.mem_range,List.contains_iff_mem] at h
  exact ⟨h.1.1,h.1.2,h.2⟩

theorem thirteen (r : Row) : value r 13=13 ↔ r.2=yes := by rcases r with ⟨b,t⟩;cases t <;> simp [value]
theorem sixteen (r : Row) : value r 16=16 ↔ r.2=yes := by rcases r with ⟨b,t⟩;cases t <;> simp [value]

theorem read (p : Option Row) (on : Bool) (m : Mask) :
    value (row p on m) 13=13 ↔ on=true := by
  rw [thirteen]
  simp only [row,nextTail]
  cases on with
  | true => simp
  | false =>
    cases p with
    | none => simp
    | some r => rcases r with ⟨b,t⟩;cases t <;> simp

theorem max_label (p : Row) (m : Mask) (hp : p.2=yes) :
    value (row (some p) false m) 15=17 := by
  obtain ⟨b,t⟩ := p
  change t=yes at hp
  subst t
  rfl

end StopOctal.One17.Rows
