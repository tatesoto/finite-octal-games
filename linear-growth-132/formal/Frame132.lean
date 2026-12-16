import Octal
/-! A fixed subtraction list, and one split at 216 k - 87 for k > 0.
The parameter k = 0 denotes the no-split control. -/
namespace Linear132
open StopOctal

set_option maxHeartbeats 4000000
set_option maxRecDepth 30000

def takes : List Nat := [1,5,23]
def steps : List Nat := [5,7,9,12,15,43,45,84,108,132]
def P (k : Nat) := 216*k
def D (k : Nat) := P k - 87

def digits (k d : Nat) : Nat :=
  (if d ∈ takes then 1 else 0) + (if d ∈ steps then 2 else 0) +
    (if 0 < k ∧ d = D k then 4 else 0)

def rules (k : Nat) : Rules := ⟨max 132 (D k), digits k⟩

theorem bits (k d : Nat) :
    ((digits k d).testBit 0=true ↔ d ∈ takes) ∧
    ((digits k d).testBit 1=true ↔ d ∈ steps) ∧
    ((digits k d).testBit 2=true ↔ 0<k ∧ d=D k) ∧ digits k d < 8 := by
  unfold digits
  by_cases h : d ∈ takes <;> by_cases u : d ∈ steps <;>
    by_cases v : 0<k ∧ d=D k <;> simp only [h,u,ite_true,ite_false] <;> simp only [v,ite_true,ite_false,and_self] <;> decide

theorem step_bounds {d : Nat} (h : d ∈ steps) :
    0<d ∧ d≤132 ∧ (d%2=0 → d=12 ∨ d=84 ∨ d=108 ∨ d=132) := by
  simp [steps] at h
  omega

theorem split_bounds {k : Nat} (hk : 0<k) :
    216≤P k ∧ 129≤D k ∧ D k+87=P k ∧ P k%216=0 := by
  unfold D P; omega

theorem whole (k d : Nat) : allow (rules k) 0 d ↔ d ∈ takes := by
  change 0<d ∧ d≤max 132 (D k) ∧ (digits k d).testBit 0=true ↔ d ∈ takes
  rw [(bits k d).1]
  simp [takes]
  omega

theorem unary (k d : Nat) : allow (rules k) 1 d ↔ d ∈ steps := by
  change 0<d ∧ d≤max 132 (D k) ∧ (digits k d).testBit 1=true ↔ d ∈ steps
  rw [(bits k d).2.1]
  exact ⟨fun h => h.2.2, fun h => ⟨(step_bounds h).1, Nat.le_trans (step_bounds h).2.1
      (Nat.le_max_left _ _), h⟩⟩

theorem split_rule (k d : Nat) :
    allow (rules k) 2 d ↔ 0<k ∧ d=D k := by
  change 0<d ∧ d≤max 132 (D k) ∧ (digits k d).testBit 2=true ↔ 0<k ∧ d=D k
  rw [(bits k d).2.2.1]
  constructor
  · exact fun h => h.2.2
  · rintro ⟨hk,rfl⟩
    have := split_bounds hk
    omega

def printed := "100030202002002000000010000000000000000000202000000000000000000000000000000000000002000000000000000000000002000000000000000000004002"

theorem printed_code :
    (rules 1).width=132 ∧ printed.toList =
      (List.range 132).map (fun i => Char.ofNat ('0'.toNat + (rules 1).digit (i+1))) ∧
    (printed.toList.filter (· != '0')).length=13 := by decide +kernel

def Direct (f : Nat → Nat) (n z : Nat) :=
  (n ∈ takes ∧ z=0) ∨ ∃ d ∈ steps, d<n ∧ z=f (n-d)

theorem move (k n z : Nat) (f : Nat → Nat) :
    MoveValue (rules k) f n z ↔ Direct f n z ∨
      (0<k ∧ ∃ x y, 0<x ∧ 0<y ∧ x+y+D k=n ∧ z=(f x ^^^ f y)) := by
  simp only [MoveValue,whole,unary,split_rule,Direct]
  constructor
  · rintro (u|u|⟨d,x,y,⟨hk,rfl⟩,v⟩)
    · exact .inl (.inl u)
    · exact .inl (.inr u)
    · exact .inr ⟨hk,x,y,v⟩
  · rintro ((u|u)|⟨hk,x,y,v⟩)
    · exact .inl u
    · exact .inr (.inl u)
    · exact .inr (.inr ⟨D k,x,y,⟨hk,rfl⟩,v⟩)

def row (n : Nat) := (n-1)/12
def col (n : Nat) := (n-1)%12+1
abbrev special (n : Nat) := col n=10 ∨ col n=12

def A : Nat → Nat
  | 0 => 2 | 1 => 0 | 2 => 2 | 3 => 4 | 4 => 0 | 5 => 2
  | 6 => 0 | 7 => 4 | 8 => 2 | 9 => 0 | 10 => 2 | 11 => 4
  | 12 => 5 | 13 => 4 | 14 => 0 | 15 => 4 | 16 => 5 | 17 => 4
  | _ => 0

def ordinary (n : Nat) := n%2 + 2*((row n + (if col n=3 ∨ col n=8 then 1 else 0))%2)
def h (n : Nat) :=
  if n=0 ∨ n=3 then 0 else if special n then A (row n%18) else ordinary n

def band (k n : Nat) := (n-94)/P k
def extra (k n : Nat) := if n+14=P k ∨ n+12=P k then 1 else 0
def g (k n : Nat) :=
  if h n<4 then h n else h n + 4*band k n + extra k n

theorem h_shift {n : Nat} (hn : 4≤n) (s : Nat) : h (n+216*s)=h n := by
  have c : col (n+216*s)=col n := by unfold col; omega
  have r : row (n+216*s)=row n+18*s := by unfold row; omega
  have o : ordinary (n+216*s)=ordinary n := by
    unfold ordinary
    rw [c,r]
    omega
  rw [h,h, ite_eq_right (by omega), ite_eq_right (show ¬(n=0 ∨ n=3) by omega),o]
  simp only [special,c,r,show (row n+18*s)%18=row n%18 by omega]

end Linear132
