import TapeStep
import XCarryGrid

/-! The light-cone boundary reads the actual initialized tape symbol at its
first appearance. Missing neighbor cells carry no head, hence their unread
symbol cannot change the transition. -/
namespace FixedOctal.Tape
open StopOctal.Tape

variable {q a : Nat}

def started (M : Machine q a) (seed : Int → Fin a) : Config q a :=
  ⟨M.start,0,seed⟩

def evolve (M : Machine q a) (seed : Int → Fin a) : Nat → Config q a
  | 0 => started M seed
  | t+1 => advance M (evolve M seed t)

theorem head_range (M : Machine q a) (seed : Int → Fin a) (t : Nat) :
    -(t:Int)≤(evolve M seed t).head ∧ (evolve M seed t).head≤(t:Int) := by
  induction t with
  | zero => simp [evolve,started]
  | succ t ih =>
    have l := step_bound (action M (evolve M seed t)).move
    simp only [evolve,advance]
    omega

def visible (M : Machine q a) (seed : Int → Fin a) (t : Nat) (x : Int) :
    Option (Cell q a) :=
  if -(t:Int)≤x ∧ x≤(t:Int) then some (cell (evolve M seed t) x) else none

theorem far (M : Machine q a) (seed : Int → Fin a) (t : Nat) (x : Int)
    (h : x< -(t:Int) ∨ (t:Int)<x) : cell (evolve M seed t) x=(seed x,none) := by
  have s : (evolve M seed t).tape x=seed x := by
    induction t with
    | zero => rfl
    | succ t ih =>
      have h' := head_range M seed t
      have ne' : x≠(evolve M seed t).head := by omega
      simp [evolve,advance,ne',ih (by omega)]
  have h₀ := head_range M seed t
  have ne : x≠(evolve M seed t).head := by omega
  simp [cell,ne,s]

def centre (M : Machine q a) (seed : Int → Fin a) (t : Nat) (x : Int) : Cell q a :=
  (visible M seed t x).getD (seed x,none)

theorem centre_exact (M : Machine q a) (seed : Int → Fin a) (t : Nat) (x : Int) :
    centre M seed t x=cell (evolve M seed t) x := by
  unfold centre visible
  by_cases h : -(t:Int)≤x ∧ x≤(t:Int)
  · simp [h]
  · rw [ite_eq_right h,far M seed t x (by omega)];rfl

def neighbor (M : Machine q a) (seed : Int → Fin a) (t : Nat) (x : Int) : Cell q a :=
  (visible M seed t x).getD (M.blank,none)

theorem arrival_neighbor (M : Machine q a) (seed : Int → Fin a)
    (t : Nat) (x m : Int) :
    arrival M (neighbor M seed t x) m = arrival M (cell (evolve M seed t) x) m := by
  unfold neighbor visible
  by_cases h : -(t:Int)≤x ∧ x≤(t:Int)
  · simp [h]
  · rw [ite_eq_right h,far M seed t x (by omega)]
    rfl

def nextRead (M : Machine q a) (seed : Int → Fin a) (t : Nat) (x : Int) :=
  localStep M (neighbor M seed t (x-1)) (centre M seed t x)
    (neighbor M seed t (x+1))

theorem next_correct (M : Machine q a) (seed : Int → Fin a) (t : Nat) (x : Int) :
    nextRead M seed t x=cell (evolve M seed (t+1)) x := by
  rw [show evolve M seed (t+1)=advance M (evolve M seed t) from rfl,←step_cell]
  unfold nextRead localStep
  rw [centre_exact,arrival_neighbor,arrival_neighbor]

def seedBits (low high neg : Fin a) (r : Nat) (x : Int) : Fin a :=
  if x<0 then neg else if r.testBit x.toNat then high else low

theorem first_right (M : Machine q a) (low high neg : Fin a) (r t : Nat) :
    centre M (seedBits low high neg r) t ((t:Int)+1) =
      (if r.testBit (t+1) then high else low,none) := by
  unfold centre visible seedBits
  have ha : ¬ (-(t:Int)≤(t:Int)+1 ∧ (t:Int)+1≤(t:Int)) := by omega
  have hb : ¬ (t:Int)+1<0 := by omega
  simp [ha,hb]

theorem first_left (M : Machine q a) (low high neg : Fin a) (r t : Nat) :
    centre M (seedBits low high neg r) t (-(t:Int)-1)=(neg,none) := by
  unfold centre visible seedBits
  have ha : ¬ (-(t:Int)≤ -(t:Int)-1 ∧ -(t:Int)-1≤(t:Int)) := by omega
  have hb : -(t:Int)-1<0 := by omega
  simp [ha,hb]

/-- At an even site (i,j), i+j=2t, the tape position is i-t.
At the intervening odd site, store consecutive cells i-1-t,i-t. -/
def recordAt (M : Machine q a) (seed : Int → Fin a) (i j : Nat) : Record q a :=
  let t := (i+j)/2
  if (i+j)%2=0 then .single (cell (evolve M seed t) ((i:Int)-(t:Int)))
  else .pair (neighbor M seed t ((i:Int)-1-(t:Int))) (neighbor M seed t ((i:Int)-(t:Int)))

theorem even (M : Machine q a) (seed : Int → Fin a) {i j t : Nat} (h : i+j=2*t) :
    recordAt M seed i j=.single (cell (evolve M seed t) ((i:Int)-(t:Int))) := by
  unfold recordAt
  have d : (i+j)/2=t := by omega
  have s : (i+j)%2=0 := by omega
  rw [ite_eq_left s,d]

theorem odd (M : Machine q a) (seed : Int → Fin a) {i j t : Nat} (h : i+j=2*t+1) :
    recordAt M seed i j=.pair
      (neighbor M seed t ((i:Int)-1-(t:Int))) (neighbor M seed t ((i:Int)-(t:Int))) := by
  unfold recordAt
  have d : (i+j)/2=t := by omega
  have s : (i+j)%2≠0 := by omega
  rw [ite_eq_right s,d]

theorem time_read (M : Machine q a) (seed : Int → Fin a) (t : Nat) :
    isReport M (recordAt M seed t t)=true ↔
      (evolve M seed t).head=0 ∧ M.report (evolve M seed t).state=true := by
  rw [even M seed (show t+t=2*t by omega),Int.sub_self]
  by_cases h : (evolve M seed t).head=0
  · simp [isReport,cell,h]
  · simp [isReport,cell,h,Ne.symm h]

end FixedOctal.Tape

