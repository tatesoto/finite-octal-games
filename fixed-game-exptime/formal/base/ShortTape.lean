import ShortCodes
import ShortSeed
import XTape

/-! An exact circuit for all simultaneous input tapes. Only even
sites carry cells; the odd diagonal performs the first of two
translations. The outer cells acquire the real seed symbol before
a possible incoming head, not a spurious blank. -/
namespace FixedOctal.Synthesis.Tapes
open Pack Codes StopOctal.Tape
open FixedOctal.Tape

variable {q a : Nat}

def board (M : Machine q a) (seed : Nat → Int → Fin a) (x : Point) : Option (Cell q a) :=
  if (x.i+x.j)%2=0 then
    some (cell (evolve M (seed x.r) ((x.i+x.j)/2)) ((x.i:Int)-((x.i+x.j)/2:Nat)))
  else none

theorem at_even (M : Machine q a) (seed : Nat → Int → Fin a)
    {i j r t : Nat} (h : i+j=2*t) :
    board M seed ⟨i,j,r⟩=some (cell (evolve M (seed r) t) ((i:Int)-(t:Int))) := by
  simp [board,show (i+j)%2=0 by omega,show (i+j)/2=t by omega]

theorem left_old (M : Machine q a) (s : Nat → Int → Fin a)
    {i j r t : Nat} (h : i+j=2*(t+1)) :
    backI (backI (board M s)) ⟨i,j,r⟩ =
      visible M (s r) t ((i:Int)-(t+1:Nat)-1) := by
  by_cases u : 2≤i
  · simp only [backI,ite_eq_left (show 0<i by omega),ite_eq_left (show 0<i-1 by omega)]
    rw [at_even M s (t:=t) (by omega)]
    rw [visible,ite_eq_left (by omega)]
    rw [show ((i-1-1:Nat):Int)-(t:Int)=(i:Int)-(t+1:Nat)-1 by omega]
  · have no : ¬ (-(t:Int) ≤ (i:Int)-(t+1:Nat)-1 ∧ (i:Int)-(t+1:Nat)-1≤(t:Int)) := by omega
    rw [visible,ite_eq_right no]
    simp [backI,show ¬0<i-1 by omega]

theorem middle_old (M : Machine q a) (s : Nat → Int → Fin a)
    {i j r t : Nat} (h : i+j=2*(t+1)) :
    backI (backJ (board M s)) ⟨i,j,r⟩ =
      visible M (s r) t ((i:Int)-(t+1:Nat)) := by
  by_cases u : 0<i ∧ 0<j
  · simp only [backI,backJ,ite_eq_left u.1,ite_eq_left u.2]
    rw [at_even M s (t:=t) (by omega)]
    rw [visible,ite_eq_left (by omega)]
    rw [show ((i-1:Nat):Int)-(t:Int)=(i:Int)-(t+1:Nat) by omega]
  · have no : ¬ (-(t:Int) ≤ (i:Int)-(t+1:Nat) ∧ (i:Int)-(t+1:Nat)≤(t:Int)) := by omega
    rw [visible,ite_eq_right no]
    by_cases v : 0<i
    · simp [backI,backJ,v,show ¬0<j by omega]
    · simp [backI,v]

theorem right_old (M : Machine q a) (s : Nat → Int → Fin a)
    {i j r t : Nat} (h : i+j=2*(t+1)) :
    backJ (backJ (board M s)) ⟨i,j,r⟩ =
      visible M (s r) t ((i:Int)-(t+1:Nat)+1) := by
  by_cases u : 2≤j
  · simp only [backJ,ite_eq_left (show 0<j by omega),ite_eq_left (show 0<j-1 by omega)]
    rw [at_even M s (t:=t) (by omega)]
    rw [visible,ite_eq_left (by omega)]
    rw [show (i:Int)-(t:Int)=(i:Int)-(t+1:Nat)+1 by omega]
  · have no : ¬ (-(t:Int) ≤ (i:Int)-(t+1:Nat)+1 ∧ (i:Int)-(t+1:Nat)+1≤(t:Int)) := by omega
    rw [visible,ite_eq_right no]
    simp [backJ,show ¬0<j-1 by omega]

structure Ink (a : Nat) where
  initial : Bool → Fin a
  after : Bool → Fin a
  before : Fin a

def Ink.seed (s : Ink a) (r : Nat) (z : Int) : Fin a :=
  if z<0 then s.before else if z=0 then s.initial (r.testBit 0) else s.after (r.testBit z.toNat)

def risen (M : Machine q a) (s : Ink a) (l c d : Option (Cell q a))
    (bit firstI firstJ evenSite : Bool) : Option (Cell q a) :=
  if evenSite then
    if firstI && firstJ then some (s.initial bit,some M.start)
    else some (localStep M (l.getD (emptyCell M))
      (c.getD (if firstI then s.before else s.after bit,none))
      (d.getD (emptyCell M)))
  else none

theorem middle_visible (M : Machine q a) (s : Ink a) {i j r t : Nat}
    (h : i+j=2*(t+1)) :
    (visible M (s.seed r) t ((i:Int)-(t+1:Nat))).getD
      (if decide (i=0) then s.before else s.after (r.testBit (i/2)),none) =
    centre M (s.seed r) t ((i:Int)-(t+1:Nat)) := by
  unfold centre visible
  split
  · rfl
  · by_cases e : i=0
    · have u : (i:Int)-(t+1:Nat)<0 := by omega
      simp only [Ink.seed,ite_eq_left u,decide_eq_true e,ite_true,Option.getD_none]
    · have u : (i:Int)-(t+1:Nat)>0 := by omega
      have v : ((i:Int)-(t+1:Nat)).toNat=i/2 := by omega
      simp only [Ink.seed,ite_eq_right (Int.not_lt.mpr (Int.le_of_lt u)),
        ite_eq_right (Ne.symm (Int.ne_of_lt u)),v,decide_eq_false e, Bool.false_eq_true,
        ite_false,Option.getD_none]

theorem board_eq (M : Machine q a) (s : Ink a) (x : Point) :
    let b := board M s.seed
    b x=risen M s (backI (backI b) x) (backI (backJ b) x) (backJ (backJ b) x)
      (x.r.testBit (x.i/2)) (decide (x.i=0)) (decide (x.j=0)) (decide ((x.i+x.j)%2=0)) := by
  obtain ⟨i,j,r⟩ := x
  dsimp only
  by_cases e : (i+j)%2=0
  · obtain ⟨t,h⟩ : ∃ t,i+j=2*t := ⟨(i+j)/2,by omega⟩
    rw [at_even M s.seed h,risen,ite_eq_left (decide_eq_true e)]
    cases t with
    | zero =>
      obtain ⟨rfl,rfl⟩ : i=0 ∧ j=0 := by omega
      simp [evolve,started,cell,Ink.seed]
    | succ t =>
      have no : ¬(decide (i=0) && decide (j=0))=true := by simp;omega
      rw [ite_eq_right no,left_old M s.seed h,middle_old M s.seed h,right_old M s.seed h]
      rw [middle_visible M s (j:=j) h,←next_correct M (s.seed r) t]
      rfl
  · simp [board,risen,e]

variable {P : Type} {τ : P → Nat}

theorem board_ready (M : Machine q a) (s : Ink a) (H : World τ) :
    Codes τ [] (board M s.seed) := by
  apply Codes.tie
  let f := board M s.seed
  let Γ := names (P:=P) f
  have l : Codes τ Γ (backI f) := left H (fun i => .inl (member f i))
  have d : Codes τ Γ (backJ f) := up H (fun i => .inl (member f i))
  have ll := left (b:=backI f) H (fun i => .inr (l i))
  have ld := left (b:=backJ f) H (fun i => .inr (d i))
  have dd := up (b:=backJ f) H (fun i => .inr (d i))
  have u : Codes τ Γ (fun x => x.r.testBit (x.i/2)) := Codes.bool H (Seed.reader H)
  have v := flag H (p:=fun x => x.i=0) (Γ:=Γ) (Region.zeroI H)
  have w := flag H (p:=fun x => x.j=0) (Γ:=Γ) (Region.zeroJ H)
  have t := flag H (p:=fun x => (x.i+x.j)%2=0) (Γ:=Γ) (Seed.checker H)
  have full := ll.pair (ld.pair (dd.pair (u.pair (v.pair (w.pair t)))))
  have b := full.map (fun z => risen M s z.1 z.2.1 z.2.2.1 z.2.2.2.1
    z.2.2.2.2.1 z.2.2.2.2.2.1 z.2.2.2.2.2.2)
  exact b.congr (fun x => (board_eq M s x).symm)

def plain (low high neg : Fin a) : Ink a :=
  ⟨fun v => if v then high else low,fun v => if v then high else low,neg⟩

theorem plain_seed (low high neg : Fin a) :
    (plain low high neg).seed = seedBits low high neg := by
  funext r z
  by_cases e : z=0
  · simp [Ink.seed,seedBits,plain,e]
  · simp [Ink.seed,seedBits,plain,e]

def headReports (M : Machine q a) : Option (Cell q a) → Prop
  | some (_,some z) => M.report z=true
  | _ => False

def reportSet (M : Machine q a) (low high neg : Fin a) (x : Point) :=
  headReports M (board M (seedBits low high neg) x)

theorem readCircuit (M : Machine q a) (low high neg : Fin a) (H : World τ) :
    Region τ [] (reportSet M low high neg) := by
  have f := board_ready M (plain low high neg) H
  rw [plain_seed] at f
  exact f.test (headReports M)

theorem diagonal (M : Machine q a) (low high neg : Fin a) (r t : Nat) :
    reportSet M low high neg ⟨t,t,r⟩ ↔
      (evolve M (seedBits low high neg r) t).head=0 ∧
      M.report (evolve M (seedBits low high neg r) t).state=true := by
  rw [reportSet,at_even M _ (show t+t=2*t by omega),Int.sub_self]
  by_cases e : (evolve M (seedBits low high neg r) t).head=0
  · simp [cell,e,headReports]
  · simp [cell,e,Ne.symm e,headReports]

end FixedOctal.Synthesis.Tapes

