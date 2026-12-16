import Digits
import TapeStep

/-!
A completely finite interface. An octal description is a list of Fin 8
digits. Index zero of a list codes removal 1, so there is no removal 0.
The machine transition table is also materialized, with no simulation
or oracle as part of the transformation. These very large lists express
effectivity; evaluating them on examples is not a practical algorithm.
-/
namespace StopOctal.WordCode
open Tape

abbrev OctalWord := List (Fin 8)

def parse (w : OctalWord) : Rules where
  width := w.length
  digit d := if d=0 then 0 else ((w[d-1]?).getD 0).val

def digits (R : Rules) : OctalWord :=
  List.ofFn fun i : Fin R.width =>
    ⟨R.digit (i.val+1)%8,Nat.mod_lt _ (by decide)⟩

theorem parse_width (R : Rules) : (parse (digits R)).width=R.width := by
  simp [parse,digits]

theorem parse_digit (R : Rules) (d : Nat) (hd : 0<d) (hb : d≤R.width) :
    (parse (digits R)).digit d=R.digit d%8 := by
  simp only [parse,digits,ite_eq_right (show d≠0 by omega),List.getElem?_ofFn,
     dite_eq_left (show d-1<R.width by omega),Option.getD_some]
  rw [Nat.sub_add_cancel hd]

theorem parse_allow (R : Rules) {k : Nat} (hk : k<3) (d : Nat) :
    allow (parse (digits R)) k d ↔ allow R k d := by
  unfold allow
  rw [parse_width]
  by_cases h : 0<d ∧ d≤R.width
  · have he : (R.digit d%8).testBit k = (R.digit d).testBit k :=
      (Nat.testBit_mod_two_pow _ 3 k).trans (by simp [hk])
    rw [parse_digit R d h.1 h.2,he]
  · exact iff_of_false (fun e => h ⟨e.1,e.2.1⟩) (fun e => h ⟨e.1,e.2.1⟩)

theorem parse_game (R : Rules) :
    game (parse (digits R)) = game R := by
  symm
  apply funext
  exact game_unique _ _ (fun n => (game_spec R n).convert (by
    intro z
    simp only [MoveValue,parse_allow R (by decide : 0<3),
      parse_allow R (by decide : 1<3),parse_allow R (by decide : 2<3)]))

def WordEP (w : OctalWord) := EventuallyPeriodic (game (parse w))

def stage (w : OctalWord) (s : Nat) : Bool :=
  (List.range (s+1)).any fun T =>
    (List.range (s+1)).any fun p => checkPeriod (parse w) T p

theorem semitest (w : OctalWord) : WordEP w ↔ ∃ s, stage w s = true := by
  unfold WordEP stage
  rw [finitely_certifiable]
  simp only [List.any_eq_true,List.mem_range]
  constructor
  · rintro ⟨T,p,h⟩
    exact ⟨T+p,T,by omega,p,by omega,h⟩
  · rintro ⟨s,T,_,p,_,h⟩
    exact ⟨T,p,h⟩

/-- Entries are finite. Missing coordinates default to a stationary loop;
the theorem below also applies to machines given by complete tables. -/
structure Table (q a : Nat) where
  start : Fin q
  blank : Fin a
  action : List (List (Action q a))
  report : List Bool

variable {q a : Nat}

def Table.machine (t : Table q a) : Machine q a where
  start := t.start
  blank := t.blank
  transition p b := ((((t.action[p.val]?).getD [])[b.val]?).getD ⟨p,b,.stay⟩)
  report p := (t.report[p.val]?).getD false

def represent (M : Machine q a) : Table q a where
  start := M.start
  blank := M.blank
  action := List.ofFn fun p : Fin q => List.ofFn fun b : Fin a => M.transition p b
  report := List.ofFn M.report

theorem represent_machine (M : Machine q a) : (represent M).machine=M := by
  cases M
  simp [Table.machine,represent]

end StopOctal.WordCode
