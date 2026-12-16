import One17Sites

/-! Exhaustive symbolic contact table for *all* ordinary fixed unary
instructions. The finite shift r is the target index minus the
source index plus 4; both underlying indices are unbounded. -/
namespace StopOctal.One17.Site
open Track

def link : Site → Site → Option Nat
  | .row t i, .row u j =>
    if t=u ∧ j.val<i.val then some 4
    else if t=.run ∧ u=.run ∧ i.val+1=j.val then some 5 else none
  | .row .run i, .y => if 13≤i.val ∧ i.val≤15 then some 4 else none
  | .y, .row .run j => if j.val≤12 then some 5 else none
  | .yf, .row .first j | .yfr, .row .run j | .yft, .row .terminal j =>
    if j.val≤12 then some 4 else none
  | .ytr, .row .run j | .yft, .row .first j | .ytt, .row .terminal j =>
    if j.val≤12 ∧ j.val≠10 then some 4 else none
  | .ytr, .clock => some 3
  | .ytt, .row .first j => if j.val=10 then some 4 else none
  | _, _ => none

def feasible (a b : Site) (r : Nat) :=
  (a.low=0 → r+b.low≤4) ∧ (b.low=0 → 4+a.low≤r)

instance (a b : Site) (r : Nat) : Decidable (feasible a b r) := by
  unfold feasible;infer_instance

def candidate (a b : Site) (r : Nat) := a.offset+r*C-(b.offset+4*C)

def permanent (t : Nat) := Base t ∨ t∈fixed

instance (t : Nat) : Decidable (permanent t) := by unfold permanent;infer_instance

def check (a b : Site) (r : Nat) :=
  let t := candidate a b r
  !decide (feasible a b r) ||
    (((0<t && t<3000000) && decide (permanent t)) == (link a b == some r))

set_option maxHeartbeats 7000000
set_option maxRecDepth 8192

theorem tested : list.all (fun a => list.all (fun b =>
    (List.range 11).all (check a b)))=true := by
  decide +kernel

theorem range : list.all (fun a => list.all (fun b =>
    (link a b).all (fun r => decide (r<11))))=true := by
  decide +kernel

variable {a b : Site} {i j m n t r : Nat}

theorem tested_iff (h : feasible a b r) (hr : r<11) :
    0<candidate a b r ∧ candidate a b r<3000000 ∧ permanent (candidate a b r) ↔
      link a b=some r := by
  have hh := List.all_eq_true.mp (List.all_eq_true.mp
    (List.all_eq_true.mp tested a (listed a)) b (listed b)) r (List.mem_range.mpr hr)
  simp only [check,h,decide_true,Bool.not_true,Bool.false_or,beq_iff_eq] at hh
  rw [←beq_iff_eq (a:=link a b),←hh]
  simp only [Bool.and_eq_true,decide_eq_true_eq,and_assoc]

theorem range_lt (h : link a b=some r) : r<11 := by
  have hh := List.all_eq_true.mp (List.all_eq_true.mp range a (listed a)) b (listed b)
  rw [h] at hh
  exact of_decide_eq_true hh

theorem feasible_of (ha : a.At i n) (hb : b.At j m) (hr : j+r=i+4) :
    feasible a b r := by
  have hc := ha.1.1
  have hd := hb.1.1
  exact ⟨fun e => by have := ha.1.2 e;omega,fun e => by have := hb.1.2 e;omega⟩

theorem linked (ha : a.At i n) (hb : b.At j m) :
    (∃ t, permanent t ∧ m+t=n) ↔ ∃ r, link a b=some r ∧ j+r=i+4 := by
  have hx := ha.2
  have hy := hb.2
  have ha' := a.facts.1
  have hb' := b.facts.1
  constructor
  · rintro ⟨t,ht,he⟩
    have hu : 0<t ∧ t<3000000 := by
      rcases ht with h|h
      · have := base_bounds h;omega
      · have := of_decide_eq_true (List.all_eq_true.mp fixed_check.2 t h)
        omega
    let r := i+4-j
    have hr : j+r=i+4 ∧ r<11 := by
      unfold C at hx hy;unfold r;omega
    refine ⟨r,(tested_iff (feasible_of ha hb hr.1) hr.2).mp ?_,hr.1⟩
    rw [show candidate a b r=t by unfold candidate C at *;omega]
    exact ⟨hu.1,hu.2,ht⟩
  · rintro ⟨r,hr,he⟩
    have hh := (tested_iff (feasible_of ha hb he) (range_lt hr)).mpr hr
    exact ⟨_,hh.2.2,by unfold candidate C at *;omega⟩

end StopOctal.One17.Site
