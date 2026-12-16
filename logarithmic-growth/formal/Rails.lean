import Ports

/-! Fixed depth of same-time wires:
negative observations, positive observations, one match for each
assignment, negated outputs, outputs and private copies. The only
backward wires are positive delays. -/
namespace StopOctal.One17.Port
open Geo Atom Lane Listed

variable {I : Type}

def negPort : Sense I → Cell I
  | .mark => norm .input
  | .lag i d => norm (.delay i d)
  | .pair t => .twin t

def mismatch (q : Assignment I) (s : Sense I) : Cell I :=
  if q s then negPort s else norm (.pos s)

def which (t : I × I) (s : Bool) : I := if s then t.2 else t.1

def fromBits (q : Assignment I) : Values I := fun s => q s=true

def edge (F : Table I) (y x : Cell I) (l : Nat) : Prop :=
  match x with
  | .single (.point (.delay b d)) => y=norm (.state b) ∧ l=d.val+1
  | .single (.point (.pos s)) => y=negPort s ∧ l=0
  | .single (.point (.test q)) => (∃ s, y=mismatch q s) ∧ l=0
  | .single (.point (.neg b)) => (∃ q, y=norm (.test q) ∧ F (fromBits q) b) ∧ l=0
  | .single (.point (.state b)) => y=norm (.neg b) ∧ l=0
  | .single (.pin t s) => y=norm (.neg (which t s)) ∧ l=0
  | _ => False

variable [Listed I] [DecidableEq I]

def Earlier (x y : Cell I) := (space I).dist x < (space I).dist y

theorem level {x y : Part I} (hx : x≠point (.fill 0)) (hy : y≠point (.fill 0))
    (h : height x<height y) : Earlier (.single x) (.single y) :=
  (space I).ordered x y hx hy (index_lt h)

theorem from_negative {x : Part I} (hx : x≠point (.fill 0)) (hh : height x<5)
    (s : Sense I) : Earlier (.single x) (negPort s) := by
  cases s with
  | mark => exact level hx (by simp) hh
  | lag i d => exact level hx (by simp) hh
  | pair t => exact (space I).early t x hx

theorem from_test (q : Assignment I) (s : Sense I) :
    Earlier (norm (.test q)) (mismatch q s) := by
  unfold mismatch
  split
  · exact from_negative (by simp) (by simp [height]) s
  · exact level (by simp) (by simp) (by simp [height])

theorem immediate {F : Table I} {x y : Cell I} (h : edge F y x 0) : Earlier x y := by
  cases x with
  | twin t => contradiction
  | single x =>
    cases x with
    | pin t s =>
      obtain ⟨rfl,_⟩ := h
      exact level (by simp) (by simp) (by simp [height])
    | point x =>
      cases x with
      | fill _ | input => contradiction
      | delay b d => obtain ⟨_,h0⟩ := h;omega
      | pos s =>
        obtain ⟨rfl,_⟩ := h
        exact from_negative (by simp) (by simp [height]) s
      | test q => obtain ⟨⟨s,rfl⟩,_⟩ := h;exact from_test q s
      | neg b =>
        obtain ⟨⟨q,rfl,_⟩,_⟩ := h
        exact level (by simp) (by simp) (by simp [height])
      | state b =>
        obtain ⟨rfl,_⟩ := h
        exact level (by simp) (by simp) (by simp [height])

theorem earlier_ne {x y : Cell I} (h : Earlier x y) : y≠x := by
  rintro rfl
  exact (Nat.lt_irrefl ((space I).dist _)) h

theorem legal {F : Table I} {y x : Cell I} {l : Nat} (h : edge F y x l) :
    y≠x ∧ l<16 ∧ (l=0 → (space I).dist x<(space I).dist y) := by
  by_cases hl : l=0
  · subst l
    have he := immediate h
    exact ⟨earlier_ne he,by decide,fun _ => he⟩
  unfold edge at h
  split at h <;> try contradiction
  · obtain ⟨rfl,he⟩ := h
    exact ⟨by simp [norm],by omega,fun e => (hl e).elim⟩
  all_goals exact (hl h.2).elim

def network (F : Table I) (report : I) : Net (space I) where
  inp := .input
  out := .state report
  ne := by change Rail.input≠Rail.fill 0;simp
  separate := by change Rail.state report≠Rail.fill 0;simp
  edge := edge F
  legal := legal

end StopOctal.One17.Port
