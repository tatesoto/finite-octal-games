import Outcome

/-! Local mex and Boolean semantics of the actual gate offsets in the
boundedness construction. The two-hole cover is a hypothesis
about all moves other than the designated local wires. -/
namespace StopOctal.Gates

structure TwoHoles (base : Nat → Prop) (a b : Nat) : Prop where
  lt : a < b
  low : ¬base a
  high : ¬base b
  fill : ∀ z, z < b → z ≠ a → base z

theorem switch_mex {base extra : Nat → Prop} {a b : Nat}
    (h : TwoHoles base a b) (miss : ¬extra b) (bit : Bool)
    (hit : extra a ↔ bit = true) :
    IsMex (fun z => base z ∨ extra z) (if bit then b else a) := by
  cases bit with
  | false =>
    refine ⟨?_,?_⟩
    · rintro (e | e)
      · exact h.low e
      · exact Bool.false_ne_true (hit.mp e)
    · intro z hz
      exact .inl (h.fill z (Nat.lt_trans hz h.lt) (Nat.ne_of_lt hz))
  | true =>
    refine ⟨?_,?_⟩
    · exact fun e => e.elim h.high miss
    · intro z hz
      by_cases he : z = a
      · subst z
        exact .inr (hit.mpr rfl)
      · exact .inl (h.fill z hz he)

inductive Source where
  | ga | gb | gc | rx | ry
  deriving DecidableEq

inductive Target where
  | ga | gb | gc | gh
  deriving DecidableEq

def common : Nat := S + 8334013

def Source.other : Source → Nat
  | .ga => S + 19019995
  | .gb => S + 19019997
  | .gc => S + 19019999
  | .rx => S + 4968606
  | .ry => S + 5039204

def Source.color : Source → Nat
  | .gb => 1
  | .gc => 2
  | _ => 0

def Target.color : Target → Nat
  | .gb => 1
  | .gc => 2
  | _ => 0

def Target.other : Target → Nat
  | .ga => S + 19019995
  | .gb => S + 19019997
  | .gc => S + 19019999
  | .gh => S + 26285240

def Source.value (i : Source) (x : Bool) := if x then common else i.other

theorem bit_test (i : Source) (x : Bool) : i.value x = common ↔ x = true := by
  cases i <;> cases x <;> decide

theorem incompatible (i : Source) (t : Target) (x : Bool) :
    i.color ≠ t.color → i.value x ≠ t.other := by
  cases i <;> cases t <;> cases x <;> decide

def wire (inputs : List (Source × Bool)) (z : Nat) : Prop :=
  ∃ u ∈ inputs, u.1.value u.2 = z

theorem nor (t : Target) (base : Nat → Prop) (inputs : List (Source × Bool))
    (h : TwoHoles base common t.other)
    (edge : ∀ u ∈ inputs, u.1.color ≠ t.color) :
    IsMex (fun z => base z ∨ wire inputs z)
      (if inputs.any Prod.snd then t.other else common) := by
  apply switch_mex h
  · rintro ⟨u,hu,he⟩
    exact incompatible _ _ _ (edge u hu) he
  · simp only [wire,bit_test,List.any_eq_true]

/-- Numerics for the two reads. The chosen
donor and the lowered partner fill the first hole, while the other donor
tag misses both holes. -/
def Hit (yes no lo first second : Nat) : Prop :=
  ((S+yes) ^^^ lo) = S+first ∧
  ((S+no) ^^^ lo) ≠ S+first ∧
  ((S+no) ^^^ lo) ≠ S+second ∧ first < second

instance (yes no lo first second : Nat) : Decidable (Hit yes no lo first second) := by
  unfold Hit; infer_instance

theorem reads :
    Hit 8334013 19019995 (2*1735953+1) 4968606 8334013 ∧
    Hit 8334013 19019995 (2*1697644+1) 5039204 8334013 := by decide

end StopOctal.Gates
