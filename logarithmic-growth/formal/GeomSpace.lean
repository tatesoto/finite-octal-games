import GeomCarry

/-! A lane is one ordinary atom, one private atom, or a two-atom sum
port. Each private pair belongs to exactly one sum port. Our positive
distance is subtracted from n*M. The atom order is reversed, so that
positive base-16 weights replace signed weights throughout. -/
namespace StopOctal.One17.Geo

inductive Atom (A B : Type) where
  | point (x : A)
  | pin (y : B) (s : Bool)
  deriving DecidableEq

inductive Lane (A B : Type) where
  | single (a : Atom A B)
  | twin (y : B)
  deriving DecidableEq

variable {A B : Type}
open Atom Lane

abbrev norm (a : A) : Lane A B := .single (.point a)
abbrev jack (b : B) (s : Bool) : Lane A B := .single (.pin b s)

structure Space (A B : Type) where
  f : A
  g : A
  h : A
  fg : f≠g
  fh : f≠h
  gh : g≠h
  m : Nat
  id : Atom A B → Nat
  bounded : ∀ a, id a<m
  inj : ∀ {a b}, id a=id b → a=b

namespace Space
variable [DecidableEq A] (c : Space A B)

def scale := 16^(c.m+1)
def M := 64*c.scale

def level : Lane A B → Nat
  | .single (.point a) => if a=c.f then 4 else 1
  | .single (.pin _ _) => 1
  | .twin _ => 2

def marks : Lane A B → List Nat
  | .single a => [c.id a+1]
  | .twin b => [c.id (.pin b false)+1,c.id (.pin b true)+1]

def dist (x : Lane A B) := c.level x*c.scale+mass (c.marks x)

omit [DecidableEq A] in
theorem pos : 0<c.scale := Nat.pow_pos (by decide)

omit [DecidableEq A] in
theorem large : 16≤c.scale := by
  have h : 0<(16:Nat)^c.m := Nat.pow_pos (by decide)
  unfold scale
  rw [Nat.pow_succ];omega

omit [DecidableEq A] in
theorem width : 1024≤c.M := by have := c.large;unfold M;omega

omit [DecidableEq A] in
theorem id_small (a : Atom A B) : 16*16^(c.id a)<c.scale := by
  unfold scale
  rw [←Nat.pow_succ']
  exact Nat.pow_lt_pow_right (by decide) (Nat.succ_lt_succ (c.bounded a))

theorem single_eq (a : Atom A B) :
    c.dist (.single a)=c.level (.single a)*c.scale+16^(c.id a) := by
  simp [dist,mass,marks,weight]

theorem twin_eq (b : B) :
    c.dist (.twin b)=2*c.scale+(16^(c.id (.pin b false))+16^(c.id (.pin b true))) := by
  simp [dist,level,mass,marks,weight]

theorem ports (b : B) : c.dist (.twin b)=c.dist (jack b false)+c.dist (jack b true) := by
  rw [twin_eq,single_eq,single_eq]
  simp only [level];omega

theorem limits (x : Lane A B) : c.scale≤c.dist x ∧ c.dist x<5*c.scale := by
  cases x with
  | single a =>
    have := c.id_small a
    rw [single_eq]
    cases a with
    | point a => simp only [level];split <;> omega
    | pin _ _ => simp only [level];omega
  | twin b =>
    have := c.id_small (.pin b false)
    have := c.id_small (.pin b true)
    rw [twin_eq];omega

theorem range (x : Lane A B) : 0<c.dist x ∧ 4*c.dist x<c.M := by
  have := c.limits x;have := c.pos
  unfold M;omega

theorem first (x : Lane A B) (hx : x≠norm c.f) :
    c.dist x+2≤c.dist (norm c.f) := by
  have h := c.large
  rw [single_eq c (point c.f)]
  simp only [level,ite_true]
  apply Nat.le_trans _ (Nat.le_add_right _ _)
  cases x with
  | single a =>
    have := c.id_small a
    rw [single_eq]
    cases a with
    | point a =>
      have ha : a≠c.f := fun e => hx (congrArg norm e)
      simp only [level,ha,ite_false];omega
    | pin _ _ => simp only [level];omega
  | twin b =>
    have := c.id_small (.pin b false)
    have := c.id_small (.pin b true)
    rw [twin_eq];omega

theorem early (b : B) (a : Atom A B) (ha : a≠.point c.f) :
    c.dist (.single a)<c.dist (.twin b) := by
  have := c.id_small a
  rw [single_eq,twin_eq]
  apply Nat.lt_of_lt_of_le _ (Nat.le_add_right _ _)
  cases a with
  | point a =>
    have he : a≠c.f := fun e => ha (congrArg point e)
    simp only [level,he,ite_false];omega
  | pin _ _ => simp only [level];omega

theorem ordered (a b : Atom A B) (ha : a≠.point c.f) (hb : b≠.point c.f)
    (he : c.id a<c.id b) : c.dist (.single a)<c.dist (.single b) := by
  have hl (x : Atom A B) (hx : x≠.point c.f) : c.level (.single x)=1 := by
    cases x with
    | point x => simp [level,show x≠c.f from fun e => hx (congrArg point e)]
    | pin _ _ => rfl
  rw [single_eq,single_eq,hl a ha,hl b hb]
  exact Nat.add_lt_add_left (Nat.pow_lt_pow_right (by decide) he) _

omit [DecidableEq A] in
theorem mark_bounds (x : Lane A B) :
    (c.marks x).length≤2 ∧ ∀ i ∈ c.marks x, i≤c.m+1 := by
  cases x with
  | single a => simp [marks,Nat.le_of_lt (c.bounded a)]
  | twin b =>
    have := c.bounded (.pin b false);have := c.bounded (.pin b true)
    simp [marks];omega

end Space
end StopOctal.One17.Geo
