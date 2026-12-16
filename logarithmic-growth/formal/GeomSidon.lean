import GeomProject

/-! The only address sums in the code are a private pair and
its own sum gate. The unordered sum of two arbitrary lanes uniquely
determines the summands; this is the no-cross-talk condition for lags. -/
namespace StopOctal.One17.Geo
open Atom Lane
variable {A B : Type} [DecidableEq A] [DecidableEq B]
  {c : Space A B} {x y z u v : Lane A B} {a : Atom A B} {b : B}

theorem read_point (p : A) (x : Lane A B) :
    read (.point p) x=if x=norm p then 1 else 0 := by
  cases x with
  | single a => simp [read,norm];grind
  | twin t => simp [read,norm]

theorem read_pin (b : B) (s : Bool) (x : Lane A B) :
    0<read (.pin b s) x ↔ x=jack b s ∨ x=.twin b := by
  cases x with
  | single a => simp [read,jack];grind
  | twin t => cases s <;> simp [read,jack] <;> grind

theorem self (a : Atom A B) : read a (.single a)=1 := by simp [read]

theorem two (h : ∀ s, 0<read (.pin b s) x) : x=.twin b := by
  have hf := (read_pin b false x).mp (h _)
  have ht := (read_pin b true x).mp (h _)
  rcases hf with rfl|he
  · simp [jack] at ht
  · exact he

namespace Space

theorem distinct (h : c.dist x=c.dist y) : x=y := by
  have one {b : B} {z : Lane A B} (he : c.dist (.twin b)=c.dist z) : z=.twin b :=
    two (fun s => by rw [←project he];exact (read_pin ..).mpr (.inr rfl))
  cases x with
  | twin b => exact (one h).symm
  | single a =>
    cases y with
    | twin b => exact one h.symm
    | single b =>
      have hh := project h a
      simp [read] at hh;grind

/-- Covering both private atoms requires their own port, or the two
corresponding singleton pins. -/
theorem both (h : ∀ s, 0<read (.pin b s) x+read (.pin b s) y) :
    x=.twin b ∨ y=.twin b ∨
    (x=jack b false ∧ y=jack b true) ∨ (x=jack b true ∧ y=jack b false) := by
  have hh (s : Bool) : (x=jack b s ∨ x=.twin b) ∨ (y=jack b s ∨ y=.twin b) := by
    rw [←read_pin,←read_pin];have := h s;omega
  have hf := hh false
  have ht := hh true
  unfold jack at *
  grind

theorem sum_shape (h : c.dist x+c.dist y=c.dist z) :
    ∃ b, z=.twin b ∧
      ((x=jack b false ∧ y=jack b true) ∨ (x=jack b true ∧ y=jack b false)) := by
  have hx := (c.range x).1;have hy := (c.range y).1
  cases z with
  | twin b =>
    have hs (s : Bool) : 0<read (.pin b s) x+read (.pin b s) y := by
      rw [project_sum h];exact (read_pin ..).mpr (.inr rfl)
    rcases both hs with rfl|rfl|he
    · omega
    · omega
    · exact ⟨_,rfl,he⟩
  | single a =>
    exfalso
    have h1 (z : Lane A B) (hz : ∀ a', read a' z≤read a' (.single a)) : z=.single a := by
      cases z with
      | single b =>
        have := hz b;simp [read] at this;grind
      | twin b =>
        have ht : (.single a : Lane A B)=.twin b :=
          two (fun s => Nat.lt_of_lt_of_le ((read_pin ..).mpr (.inr rfl)) (hz _))
        contradiction
    have he : x=.single a := h1 x (fun b => by have := project_sum h b;omega)
    subst x;omega

theorem twin_pair (h : c.dist (.twin b)+c.dist y=c.dist u+c.dist v) :
    (.twin b : Lane A B)=u ∨ (.twin b : Lane A B)=v := by
  have hs (s : Bool) : 0<read (.pin b s) u+read (.pin b s) v := by
    rw [←project_pair h]
    exact Nat.lt_of_lt_of_le ((read_pin ..).mpr (.inr rfl)) (Nat.le_add_right _ _)
  have hy := (c.range y).1
  have hd := c.ports b
  rcases both hs with rfl|rfl|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact .inl rfl
  · exact .inr rfl
  · omega
  · omega

theorem match_left (h : c.dist x+c.dist y=c.dist u+c.dist v) :
    x=u ∨ x=v := by
  have rev {b : B} {z : Lane A B} (he : c.dist (.twin b)+c.dist z=c.dist x+c.dist y) :
      x=.twin b ∨ x=z := by
    rcases twin_pair he with h1|h1
    · exact .inl h1.symm
    · right;subst y;exact distinct (c:=c) (by omega)
  cases x with
  | twin b => exact twin_pair h
  | single a =>
    cases u with
    | twin b => exact rev h.symm
    | single a' =>
      cases v with
      | twin b => exact (rev ((Nat.add_comm _ _).trans h.symm)).symm
      | single a'' =>
        have hh := project_pair h a
        rw [self] at hh
        by_cases he : a=a'
        · exact .inl (congrArg single he)
        by_cases he' : a=a''
        · exact .inr (congrArg single he')
        simp [read,he,he'] at hh

theorem sidon (h : c.dist x+c.dist y=c.dist u+c.dist v) :
    (x=u ∧ y=v) ∨ (x=v ∧ y=u) := by
  rcases match_left h with rfl|rfl
  · exact .inl ⟨rfl,distinct (c:=c) (by omega)⟩
  · exact .inr ⟨rfl,distinct (c:=c) (by omega)⟩

end Space
end StopOctal.One17.Geo
