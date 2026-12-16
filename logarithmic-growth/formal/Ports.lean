import GeomGap
import FiniteNames

/-! A finite truth-table language. Each state bit at n may use a marker
at n, any positive delays 1 through 15, and any positive pair sums of
states. There are no same-time dependencies in this interface. -/
namespace StopOctal.One17.Port
open Geo Atom Lane Listed
variable {I : Type}

inductive Sense (I : Type) where
  | mark
  | lag (i : I) (d : Fin 15)
  | pair (t : I × I)
  deriving DecidableEq

instance [Listed I] : Listed (Sense I) where
  all := [.mark] ++ all.map (fun t : I × Fin 15 => .lag t.1 t.2) ++
    all.map (fun t : I × I => .pair t)
  mem x := by
    cases x with
    | mark => simp
    | lag i d =>
      exact List.mem_append.mpr (.inl (List.mem_append.mpr (.inr
        (List.mem_map.mpr ⟨(i,d),mem _,rfl⟩))))
    | pair t => exact List.mem_append.mpr (.inr (List.mem_map.mpr ⟨t,mem _,rfl⟩))

abbrev States (I : Type) := I → Nat → Prop
abbrev Values (I : Type) := Sense I → Prop
abbrev Table (I : Type) := Values I → I → Prop

def observe (w : States I) (v n : Nat) : Values I
  | .mark => n=v
  | .lag b d => ∃ j, 0<j ∧ j+(d.val+1)=n ∧ w b j
  | .pair t => Clocks.Sum (w t.1) (w t.2) n

def Law (F : Table I) (v : Nat) (w : States I) :=
  ∀ n, 0<n → ∀ i, w i n ↔ F (observe w v n) i

inductive Rail (I R : Type) where
  | fill (q : Fin 3)
  | input
  | delay (b : I) (d : Fin 15)
  | pos (s : Sense I)
  | test (q : R)
  | neg (b : I)
  | state (b : I)
  deriving DecidableEq

instance {R : Type} [Listed I] [Listed R] : Listed (Rail I R) where
  all := [.input] ++ all.map Rail.fill ++
    all.map (fun t : I × Fin 15 => .delay t.1 t.2) ++
    all.map Rail.pos ++ all.map Rail.test ++ all.map Rail.neg ++ all.map Rail.state
  mem x := by
    cases x <;> simp [mem]

instance {A B : Type} [Listed A] [Listed B] : Listed (Atom A B) where
  all := all.map Atom.point ++ all.map (fun t : B × Bool => .pin t.1 t.2)
  mem x := by
    cases x with
    | point a => exact List.mem_append.mpr (.inl (List.mem_map.mpr ⟨a,mem _,rfl⟩))
    | pin b s => exact List.mem_append.mpr (.inr (List.mem_map.mpr ⟨(b,s),mem _,rfl⟩))

abbrev Assignment (I : Type) := Sense I → Bool
abbrev R (I : Type) := Rail I (Assignment I)
abbrev Part (I : Type) := Atom (R I) (I × I)
abbrev Cell (I : Type) := Lane (R I) (I × I)

def height : Part I → Nat
  | .point (.fill _) | .point .input | .point (.delay _ _) => 5
  | .point (.pos _) => 4
  | .point (.test _) => 3
  | .point (.neg _) => 2
  | .point (.state _) | .pin _ _ => 1

theorem height_bound (x : Part I) : height x<6 := by
  cases x with
  | point p => cases p <;> simp [height]
  | pin _ _ => simp [height]

variable [Listed I] [DecidableEq I]

def index (x : Part I) := height x * size (Part I)+(code x).val

theorem index_lt {x y : Part I} (h : height x<height y) : index x<index y := by
  have hh := Nat.mul_le_mul_right (size (Part I)) (show height x+1≤height y from h)
  have hx : (code x).val<size (Part I) := (code x).isLt
  rw [Nat.add_mul,Nat.one_mul] at hh
  unfold index;omega

theorem inj {x y : Part I} (h : index x=index y) : x=y := by
  have ht : height x=height y := by
    rcases Nat.lt_trichotomy (height x) (height y) with hh|hh|hh
    · exact (Nat.ne_of_lt (index_lt hh) h).elim
    · exact hh
    · exact (Nat.ne_of_lt (index_lt hh) h.symm).elim
  unfold index at h
  rw [ht] at h
  have he : code x=code y := Fin.ext (Nat.add_left_cancel h)
  exact (decode_code x).symm.trans ((congrArg decode he).trans (decode_code y))

def space (I : Type) [Listed I] [DecidableEq I] : Space (R I) (I × I) where
  f := .fill 0
  g := .fill 1
  h := .fill 2
  fg := by simp
  fh := by simp
  gh := by simp
  m := 6*size (Part I)
  id := index
  inj := inj
  bounded a := by
    have hh := Nat.mul_le_mul_right (size (Part I)) (show height a+1≤6 from height_bound a)
    rw [Nat.add_mul,Nat.one_mul] at hh
    have hx : (code a).val<size (Part I) := (code a).isLt
    unfold index;omega

end StopOctal.One17.Port
