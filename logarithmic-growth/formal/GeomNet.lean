import GeomContacts
import One17Selection

/-! A finite-rank paired-port network. `edge y x l` is a positive input
read from lane y l blocks before lane x. Each single lane is the NOR of
these inputs (and the marker for the designated input), each paired
lane also reads one disjoint sumset. -/
namespace StopOctal.One17.Geo
open Atom Lane
variable {A B : Type} [DecidableEq A] [DecidableEq B] {c : Space A B}

structure Net (c : Space A B) where
  inp : A
  out : A
  ne : inp≠c.f
  separate : out≠c.f
  edge : Lane A B → Lane A B → Nat → Prop
  legal : ∀ {y x l}, edge y x l → y≠x ∧ l<16 ∧ (l=0 → c.dist x<c.dist y)

namespace Net
variable (P : Net c)
def Visible (x : Lane A B) := x=norm c.f ∨ x=norm P.out
def Seed (v : Nat) := c.posn (norm P.inp) v
def Lag (j : Nat) := (j<c.M ∧ c.Free j) ∨
  ∃ y x l, P.edge y x l ∧ c.Route y x l j
def Mask (j : Nat) := ∃ x, ¬P.Visible x ∧ c.Route (norm c.f) x 0 j

def DelayIn (val : Lane A B → Nat → Prop) (x : Lane A B) (i : Nat) :=
  ∃ y j l, P.edge y x l ∧ 1≤j ∧ j+l=i ∧ val y j
def PairIn (val : Lane A B → Nat → Prop) (x : Lane A B) (i : Nat) :=
  ∃ b j k, x=.twin b ∧ 1≤j ∧ 1≤k ∧ j+k=i ∧ val (jack b false) j ∧ val (jack b true) k

structure Run (v : Nat) where
  val : Lane A B → Nat → Prop
  fillers : ∀ x, c.Filler x → ∀ i, 1≤i → val x i
  law : ∀ x i, 1≤i → (val x i ↔
    ¬(x=norm P.inp ∧ i=v) ∧ ¬P.DelayIn val x i ∧ ¬PairIn val x i)

def locations (e : Delays) :=
  (∀ t, t∈e.E ↔ t+1≤c.M ∧ c.Outside (t+1)) ∧
  (∀ t, t∈e.J ↔ P.Lag (t+1)) ∧
  (∀ t, t∈e.B ↔ P.Mask (t+2))

noncomputable def base : Delays := by
  classical
  exact {
    E := (List.range c.M).filter fun t => decide (c.Outside (t+1))
    J := (List.range (16*c.M)).filter fun t => decide (P.Lag (t+1))
    B := (List.range c.M).filter fun t => decide (P.Mask (t+2))
  }

variable {P} {v t j : Nat} {x y : Lane A B}

omit [DecidableEq B] in
theorem Lag.bounded (h : P.Lag j) : j<16*c.M := by
  rcases h with ⟨he,_⟩|⟨_,_,_,hw,hj⟩
  · omega
  · exact hj.bound (P.legal hw).2.1

omit [DecidableEq B] in
theorem Mask.bounded (h : P.Mask j) : 2≤j ∧ j<c.M := by
  obtain ⟨x,hx,hr⟩ := h
  have he := hr.address
  rw [Nat.zero_mul,Nat.zero_add] at he
  have := c.range (norm c.f)
  have := c.first x (fun h => hx (.inl h));omega

omit [DecidableEq B] in
theorem laws (P : Net c) : P.locations P.base := by
  simp only [locations,base,List.mem_filter,List.mem_range,decide_eq_true_eq]
  refine ⟨fun _ => Iff.rfl,fun t => ?_,fun t => ?_⟩
  · exact ⟨And.right,fun h => ⟨by have := h.bounded;omega,h⟩⟩
  · exact ⟨And.right,fun h => ⟨by have := h.bounded;omega,h⟩⟩

omit [DecidableEq B] in
theorem root (P : Net c) : 0∈P.base.E := by
  apply (P.laws.1 _).mpr
  have := c.width
  refine ⟨by omega,fun x h => ?_⟩
  obtain ⟨i,hi⟩ := h.index
  have := hi.room;have := c.range x;omega

omit [DecidableEq B] in
theorem seed_large (P : Net c) (hv : 2≤v) : c.M<P.Seed v := by
  have h := Nat.mul_le_mul_right c.M hv
  have := c.range (norm P.inp)
  unfold Seed Space.posn;omega

omit [DecidableEq B] in
theorem seed_at (P : Net c) (hv : 1≤v) : c.At (norm P.inp) v (P.Seed v) :=
  c.at_pos _ hv

end Net
end StopOctal.One17.Geo
