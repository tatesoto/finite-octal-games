import One17Law

/-! The external scalar circuit. A stored E or J entry t denotes t+1;
a stored B entry t denotes t+2. Thus positivity is intrinsic, even
for empty wire lists. Membership is over all naturals, with L 0 false. -/
namespace StopOctal.One17

structure Delays where
  E : List Nat
  J : List Nat
  B : List Nat

namespace Delays
def forbidden (d : Delays) (L : Nat → Prop) (k : Nat) :=
  (∃ i j, L i ∧ L j ∧ i+j=k) ∨ (∃ t, t∈d.E ∧ k=t+1) ∨
  (∃ t j, t∈d.J ∧ k=j+t+1 ∧ L j)

def mask (d : Delays) (A : Nat → Prop) (k : Nat) :=
  ∃ t j, t∈d.B ∧ k=j+t+2 ∧ A j

structure Solution (d : Delays) where
  L : Nat → Prop
  W : Nat → Prop
  rooted : 0∈d.E
  logic : ∀ k, L k ↔ 1≤k ∧ ¬d.forbidden L k
  report : ∀ k, W k ↔ L k ∧ ¬d.mask W k
  separated : ∀ k, d.mask W k → ¬d.mask (fun j => L j ∧ ¬W j) k

namespace Solution
open Rows
variable {d : Delays} (x : Solution d)

theorem late (k : Nat) (h : x.L k) : 2≤k := by
  obtain ⟨hk,hf⟩ := (x.logic k).mp h
  by_cases he : k=1
  · exact (hf (.inr (.inl ⟨0,x.rooted,he⟩))).elim
  · omega

theorem sub (k : Nat) (h : x.W k) : x.L k := ((x.report k).mp h).1

noncomputable def on (k : Nat) : Bool := by
  classical
  exact decide (x.L k)

noncomputable def input (k : Nat) : Mask := by
  classical
  exact if d.mask x.W k then some true else if d.mask x.L k then some false else none

noncomputable def rows : Nat → Row
  | 0 => (false,Tail.initial)
  | k+1 => row (if k=0 then none else some (rows k)) (x.on (k+1)) (x.input (k+1))

theorem lit (k : Nat) : x.on k=true ↔ x.L k := by
  simp [on]

theorem dark (k : Nat) : x.on k=false ↔ ¬x.L k := by
  simp [on]

theorem visible (k : Nat) : x.input k=some true ↔ d.mask x.W k := by
  unfold input
  split <;> simp_all <;> split <;> simp

theorem hidden (k : Nat) : x.input k=some false ↔
    d.mask (fun j => x.L j ∧ ¬x.W j) k := by
  unfold input
  constructor
  · intro e
    split at e <;> try contradiction
    rename_i h
    split at e <;> try contradiction
    rename_i h'
    obtain ⟨t,j,ht,he,hl⟩ := h'
    exact ⟨t,j,ht,he,hl,fun hw => h ⟨t,j,ht,he,hw⟩⟩
  · intro he
    have hm := fun h => x.separated k h he
    obtain ⟨t,j,ht,he,hl,_⟩ := he
    have ha : d.mask x.L k := ⟨t,j,ht,he,hl⟩
    rw [ite_eq_right hm,ite_eq_left ha]

theorem start : x.on 1=false ∧ x.input 1=none := by
  constructor
  · exact (x.dark _).mpr (fun h => by have := x.late 1 h;omega)
  · have hn : ∀ A, ¬d.mask A 1 := by rintro A ⟨t,j,_,he,_⟩;omega
    simp [input,hn]

theorem active (k : Nat) : (x.rows k).2=Tail.yes ↔ x.L k := by
  cases k with
  | zero =>
    have h : ¬x.L 0 := fun h => by have := x.late 0 h;omega
    simp [rows,h]
  | succ k => rw [←thirteen,rows,read,x.lit]

theorem first (k : Nat) : (x.rows k).1=true ↔ d.mask x.W k := by
  cases k with
  | zero =>
    have h : ¬d.mask x.W 0 := by rintro ⟨_,_,_,he,_⟩;omega
    simp [rows,h]
  | succ k => simp only [rows,row,beq_iff_eq,x.visible]

theorem sent (k : Nat) (h : x.L k) : (x.rows k).1=false ↔ x.W k := by
  rw [x.report,←x.first]
  simp [h]

noncomputable def plan : Plan :=
  ⟨x.L,x.W,x.rows,x.late,x.sub,x.active,x.sent⟩

theorem transition {k : Nat} (hk : 1≤k) :
    x.plan.rows k=row (x.plan.before k) (x.on k) (x.input k) := by
  cases k with
  | zero => omega
  | succ k =>
    change x.rows (k+1)=_
    rw [rows]
    simp [plan,Plan.before]

theorem hidden_label {j : Nat} (hj : x.L j) (hw : ¬x.W j) :
    x.plan.label .ytr j=12 := by
  have hm := mt (x.sent j hj).mp hw
  simp [Plan.label,plan,show (x.rows j).1=true by simpa using hm]

end Solution
end Delays
end StopOctal.One17
