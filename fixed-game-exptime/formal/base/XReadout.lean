import XBlock
import XRules

/-! The readout interface. This file does not construct the octal compiler or the packed machine.
It composes an actual mex sheet, real control labels, positional observations and literal binary words. -/
namespace FixedOctal
open Bits StopOctal
attribute [local instance] Classical.propDecidable

namespace Block

theorem blocks_inj {c J : Nat} (hc : 0<c) (hs : J>0) (hb : 65*J<Q c)
    {a b : Word} (h : a.flatMap (block c J)=b.flatMap (block c J)) : a=b := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => rfl
    | cons k b =>
      have p := congrArg List.length h
      rw [blocks_length,blocks_length,List.length_nil,Nat.mul_zero,List.length_cons,Nat.mul_succ] at p
      have u : 0<width c := by unfold width;omega
      omega
  | cons k a ih =>
    cases b with
    | nil =>
      have p := congrArg List.length h
      rw [blocks_length,blocks_length,List.length_nil,Nat.mul_zero,List.length_cons,Nat.mul_succ] at p
      have u : 0<width c := by unfold width;omega
      omega
    | cons j b =>
      simp only [List.flatMap_cons] at h
      have e := List.append_inj_left h (by simp [block])
      have f : k=j := by
        cases k <;> cases j
        · rfl
        · exact False.elim (distinct_blocks hs hb e)
        · exact False.elim (distinct_blocks hs hb e.symm)
        · rfl
      rw [f,ih (List.append_inj_right h (by simp [block]))]

theorem encode_inj {c J Z : Nat} (hc : 0<c) (hs : J>0) (hb : 65*J<Q c)
    {a b : Word} (h : encode c Z J a=encode c Z J b) : a=b := by
  unfold encode at h
  have e := List.append_inj_left' (List.append_inj_left' h rfl) rfl
  exact blocks_inj hc hs hb (List.append_inj_right e rfl)

theorem index_inj {c J Z : Nat} (hc : 0<c) (hs : J>0) (hb : 65*J<Q c) (hz : Z<Q c)
    {a b : Word} (h : index c a=index c b) : a=b := by
  apply encode_inj (Z:=Z) hc hs hb
  rw [←encoded_heap hc hs hb hz,←encoded_heap hc hs hb hz,h]

theorem heap_inj {Z J t s : Nat} (p : 0<J) (a : 0<t) (b : 0<s)
    (h : heap Z J t=heap Z J s) : t=s := by
  unfold heap at h
  have k := Nat.eq_of_mul_eq_mul_left (show 0<4*J by omega)
    (show (4*J)*(t-1)=(4*J)*(s-1) by omega)
  omega

theorem index_pos (c : Nat) (x : Word) : 0<index c x := by
  unfold index
  omega

end Block

/-- Hypotheses on the marked columns of the physical board.
The actual game is not an arbitrary assigned word: the two columns are sheets for legal mex. -/
structure Port (e : Edits) (Z J : Nat) (Output : Nat → Prop) where
  scale_pos : 0<J
  main : Edits.Sheet (e.rules true true)
  control : Edits.Sheet (e.rules false false)
  marked : ∀ t, 0<t →
    (Output t → main.label (Block.heap Z J t)=4) ∧
    (¬Output t → main.label (Block.heap Z J t)=0) ∧
    control.label (Block.heap Z J t)=0
  outside : ∀ n, (¬∃ t, 0<t ∧ n=Block.heap Z J t) →
    (main.label n=0 ↔ control.label n=0)

def Loses (R : Rules) (w : Word) := Valid w ∧ NormalPlay.losing R [value w]
def Wins (R : Rules) (w : Word) := Valid w ∧ ¬NormalPlay.losing R [value w]

namespace Port
variable {e : Edits} {Z J c t : Nat} {Output : Nat → Prop} {L : Word → Prop}
variable (p : Port e Z J Output)
include p

theorem changed (n : Nat) :
    NormalPlay.losing (e.rules true true) [n] ↔
      NormalPlay.losing (e.rules false false) [n] ∧
      ¬∃ t, 0<t ∧ n=Block.heap Z J t ∧ Output t := by
  rw [p.main.loss,p.control.loss]
  by_cases h : ∃ t, 0<t ∧ n=Block.heap Z J t
  · obtain ⟨t,h,rfl⟩ := h
    obtain ⟨h₁,h₂,h₃⟩ := p.marked t h
    have q : (∃ s, 0<s ∧ Block.heap Z J t=Block.heap Z J s ∧ Output s) ↔ Output t := by
      constructor
      · rintro ⟨s,hs,e,b⟩
        rw [Block.heap_inj p.scale_pos h hs e]
        exact b
      · exact fun e => ⟨t,h,rfl,e⟩
    rw [q,h₃]
    by_cases e : Output t
    · rw [h₁ e]
      simp [e]
    · rw [h₂ e]
      simp [e]
  · exact ⟨fun e => ⟨(p.outside n h).mp e,fun ⟨t,u,v,_⟩ => h ⟨t,u,v⟩⟩,
           fun e => (p.outside n h).mpr e.1⟩

def Selects (c : Nat) (Output : Nat → Prop) (L : Word → Prop) :=
  ∀ t, 0<t → (Output t ↔ ∃x,L x ∧ t=Block.index c x)

theorem probe (hc : 0<c) (hb : 65*J<Block.Q c) (hz : Z<Block.Q c)
    (h : Selects c Output L) (x : Word) :
    game (e.rules true true) (value (Block.encode c Z J x)) = (if L x then 4 else 0) := by
  classical
  rw [Block.value_encode hc hb hz,←p.main.correct]
  let t := Block.index c x
  have h₀ := Block.index_pos c x
  have q : Output t ↔ L x := by
    rw [h t h₀]
    constructor
    · rintro ⟨y,hy,e⟩
      have u := Block.index_inj (Z:=Z) hc p.scale_pos hb hz e
      rwa [u]
    · exact fun hy => ⟨x,hy,rfl⟩
  rcases p.marked t h₀ with ⟨a,b,_⟩
  change p.main.label (Block.heap Z J t) = _
  by_cases v : L x
  · rw [ite_eq_left v,a (q.mpr v)]
  · rw [ite_eq_right v,b (fun g => v (q.mp g))]

theorem reduction (hc : 0<c) (hb : 65*J<Block.Q c) (hz : Z<Block.Q c)
    (h : Selects c Output L) (x : Word) :
    (Wins (e.rules true true) (Block.encode c Z J x) ↔ L x) ∧
    (Loses (e.rules true true) (Block.encode c Z J x) ↔ ¬L x) := by
  classical
  have g := p.probe hc hb hz h x
  have v := Block.canonical_encode (c:=c) (Z:=Z) p.scale_pos x
  unfold Wins Loses
  rw [NormalPlay.single,g]
  by_cases y : L x <;> simp [y,v]

theorem exact_words (hc : 0<c) (hb : 65*J<Block.Q c) (hz : Z<Block.Q c)
    (h : Selects c Output L) (n : Nat) :
    NormalPlay.losing (e.rules true true) [n] ↔
      NormalPlay.losing (e.rules false false) [n] ∧
      ¬∃ x,L x ∧ Bits.canonical n=Block.encode c Z J x := by
  rw [p.changed]
  have u : (∃ t,0<t ∧ n=Block.heap Z J t ∧ Output t) ↔
      ∃ x,L x ∧ Bits.canonical n=Block.encode c Z J x := by
    constructor
    · rintro ⟨t,ht,eq,output⟩
      obtain ⟨x,hx,rfl⟩ := (h t ht).mp output
      refine ⟨x,hx,?_⟩
      rw [eq,Block.encoded_heap hc p.scale_pos hb hz]
    · rintro ⟨x,hx,eq⟩
      have eq' := congrArg value eq
      rw [canonical_value,Block.value_encode hc hb hz] at eq'
      exact ⟨_,Block.index_pos c x,eq',(h _ (Block.index_pos c x)).mpr ⟨x,hx,rfl⟩⟩
  rw [u]

end Port
end FixedOctal

