import ShortSynthesis

/-! Extraction from guarded support equations to an actual finite design. -/
namespace FixedOctal.Synthesis
open Circuit

variable {P : Type} {τ : P → Nat} {L : List (Lang P)} {A F : Lang P}

def trace (L : List (Lang P)) (p : P) : Circuit.Signals L.length :=
  fun t i => 0<t ∧ L.get i p t

def Correct (τ : P → Nat) (L : List (Lang P)) (i : Fin L.length)
    (g : Gate L.length i.val) : Prop :=
  ∀ p t,0<t → (L.get i p t ↔ match g with
    | .singleton => t=1
    | .threshold => τ p≤t
    | .nor js => ∀ j∈js,¬trace L p t (inc i j)
    | .sum a b => ∃ x y : Fin t, t=x.val+y.val ∧ trace L p x.val a ∧ trace L p y.val b)

theorem earlier {i : Fin L.length} (h : A∈L.take i.val) :
    ∃ j : Fin i.val,L.get (inc i j)=A := by
  obtain ⟨k,hk,e⟩ := List.mem_iff_getElem.mp h
  have r : k<i.val := by simp only [List.length_take] at hk;omega
  exact ⟨⟨k,r⟩,by rw [List.getElem_take] at e;exact e⟩

theorem Good.choose_one (g : Good τ [] L) (i : Fin L.length) :
    ∃ b, Correct τ L i b := by
  cases g i with
  | unit e => exact ⟨.singleton,e⟩
  | threshold e => exact ⟨.threshold,e⟩
  | nor a b ha hb e =>
    obtain ⟨x,hx⟩ := earlier (i:=i) ha
    obtain ⟨y,hy⟩ := earlier (i:=i) hb
    refine ⟨.nor [x,y],fun p t h => ?_⟩
    rw [List.get_eq_getElem] at hx hy
    simp [trace,h,hx,hy,e p t h]
  | sum a b ha hb e =>
    obtain ⟨x,hx⟩ := List.mem_iff_get.mp (ha.resolve_right (by simp))
    obtain ⟨y,hy⟩ := List.mem_iff_get.mp (hb.resolve_right (by simp))
    refine ⟨.sum x y,fun p t h => ?_⟩
    rw [e p t h]
    constructor
    · rintro ⟨u,v,hu,hv,d,pu,pv⟩
      exact ⟨⟨u,by omega⟩,⟨v,by omega⟩,d.symm,⟨hu,hx.symm ▸ pu⟩,hv,hy.symm ▸ pv⟩
    · rintro ⟨u,v,d,⟨hu,pu⟩,hv,pv⟩
      rw [hx] at pu
      rw [hy] at pv
      exact ⟨u.val,v.val,hu,hv,d.symm,pu,pv⟩

theorem Good.extract (g : Good τ [] L) :
    ∃ C : Design L.length,∀ p,Solves C (τ p) (trace L p) := by
  let C : Design L.length := ⟨fun i => Classical.choose (g.choose_one i)⟩
  have k (i : Fin L.length) : Correct τ L i (C.gate i) :=
    Classical.choose_spec (g.choose_one i)
  refine ⟨C,fun p t i => ?_⟩
  unfold law
  apply and_congr_right
  intro ht
  have a := k i p t ht
  cases e : C.gate i <;> rw [e] at a <;> exact a

theorem Built.design (h : Built τ F) :
    ∃ (N : Nat) (C : Design N) (i : Fin N),∀ p t,0<t → (run C (τ p) t i ↔ F p t) := by
  obtain ⟨L,g,e⟩ := h
  obtain ⟨C,q⟩ := g.extract
  obtain ⟨i,u⟩ := List.mem_iff_get.mp e
  refine ⟨L.length,C,i,fun p t ht => ?_⟩
  rw [Circuit.unique (exact_run C (τ p)) (q p) t i]
  simp only [trace,ht,u,true_and]

end FixedOctal.Synthesis

