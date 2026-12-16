import Std

/-! A verified translation from one finite NOR graph to the exact
primary / auxiliary address convention. The two special raise outputs
are consecutive in gate order even for repeated signals. -/
namespace Moving.Catalogue

def Primary (n i : Nat) := i=0 ∨ (3≤i ∧ i<n ∧ i%2=1)
def Auxiliary (n i : Nat) := 2≤i ∧ i<n ∧ i%2=0

def loc (b : Bool) (j : Nat) :=
  if b then 2*j+2 else if j=0 then 0 else 2*j+1

structure Index {α : Type} (d r t : α) where
  n : Nat
  odd : n%2=1
  many : 15≤n
  atGate : Bool → α → Nat
  different : ∀ b c i j, atGate b i=atGate c j → b=c ∧ i=j
  primary : ∀ i, Primary n i ↔ ∃ x, atGate false x=i
  auxiliary : ∀ i, Auxiliary n i ↔ ∃ x, atGate true x=i
  erase : atGate false d=0
  first : atGate true r=n-3
  second : atGate true t=n-1

variable {α β : Type}

theorem thin (l : List α) : ∃ u : List α, u.Nodup ∧ ∀ x, x∈u ↔ x∈l := by
  classical
  induction l with
  | nil => exact ⟨[],by simp, fun _ => Iff.rfl⟩
  | cons a l ih =>
    obtain ⟨u,hu,h⟩ := ih
    by_cases e : a∈u
    · refine ⟨u,hu,fun x => ?_⟩
      simp only [List.mem_cons,←h]
      exact ⟨fun f => .inr f,fun f => f.elim (fun z => z.symm ▸ e) id⟩
    · exact ⟨a::u,List.nodup_cons.mpr ⟨e,hu⟩,fun x => by simp only [List.mem_cons,h]⟩

theorem injective_map {f : α → β} (hf : ∀ i j, f i=f j → i=j)
    {u : List α} (h : u.Nodup) : (u.map f).Nodup := by
  induction u with
  | nil => simp
  | cons i u ih =>
    obtain ⟨a,b⟩ := List.nodup_cons.mp h
    rw [List.map_cons,List.nodup_cons]
    refine ⟨?_,ih b⟩
    intro e
    obtain ⟨j,hj,g⟩ := List.mem_map.mp e
    exact a (hf _ _ g ▸ hj)

structure Rank (d r t : α) where
  m : Nat
  large : 7≤m
  tag : α → Nat
  bound : ∀ x, tag x<m
  inject : ∀ x y, tag x=tag y → x=y
  cover : ∀ i, i<m → ∃ x, tag x=i
  start : tag d=0
  late : tag r+2=m
  last : tag t+1=m

theorem rank {d r t : α} (h₁ : d≠r) (h₂ : d≠t) (h₃ : r≠t)
    (all : List α) (cover : ∀ x, x∈all)
    (spare : ∃ f : Fin 7 → α, ∀ i j, f i=f j → i=j) : Nonempty (Rank d r t) := by
  classical
  obtain ⟨u,hu,h⟩ := thin (all.filter (fun x => decide (x≠d ∧ x≠r ∧ x≠t)))
  have e (x : α) : x∈u ↔ x≠d ∧ x≠r ∧ x≠t := by simp [h,cover]
  let l := (d::u)++[r,t]
  have nop : l.Nodup := by
    apply List.nodup_append.mpr
    refine ⟨List.nodup_cons.mpr ⟨by simp [e],hu⟩,by simp [h₃],?_⟩
    intro a ha b hb
    simp only [List.mem_cons, List.not_mem_nil,or_false] at ha hb
    rcases ha with rfl|ha
    · rcases hb with rfl|rfl <;> assumption
    · have v := (e a).mp ha
      rcases hb with rfl|rfl
      · exact v.2.1
      · exact v.2.2
  have has (x : α) : x∈l := by
    by_cases a : x=d
    · simp [l,a]
    by_cases b : x=r
    · simp [l,b]
    by_cases c : x=t
    · simp [l,c]
    simp [l,e,a,b,c]
  obtain ⟨f,hf⟩ := spare
  have sub : (List.finRange 7).map f ⊆ l := fun {x} _ => has x
  have seven : 7≤l.length := by
    simpa using (injective_map hf (List.nodup_finRange 7)).length_le_of_subset sub
  have bnd (x : α) : l.idxOf x<l.length := List.idxOf_lt_length_iff.mpr (has x)
  have atR : l[(d::u).length]'(by simp [l])=r := by
    rw [List.getElem_append_right (Nat.le_refl _)];simp
  have atT : l[(d::u).length+1]'(by simp [l])=t := by
    rw [List.getElem_append_right (by omega)];simp
  refine ⟨⟨l.length,seven,fun x => l.idxOf x,bnd,?_,?_,?_,?_,?_⟩⟩
  · intro x y eq
    rw [← List.getElem_idxOf (bnd x),← List.getElem_idxOf (bnd y)]
    exact nop.getElem_inj.mpr eq
  · exact fun i hi => ⟨l[i],nop.idxOf_getElem i hi⟩
  · simp [l]
  · change l.idxOf r+2=l.length
    rw [←atR,nop.idxOf_getElem]
    simp [l]
  · change l.idxOf t+1=l.length
    rw [←atT,nop.idxOf_getElem]
    simp [l]


variable {d r t : α}

def Rank.indices (A : Rank d r t) : Index d r t where
  n := 2*A.m+1
  odd := by omega
  many := by have := A.large;omega
  atGate b i := loc b (A.tag i)
  different := by
    intro b c x y h
    cases b <;> cases c <;> simp only [loc,ite_false,ite_true,Bool.false_eq_true] at h
    · exact ⟨rfl,A.inject _ _ (by split at h <;> split at h <;> omega)⟩
    · split at h <;> omega
    · split at h <;> omega
    · exact ⟨rfl,A.inject _ _ (by omega)⟩
  primary := by
    intro i
    constructor
    · rintro (rfl|⟨a,b,c⟩)
      · exact ⟨d,by simp [loc,A.start]⟩
      · obtain ⟨x,h⟩ := A.cover (i/2) (by omega)
        exact ⟨x,by simp [loc,h,show i/2≠0 by omega];omega⟩
    · rintro ⟨x,rfl⟩
      have := A.bound x
      simp only [Primary,loc,Bool.false_eq_true,ite_false]
      split <;> omega
  auxiliary := by
    intro i
    constructor
    · rintro ⟨a,b,c⟩
      obtain ⟨x,h⟩ := A.cover (i/2-1) (by omega)
      exact ⟨x,by simp [loc,h];omega⟩
    · rintro ⟨x,rfl⟩
      have := A.bound x
      simp only [Auxiliary,loc,ite_true]
      omega
  erase := by simp [loc,A.start]
  first := by have := A.late;simp only [loc,ite_true];omega
  second := by have := A.last;simp only [loc,ite_true];omega

end Moving.Catalogue
