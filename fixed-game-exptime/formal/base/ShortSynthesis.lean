import XLogic

/-! Finite guarded systems of equations as a constructor for a single
threshold circuit. Parameters vary with the clock, not with the
choice of circuit. All languages are read only on positive integers. -/
namespace FixedOctal.Synthesis

abbrev Lang (P : Type) := P → Nat → Prop
variable {P : Type} {τ : P → Nat} {Γ Δ L : List (Lang P)} {A B F G : Lang P}

def plus (A B : Lang P) : Lang P :=
  fun p t => ∃ u v : Nat, 0<u ∧ 0<v ∧ u+v=t ∧ A p u ∧ B p v

def EqPos (F G : Lang P) := ∀ p t, 0<t → (F p t ↔ G p t)

inductive Step (τ : P → Nat) (prev all : Lang P → Prop) (F : Lang P) : Prop
  | unit (e : EqPos F (fun _ t => t=1))
  | threshold (e : EqPos F (fun p t => τ p≤t))
  | nor (A B : Lang P) (a : prev A) (b : prev B)
      (e : EqPos F (fun p t => ¬A p t ∧ ¬B p t))
  | sum (A B : Lang P) (a : all A) (b : all B) (e : EqPos F (plus A B))

def Good (τ : P → Nat) (Γ L : List (Lang P)) : Prop :=
  ∀ (i : Fin L.length), Step τ (fun F => F∈L.take i.val) (fun F => F∈L ∨ F∈Γ) (L.get i)

def Ready (τ : P → Nat) (Γ : List (Lang P)) (F : Lang P) : Prop :=
  ∃ L,Good τ Γ L ∧ F∈L

abbrev Built (τ : P → Nat) (F : Lang P) := Ready τ [] F

theorem Step.mono {X Y U V : Lang P → Prop} (s : Step τ X Y F)
    (u : ∀ a,X a → U a) (v : ∀ a,Y a → V a) : Step τ U V F := by
  cases s with
  | unit e => exact .unit e
  | threshold e => exact .threshold e
  | nor a b x y e => exact .nor a b (u a x) (u b y) e
  | sum a b x y e => exact .sum a b (v a x) (v b y) e

theorem Good.append {R : List (Lang P)} (l : Good τ Γ L) (r : Good τ Γ R) :
    Good τ Γ (L++R) := by
  intro i
  rw [List.get_eq_getElem]
  by_cases e : i.val<L.length
  · rw [List.getElem_append_left e,List.take_append_of_le_length (Nat.le_of_lt e)]
    apply (l ⟨i.val,e⟩).mono (fun _ h => h)
    exact fun _ h => h.imp_left (fun hx => List.mem_append.mpr (.inl hx))
  · have f := i.isLt
    simp only [List.length_append] at f
    rw [List.getElem_append_right (by omega),List.take_append]
    apply (r ⟨i.val-L.length,by omega⟩).mono
    · exact fun _ hx => List.mem_append.mpr (.inr hx)
    · exact fun _ h => h.imp_left (fun hx => List.mem_append.mpr (.inr hx))

theorem Good.last (l : Good τ Γ L)
    (s : Step τ (fun f => f∈L) (fun f => f∈L ∨ f∈Γ) F) : Good τ Γ (L++[F]) := by
  intro i
  rw [List.get_eq_getElem]
  by_cases e : i.val<L.length
  · rw [List.getElem_append_left e,List.take_append_of_le_length (Nat.le_of_lt e)]
    apply (l ⟨i.val,e⟩).mono (fun _ h => h)
    exact fun _ h => h.imp_left (fun hx => List.mem_append.mpr (.inl hx))
  · have f := i.isLt
    simp only [List.length_append,List.length_cons,List.length_nil] at f
    have ei : i.val=L.length := by omega
    rw [List.getElem_append_right (by omega),List.take_append_of_le_length (by omega)]
    simp only [ei,Nat.sub_self,List.getElem_cons_zero,List.take_length]
    apply s.mono (fun _ h => h)
    exact fun _ h => h.imp_left (fun hx => List.mem_append.mpr (.inl hx))

theorem Good.ready (l : Good τ Γ L)
    (s : Step τ (fun f => f∈L) (fun f => f∈L ∨ f∈Γ) F) : Ready τ Γ F :=
  ⟨L++[F],l.last s,List.mem_append.mpr (.inr (by simp))⟩

theorem Good.nil : Good τ Γ [] := fun i => Fin.elim0 i

theorem Ready.weaken (h : Ready τ Γ A) (d : Γ ⊆ Δ) : Ready τ Δ A := by
  obtain ⟨L,g,p⟩ := h
  exact ⟨L,fun i => (g i).mono (fun _ e => e) (fun _ e => e.imp_right (fun n => d n)),p⟩

theorem Good.tie (g : Good τ Γ L) (d : Γ ⊆ L) : Good τ [] L :=
  fun i => (g i).mono (fun _ e => e) (fun _ e => .inl (e.elim id (fun n => d n)))

theorem Good.collect (h : ∀ f∈Δ, Ready τ Γ f) : ∃ L, Good τ Γ L ∧ Δ ⊆ L := by
  induction Δ with
  | nil => exact ⟨[],Good.nil,fun _ e => e⟩
  | cons a d ih =>
    obtain ⟨X,gx,px⟩ := h a (by simp)
    obtain ⟨Y,gy,py⟩ := ih (fun f e => h f (.tail _ e))
    refine ⟨X++Y,gx.append gy,?_⟩
    intro z hz
    rcases List.mem_cons.mp hz with rfl|e
    · exact List.mem_append.mpr (.inl px)
    · exact List.mem_append.mpr (.inr (py e))

theorem tie (h : ∀ f∈Γ,Ready τ Γ f) : ∀ f∈Γ,Built τ f := by
  obtain ⟨L,g,d⟩ := Good.collect h
  exact fun _ e => ⟨L,g.tie d,d e⟩

namespace Ready

theorem unit : Ready τ Γ (fun _ t => t=1) :=
  Good.nil.ready (.unit (fun _ _ _ => Iff.rfl))

theorem threshold : Ready τ Γ (fun p t => τ p≤t) :=
  Good.nil.ready (.threshold (fun _ _ _ => Iff.rfl))

theorem nor (a : Ready τ Γ A) (b : Ready τ Γ B) :
    Ready τ Γ (fun p t => ¬A p t ∧ ¬B p t) := by
  obtain ⟨X,gx,px⟩ := a
  obtain ⟨Y,gy,py⟩ := b
  exact (gx.append gy).ready (.nor A B (List.mem_append.mpr (.inl px))
    (List.mem_append.mpr (.inr py)) (fun _ _ _ => Iff.rfl))

theorem not (a : Ready τ Γ A) : Ready τ Γ (fun p t => ¬A p t) := by
  obtain ⟨X,gx,px⟩ := a
  exact gx.ready (.nor A A px px (fun _ _ _ => by simp))

theorem congr (a : Ready τ Γ A) (e : ∀ p t,0<t → (A p t ↔ B p t)) :
    Ready τ Γ B := by
  obtain ⟨X,gx,px⟩ := a.not
  exact gx.ready (.nor _ _ px px (fun p t h => by simp [e p t h]))

theorem and (a : Ready τ Γ A) (b : Ready τ Γ B) :
    Ready τ Γ (fun p t => A p t ∧ B p t) :=
  (a.not.nor b.not).congr (fun _ _ _ => by simp)

theorem or (a : Ready τ Γ A) (b : Ready τ Γ B) :
    Ready τ Γ (fun p t => A p t ∨ B p t) :=
  (a.nor b).not.congr (fun _ _ _ => by simp [Classical.or_iff_not_imp_left])

theorem diff (a : Ready τ Γ A) (b : Ready τ Γ B) :
    Ready τ Γ (fun p t => A p t ∧ ¬B p t) := a.and b.not

theorem bot : Ready τ Γ (fun _ _ => False) :=
  (unit.diff unit).congr (fun _ _ _ => by simp)

theorem top : Ready τ Γ (fun _ _ => True) :=
  bot.not.congr (fun _ _ _ => by simp)

theorem source (a : A∈Γ ∨ Ready τ Γ A) :
    ∃ L,Good τ Γ L ∧ (A∈L ∨ A∈Γ) := by
  rcases a with h|⟨L,g,p⟩
  · exact ⟨[],Good.nil,.inr h⟩
  · exact ⟨L,g,.inl p⟩

theorem add (a : A∈Γ ∨ Ready τ Γ A) (b : B∈Γ ∨ Ready τ Γ B) :
    Ready τ Γ (Synthesis.plus A B) := by
  obtain ⟨X,gx,px⟩ := source a
  obtain ⟨Y,gy,py⟩ := source b
  exact (gx.append gy).ready (.sum A B (px.imp_left (fun h => List.mem_append.mpr (.inl h)))
    (py.imp_left (fun h => List.mem_append.mpr (.inr h))) (fun _ _ _ => Iff.rfl))

theorem plus (a : Ready τ Γ A) (b : Ready τ Γ B) :
    Ready τ Γ (Synthesis.plus A B) := add (.inr a) (.inr b)

theorem single (n : Nat) : Ready τ Γ (fun _ t => t=n) := by
  induction n with
  | zero => exact bot.congr (fun _ t h => by simp [Nat.ne_of_gt h])
  | succ n ih =>
    by_cases e : n=0
    · subst n
      exact unit
    apply (ih.plus unit).congr
    intro p t _
    constructor
    · rintro ⟨u,v,_,_,h,rfl,rfl⟩
      exact h.symm
    · intro h
      exact ⟨n,1,by omega,by omega,h.symm,rfl,rfl⟩

theorem time (ht : ∀ p,0<τ p) : Ready τ Γ (fun p t => t=τ p) := by
  refine (threshold.diff (threshold.plus unit)).congr ?_
  intro p t _
  constructor
  · rintro ⟨e,n⟩
    by_cases h : t=τ p
    · exact h
    · exact False.elim (n ⟨t-1,1,by have := ht p;omega,by omega,by omega,by omega,rfl⟩)
  · intro h
    refine ⟨by omega,?_⟩
    rintro ⟨u,v,r,s,k,m,n⟩
    omega

end Ready

theorem tieWith (h : ∀ f∈Δ,Ready τ (Δ++Γ) f) : ∀ f∈Δ,Ready τ Γ f := by
  obtain ⟨L,g,d⟩ := Good.collect h
  have q : Good τ Γ L := by
    intro i
    apply (g i).mono (fun _ e => e)
    intro a e
    rcases e with m|m
    · exact .inl m
    · rcases List.mem_append.mp m with v|v
      · exact .inl (d v)
      · exact .inr v
  exact fun _ e => ⟨L,q,d e⟩

theorem loop (h : Ready τ (A::Γ) A) : Ready τ Γ A :=
  tieWith (Δ:=[A]) (Γ:=Γ) (fun f e => by
    obtain rfl := List.mem_singleton.mp e
    exact h) A (by simp)

theorem Built.lift (h : Built τ F) : Ready τ Γ F :=
  h.weaken (List.nil_subset Γ)

theorem Ready.any {I : Type} (l : List I) {f : I → Lang P}
    (h : ∀ i∈l,Ready τ Γ (f i)) :
    Ready τ Γ (fun p t => ∃ i∈l, f i p t) := by
  induction l with
  | nil => exact Ready.bot.congr (fun _ _ _ => by simp)
  | cons a l ih =>
    exact ((h a (by simp)).or (ih (fun i e => h i (.tail _ e)))).congr
      (fun _ _ _ => by simp)

theorem Ready.all {I : Type} (l : List I) {f : I → Lang P}
    (h : ∀ i∈l,Ready τ Γ (f i)) :
    Ready τ Γ (fun p t => ∀ i∈l, f i p t) := by
  induction l with
  | nil => exact Ready.top.congr (fun _ _ _ => by simp)
  | cons a l ih =>
    exact ((h a (by simp)).and (ih (fun i e => h i (.tail _ e)))).congr
      (fun _ _ _ => by simp)

end FixedOctal.Synthesis

