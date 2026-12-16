import Std

/-!
Small witnesses for the one-split octal address table.
Each ordinary role contributes either no independent index or one of
X(i),Y(i), with coefficient +1.  Fixed indices (including the final
primary, reserves and master) belong to the static term.
-/
namespace Octal.Binary.Short

structure Row (D P A : Type) where
  tag : D
  primary : Option (P × Bool)
  auxiliary : Option (A × Bool)
deriving Repr, DecidableEq

variable {D P A B S T X Y : Type}

def rekey (f : P → S) (slot : Option (P × Bool)) : Option (S × Bool) :=
  slot.map fun p => (f p.1, p.2)

def rename (f : P → S) (g : A → T) (r : Row D P A) : Row D S T :=
  ⟨r.tag, rekey f r.primary, rekey g r.auxiliary⟩

def score (s : Option (P × Bool)) (v : P → Bool → Int) : Int :=
  match s with
  | none => 0
  | some (p,b) => v p b

def total (slot : X → Option (P × Bool)) (L : List X) (v : P → Bool → Int) : Int :=
  (L.map fun x => score (slot x) v).sum

/-- Equality of static and both movable components. The offset is an
arbitrary vector, e.g. a multiple of the primitive splitting address. -/
def EqualForm (core : D → B → Int) (offset : B → Int) (L R : List (Row D P A)) : Prop :=
  (∀ b, (L.map fun x => core x.tag b).sum =
        (R.map fun x => core x.tag b).sum + offset b) ∧
  (∀ v, total Row.primary L v = total Row.primary R v) ∧
  (∀ v, total Row.auxiliary L v = total Row.auxiliary R v)

def keys (slot : X → Option (P × Bool)) (L : List X) : List P :=
  L.filterMap fun x => (slot x).map Prod.fst

private theorem count_basis [DecidableEq P] (slot : X → Option (P × Bool))
    (L : List X) (p : P) :
    total slot L (fun x _ => if x=p then 1 else 0) = ((keys slot L).count p : Int) := by
  induction L with
  | nil => simp [total,keys]
  | cons x xs ih =>
    unfold total keys at *
    simp only [List.map_cons,List.sum_cons,ih]
    cases h : slot x with
    | none => simp [h,score]
    | some s =>
      rcases s with ⟨q,b⟩
      by_cases e : q=p <;> simp [h,score,e] <;> omega

private theorem same_keys (slot : X → Option (P × Bool)) {L R : List X}
    (h : ∀ v, total slot L v = total slot R v) (p : P) :
    p ∈ keys slot L ↔ p ∈ keys slot R := by
  classical
  have e := h (fun x _ => if x=p then 1 else 0)
  rw [count_basis, count_basis] at e
  rw [← List.count_pos_iff, ← List.count_pos_iff]
  omega

private theorem small_keys [Inhabited P] {l : List P} (h : l.length ≤ 2) :
    ∃ f : P → Bool, ∃ F : Bool → P, ∀ p ∈ l, F (f p) = p := by
  classical
  cases l with
  | nil => exact ⟨fun _ => false,fun _ => default,by simp⟩
  | cons x xs =>
    cases xs with
    | nil => exact ⟨fun _ => false,fun _ => x,by simp⟩
    | cons y ys =>
      have hys : ys = [] := by
        simp at h
        exact h
      subst ys
      refine ⟨fun p => decide (p ≠ x), fun b => if b then y else x, ?_⟩
      intro p hp
      simp at hp
      rcases hp with hp|hp
      · subst p; simp
      · subst p; by_cases e : y=x <;> simp [e]

private theorem shared_names [Inhabited P] (slot : X → Option (P × Bool)) {L R : List X}
    (h : ∀ v, total slot L v = total slot R v) (bound : L.length + R.length ≤ 4) :
    ∃ f : P → Bool, ∃ F : Bool → P, ∀ p ∈ keys slot (L++R), F (f p) = p := by
  have kl : (keys slot L).length ≤ L.length := List.length_filterMap_le _ _
  have kr : (keys slot R).length ≤ R.length := List.length_filterMap_le _ _
  have hh (p : P) : p ∈ keys slot L ↔ p ∈ keys slot R := same_keys slot h p
  have he : keys slot (L++R) = keys slot L ++ keys slot R := by simp [keys]
  rw [he]
  by_cases hL : L.length ≤ 2
  · obtain ⟨f,F,hf⟩ := small_keys (l:=keys slot L) (by omega)
    refine ⟨f,F,fun p hp => hf p ?_⟩
    exact (List.mem_append.mp hp).elim id (hh p).mpr
  · obtain ⟨f,F,hf⟩ := small_keys (l:=keys slot R) (by omega)
    refine ⟨f,F,fun p hp => hf p ?_⟩
    exact (List.mem_append.mp hp).elim (hh p).mp id


private theorem undo_slot {L : List X} (slot : X → Option (P × Bool)) {f : P → S} {F : S → P}
    (h : ∀ p ∈ keys slot L, F (f p) = p) {x : X} (hx : x ∈ L) :
    rekey F (rekey f (slot x)) = slot x := by
  cases e : slot x with
  | none => rfl
  | some a =>
    rcases a with ⟨p,b⟩
    have hp : p ∈ keys slot L := List.mem_filterMap.mpr ⟨x,hx,by simp [e]⟩
    simp [rekey,h p hp]

theorem rename_undo {L : List (Row D P A)}
    {f : P → S} {F : S → P} {g : A → T} {G : T → A}
    (h : ∀ p ∈ keys Row.primary L, F (f p) = p)
    (k : ∀ a ∈ keys Row.auxiliary L, G (g a) = a) :
    (L.map (rename f g)).map (rename F G) = L := by
  rw [List.map_map]
  conv => rhs; rw [← List.map_id L]
  apply List.map_congr_left
  intro x hx
  simp [rename, undo_slot _ h hx, undo_slot _ k hx]

private theorem total_map (f : P → S) (r : X → Y)
    (s : X → Option (P × Bool)) (t : Y → Option (S × Bool)) (h : ∀ x, t (r x) = rekey f (s x))
    (L : List X) (v : S → Bool → Int) :
    total t (L.map r) v = total s L (v ∘ f) := by
  unfold total
  rw [List.map_map]
  congr 1
  apply List.map_congr_left
  intro x _
  simp only [Function.comp_apply,h]
  cases s x <;> rfl

theorem EqualForm.map {L R : List (Row D P A)} {core : D → B → Int} {offset : B → Int}
    (h : EqualForm core offset L R) (f : P → S) (g : A → T) :
    EqualForm core offset (L.map (rename f g)) (R.map (rename f g)) := by
  refine ⟨?_,?_,?_⟩
  · intro b
    simpa [List.map_map,Function.comp_def,rename] using h.1 b
  · intro v
    rw [total_map f (rename f g) Row.primary Row.primary (fun _ => rfl),
        total_map f (rename f g) Row.primary Row.primary (fun _ => rfl)]
    exact h.2.1 _
  · intro v
    rw [total_map g (rename f g) Row.auxiliary Row.auxiliary (fun _ => rfl),
        total_map g (rename f g) Row.auxiliary Row.auxiliary (fun _ => rfl)]
    exact h.2.2 _

structure Local (L R : List (Row D P A)) where
  f : P → Bool
  g : A → Bool
  F : Bool → P
  G : Bool → A
  undoL : (L.map (rename f g)).map (rename F G) = L
  undoR : (R.map (rename f g)).map (rename F G) = R

variable [Inhabited P] [Inhabited A]

omit [Inhabited P] [Inhabited A] in
private theorem from_keys {L R : List (Row D P A)}
    (h : ∃ f : P → Bool, ∃ F : Bool → P, ∀ p ∈ keys Row.primary (L++R), F (f p) = p)
    (k : ∃ g : A → Bool, ∃ G : Bool → A, ∀ a ∈ keys Row.auxiliary (L++R), G (g a) = a) :
    Nonempty (Local L R) := by
  obtain ⟨f,F,hf⟩ := h
  obtain ⟨g,G,hg⟩ := k
  simp only [keys,List.filterMap_append,List.mem_append] at hf hg
  exact ⟨⟨f,g,F,G,
    rename_undo (fun p hp => hf p (.inl hp)) (fun a ha => hg a (.inl ha)),
    rename_undo (fun p hp => hf p (.inr hp)) (fun a ha => hg a (.inr ha))⟩⟩

/-- A single local demand, possibly without any equality assumption. -/
theorem two (L R : List (Row D P A)) (bound : L.length + R.length ≤ 2) :
    Nonempty (Local L R) := by
  apply from_keys
  · apply small_keys; unfold keys
    exact Nat.le_trans (List.length_filterMap_le _ _) (by simpa using bound)
  · apply small_keys; unfold keys
    exact Nat.le_trans (List.length_filterMap_le _ _) (by simpa using bound)

/-- A collision involving at most four address marks is already a
collision on two anonymous indices of each role, retaining a decoding. -/
theorem four {L R : List (Row D P A)} {core : D → B → Int} {offset : B → Int}
    (h : EqualForm core offset L R) (bound : L.length + R.length ≤ 4) :
    Nonempty (Local L R) :=
  from_keys (shared_names _ h.2.1 bound) (shared_names _ h.2.2 bound)


/-- Small-universe transfer for any request respecting lossless renaming.
The small checker only has to consider actual equalities. -/
theorem check_four {core : D → B → Int} {offset : B → Int}
    (small : List (Row D Bool Bool) → List (Row D Bool Bool) → Prop)
    (large : List (Row D P A) → List (Row D P A) → Prop)
    (known : ∀ l r, l.length + r.length ≤ 4 → EqualForm core offset l r → small l r)
    (back : ∀ l r (s : Local l r),
      small (l.map (rename s.f s.g)) (r.map (rename s.f s.g)) → large l r)
    (L R : List (Row D P A)) (bound : L.length + R.length ≤ 4)
    (hit : EqualForm core offset L R) : large L R := by
  obtain ⟨s⟩ := four hit bound
  exact back L R s (known _ _ (by simpa using bound) (hit.map s.f s.g))

omit [Inhabited P] [Inhabited A] in
/-- Equality of a fixed expression is reflected, not only preserved. -/
theorem Local.iff_form {L R : List (Row D P A)} (s : Local L R)
    (core : D → B → Int) (offset : B → Int) :
    EqualForm core offset (L.map (rename s.f s.g)) (R.map (rename s.f s.g))
      ↔ EqualForm core offset L R := by
  constructor
  · intro h
    have h' := h.map s.F s.G
    rw [s.undoL,s.undoR] at h'
    exact h'
  · exact fun h => h.map s.f s.g

end Octal.Binary.Short

