import XFiniteDFA

namespace FixedOctal.FiniteRead
open Bits

theorem snocInduction {A : Type} {P : List A→Prop} (x : List A)
    (nil : P []) (append_singleton : ∀ l x, P l → P (l++[x])) : P x := by
  have h (l : List A) : P l.reverse := by
    induction l with
    | nil => exact nil
    | cons x l ih => rw [List.reverse_cons]; exact append_singleton l.reverse x ih
  simpa using h x.reverse

abbrev option (c : Carrier) : Carrier where
  q := Option c.q
  all := none::c.all.map some
  cover x := by cases x <;> simp [c.cover]

def words : Nat → List Word
  | 0 => [[]]
  | n+1 => [] :: (words n).flatMap fun x => [false::x,true::x]

theorem words_cover (n : Nat) {x : Word} (h : x.length≤n) : x∈words n := by
  induction n generalizing x with
  | zero => have : x=[] := List.length_eq_zero_iff.mp (by omega);subst x;decide
  | succ n ih =>
    cases x with
    | nil => simp [words]
    | cons b x =>
      refine .tail _ (List.mem_flatMap.mpr ⟨x,ih (by simp at h;omega),?_⟩)
      cases b <;> simp

abbrev small (k : Nat) : Carrier where
  q := {x : Word // x.length<k}
  all := (words k).filterMap fun x => if h : x.length<k then some ⟨x,h⟩ else none
  cover x := List.mem_filterMap.mpr ⟨x.val,words_cover _ (Nat.le_of_lt x.property),by simp [x.property]⟩

abbrev fincar (k : Nat) : Carrier where
  q := Fin k
  all := List.finRange k
  cover := List.mem_finRange

abbrev union (a b : Carrier) : Carrier where
  q := a.q ⊕ b.q
  all := a.all.map Sum.inl ++ b.all.map Sum.inr
  cover x := by cases x <;> simp [a.cover,b.cover]

def prefixStep (A : DFA) (u : Word) :
    Option (Fin u.length ⊕ A.q) → Bool → Option (Fin u.length ⊕ A.q)
  | none,_ => none
  | some (.inr x),b => some (.inr (A.step x b))
  | some (.inl j),b =>
    if b=u[j.val] then
      if h : j.val+1<u.length then some (.inl ⟨j.val+1,h⟩) else some (.inr A.start)
    else none

abbrev prefixDFA (A : DFA) (u : Word) : DFA where
  toCarrier := option (union (fincar u.length) A.toCarrier)
  start := if h : 0<u.length then some (.inl ⟨0,h⟩) else some (.inr A.start)
  step := prefixStep A u
  yes q := match q with | some (.inr s) => A.yes s | _ => False

theorem pref_read {A : DFA} {u : Word} (q : A.q) (x : Word) :
    walk (prefixDFA A u) (some (.inr q)) x=some (.inr (walk A q x)) := by
  induction x generalizing q with
  | nil => rfl
  | cons b x ih => exact ih (A.step q b)

theorem pref_dead {A : DFA} {u : Word} (x : Word) :
    walk (prefixDFA A u) none x=none := by
  induction x with
  | nil => rfl
  | cons b x ih => exact ih

theorem pref_at {A : DFA} {u : Word} (j : Fin u.length) (x : Word) :
    (prefixDFA A u).yes (walk (prefixDFA A u) (some (.inl j)) x) ↔
      ∃ y,x=u.drop j.val++y ∧ accepts A y := by
  induction x generalizing j with
  | nil =>
    have ne : u.drop j.val ≠ [] := by
      intro h
      have z := congrArg List.length h
      simp [List.length_drop] at z
      omega
    change False ↔ ∃ y, []=u.drop j.val++y ∧ accepts A y
    simp [ne]
  | cons b x ih =>
    have e := List.drop_eq_getElem_cons (l:=u) j.isLt
    change (prefixDFA A u).yes
      (walk (prefixDFA A u) (prefixStep A u (some (.inl j)) b) x) ↔ _
    rw [e]
    by_cases g : b=u[j.val]
    · rw [prefixStep,ite_eq_left g]
      by_cases h : j.val+1<u.length
      · rw [dite_eq_left h,ih ⟨j.val+1,h⟩]
        simp only [List.cons_append,List.cons.injEq,g,true_and]
      · rw [dite_eq_right h,pref_read]
        have k : u.drop (j.val+1)=[] := List.drop_of_length_le (by omega)
        simp [k,g,accepts]
    · rw [prefixStep,ite_eq_right g,pref_dead]
      change False ↔ _
      constructor
      · exact False.elim
      · rintro ⟨y,hy,_⟩
        rw [List.cons_append] at hy
        exact g (List.cons.inj hy).1

theorem prefix_closed {L : Word→Prop} (r : Regular L) (u : Word) :
    Regular (fun w => ∃ x,w=u++x ∧ L x) := by
  obtain ⟨A,h⟩ := r
  refine ⟨prefixDFA A u,fun w => ?_⟩
  by_cases p : 0<u.length
  · change (prefixDFA A u).yes (walk (prefixDFA A u)
      (if h : 0<u.length then some (.inl ⟨0,h⟩) else some (.inr A.start)) w) ↔ _
    rw [dite_eq_left p,pref_at ⟨0,p⟩,List.drop_zero]
    simp [h]
  · change (prefixDFA A u).yes (walk (prefixDFA A u)
      (if h : 0<u.length then some (.inl ⟨0,h⟩) else some (.inr A.start)) w) ↔ _
    rw [dite_eq_right p,pref_read]
    have e : u=[] := List.length_eq_zero_iff.mp (by omega)
    change accepts A w ↔ _
    simp [h,e]

end FixedOctal.FiniteRead
