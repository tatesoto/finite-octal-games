import ReductionFive132
/-! A finite stage recognizer for satisfiability. Oracle calls are
computed from the game theorem; the stage predicate has no oracle input. -/
namespace Linear132.Arithmetic
set_option maxHeartbeats 4000000
set_option maxRecDepth 30000
namespace Form
open Term

variable {α : Type} {n : Nat}

def trial (B : Nat) : {α : Type} → Form α → (α → Nat) → Bool
  | _,.eq x y,e => decide (eval e x=eval e y)
  | _,.atom k a b c,e =>
    let j := eval e k
    decide (0<j ∧ (F j (eval e a) ^^^ F j (eval e b))=F j (eval e c))
  | _,.both f g,e => trial B f e && trial B g e
  | _,.ex f,e => (List.range (B+1)).any (fun u => trial B f (push e u))

theorem trial_sound (f : Form α) (e : α → Nat) (B : Nat) :
    trial B f e=true → f.holds e := by
  induction f with
  | eq x y => simp only [trial,holds,decide_eq_true_eq,imp_self]
  | atom k a b c => simp only [trial,holds,read,decide_eq_true_eq,imp_self]
  | both f g hf hg =>
    rw [trial,holds,Bool.and_eq_true]
    exact fun h => ⟨hf _ h.1,hg _ h.2⟩
  | ex f ih =>
    rw [trial,holds,List.any_eq_true]
    rintro ⟨u,_,w⟩
    exact ⟨u,ih _ w⟩

theorem trial_complete (f : Form α) (e : α → Nat) :
    f.holds e → ∃N, ∀B, N≤B → trial B f e=true := by
  induction f with
  | eq x y =>
    intro h
    rw [holds] at h
    exact ⟨0,fun B _ => by rw [trial]; exact decide_eq_true h⟩
  | atom k a b c =>
    intro h
    rw [holds,read] at h
    exact ⟨0,fun B _ => by rw [trial]; exact decide_eq_true h⟩
  | both f g hf hg =>
    rw [holds]
    intro h
    obtain ⟨m,a⟩ := hf _ h.1
    obtain ⟨n,b⟩ := hg _ h.2
    exact ⟨max m n,fun B hB => by
      rw [trial,Bool.and_eq_true]; exact ⟨a B (by omega),b B (by omega)⟩⟩
  | ex f ih =>
    rw [holds]
    rintro ⟨u,v⟩
    obtain ⟨n,a⟩ := ih _ v
    refine ⟨max u n,?_⟩
    intro B hB
    rw [trial,List.any_eq_true]
    exact ⟨u,List.mem_range.mpr (by omega),a B (by omega)⟩

def consVal (a : Nat) (e : Fin n → Nat) : Fin (n+1) → Nat :=
  Fin.cases a e

def tuples (B : Nat) : (n : Nat) → List (Fin n → Nat)
  | 0 => [Fin.elim0]
  | n+1 => (List.range (B+1)).flatMap (fun a =>
      (tuples B n).map (fun e => consVal a e))

theorem all_tuples (e : Fin n → Nat) :
    ∃N, ∀ B, N≤B → e∈tuples B n := by
  induction n with
  | zero =>
    have h : e=Fin.elim0 := by funext x; exact Fin.elim0 x
    exact ⟨0,fun _ _ => by rw [tuples,h]; exact .head _⟩
  | succ n ih =>
    let t := fun i : Fin n => e i.succ
    obtain ⟨m,a⟩ := ih t
    refine ⟨max m (e 0),?_⟩
    intro B hB
    rw [tuples,List.mem_flatMap]
    refine ⟨e 0,List.mem_range.mpr (by omega),List.mem_map.mpr ⟨t,a B (by omega),?_⟩⟩
    funext i
    cases i using Fin.cases with
    | zero => rfl
    | succ j => rfl

def stage (f : Form (Fin n)) (B : Nat) : Bool :=
  (tuples B n).any (fun e => trial B f e)

theorem recognized (f : Form (Fin n)) : (∃ e, f.holds e) ↔ ∃B, stage f B=true := by
  constructor
  · rintro ⟨e,h⟩
    obtain ⟨m,a⟩ := all_tuples e
    obtain ⟨u,b⟩ := trial_complete f e h
    refine ⟨max m u,?_⟩
    rw [stage,List.any_eq_true]
    exact ⟨e,a _ (Nat.le_max_left _ _),b _ (Nat.le_max_right _ _)⟩
  · rintro ⟨B,t⟩
    rw [stage,List.any_eq_true] at t
    obtain ⟨e,_,u⟩ := t
    exact ⟨e,trial_sound f e B u⟩

theorem search_translation (S : List (Poly (Fin n) × Poly (Fin n))) :
    (∃ e : Fin n → Nat, ∀ q∈S, Poly.value e q.1=Poly.value e q.2) ↔
    ∃B, stage (Poly.translate S) B=true :=
  (Poly.polynomial_reduction S).trans (recognized _)

end Form
end Linear132.Arithmetic
