import PartialCode

/-!
Deterministic macrostep simulation. Exact iteration is executable,
while all simulation results quantify over the whole unbounded run.
-/
namespace StopOctal.Steps

variable {α β : Type} {f : α → Option α} {g : β → Option β}
variable {x y z : α} {n m : Nat}

def iter (f : α → Option α) (x : α) : Nat → Option α
  | 0 => some x
  | n+1 => (iter f x n).bind f

def Stops (f : α → Option α) (x : α) : Prop := ∃ n, iter f x n=none

def Reach (f : α → Option α) (x y : α) : Prop := ∃ n, iter f x n=some y

def Jump (f : α → Option α) (x y : α) : Prop := ∃ n, 0<n ∧ iter f x n=some y

theorem iter_add (f : α → Option α) (x : α) (n m : Nat) :
    iter f x (n+m)=(iter f x n).bind (fun y => iter f y m) := by
  induction m with
  | zero => simp [iter]
  | succ m ih =>
    rw [← Nat.add_assoc,iter,ih]
    cases iter f x n <;> simp [iter]

theorem iter_prefix (h : iter f x n=some y) (m : Nat) : iter f x (n+m)=iter f y m := by
  rw [iter_add,h]
  rfl

theorem suffix (h : iter f x n=some y) (ht : iter f x m=none) :
    n<m ∧ iter f y (m-n)=none := by
  have hn : n<m := by
    apply Nat.lt_of_not_ge
    intro hm
    obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le hm
    rw [hk,iter_add,ht] at h
    cases h
  rw [← iter_prefix h,Nat.add_sub_of_le (Nat.le_of_lt hn),ht]
  exact ⟨hn,rfl⟩

theorem Reach.refl (f : α → Option α) (x : α) : Reach f x x := ⟨0,rfl⟩

theorem Jump.one (h : f x=some y) : Jump f x y := ⟨1,by decide,h⟩

theorem Jump.reach (h : Jump f x y) : Reach f x y := h.elim fun n hn => ⟨n,hn.2⟩

theorem Reach.trans (h : Reach f x y) (k : Reach f y z) : Reach f x z := by
  obtain ⟨n,hn⟩ := h
  obtain ⟨m,hm⟩ := k
  exact ⟨n+m,(iter_prefix hn m).trans hm⟩

theorem Reach.jump (h : Reach f x y) (k : Jump f y z) : Jump f x z := by
  obtain ⟨n,hn⟩ := h
  obtain ⟨m,hp,hm⟩ := k
  exact ⟨n+m,by omega,(iter_prefix hn m).trans hm⟩

theorem Jump.trans (h : Jump f x y) (k : Reach f y z) : Jump f x z := by
  obtain ⟨n,hp,hn⟩ := h
  obtain ⟨m,hm⟩ := k
  exact ⟨n+m,by omega,(iter_prefix hn m).trans hm⟩

theorem Reach.stops_iff (h : Reach f x y) : Stops f x ↔ Stops f y := by
  obtain ⟨n,hn⟩ := h
  constructor
  · rintro ⟨m,hm⟩
    exact ⟨m-n,(suffix hn hm).2⟩
  · rintro ⟨m,hm⟩
    exact ⟨n+m,(iter_prefix hn m).trans hm⟩

theorem Stops.now (h : f x=none) : Stops f x := ⟨1,h⟩

/-- A macrostep is implemented by at least one machine step. The
strictly positive cost matters for reflection of termination. -/
theorem simulation (f : α → Option α) (g : β → Option β) (R : α → β → Prop)
    (terminal : ∀ x s, R x s → f x=none → Stops g s)
    (advance : ∀ x y s, R x s → f x=some y → ∃ t, Jump g s t ∧ R y t)
    (x : α) (s : β) (hs : R x s) :
    Stops g s ↔ Stops f x := by
  constructor
  · rintro ⟨m,hm⟩
    induction m using Nat.strongRecOn generalizing x s with
    | ind m ih =>
      cases he : f x with
      | none => exact Stops.now he
      | some y =>
        obtain ⟨t,⟨n,hn,hk⟩,hr⟩ := advance x y s hs he
        obtain ⟨hc,hf⟩ := suffix hk hm
        exact ((Jump.one he).reach.stops_iff).mpr (ih (m-n) (by omega) y t hr hf)
  · rintro ⟨n,hn⟩
    induction n using Nat.strongRecOn generalizing x s with
    | ind n ih =>
      cases he : f x with
      | none => exact terminal x s hs he
      | some y =>
        obtain ⟨t,hk,hr⟩ := advance x y s hs he
        obtain ⟨hc,hf⟩ := suffix (show iter f x 1=some y from he) hn
        exact hk.reach.stops_iff.mpr (ih (n-1) (by omega) y t hr hf)

open StopOctal.Partial

theorem partial_iter {q a : Nat} (P : Spec q a) (u : List (Fin a)) (n : Nat) :
    Partial.run P u n = iter (tick P) (Partial.initial P u) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Partial.run,iter,ih]

theorem partial_halts {q a : Nat} (P : Spec q a) (u : List (Fin a)) :
    Halts P u ↔ Stops (tick P) (Partial.initial P u) := by
  unfold Stops
  simp only [halts_iff,partial_iter]

end StopOctal.Steps


