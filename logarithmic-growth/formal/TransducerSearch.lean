import TransducerHead

/-! Total search on a computable predicate with a pointwise finite
least witness, using two fresh registers and restoring all scratch. -/
namespace StopOctal.Effective
open Listed Binary Assembler Steps

def counter (r : Nat) (B : Block) : Block where
  Label := Sum B.Label Bool
  first := .inl B.first
  cmd
    | .inl q => (B.cmd q).mapPC (link Sum.inl (some (.inr false)))
    | .inr false => .pop (r+1) none (some (.inr true)) none
    | .inr true => .push r true (some (.inl B.first))

variable {s : Memory} {r : Nat} {B : Block} {t : Nat → Bool}

def atStage (s : Memory) (r k : Nat) := put s r (num k)

def Pass (B : Block) (s : Memory) (r : Nat) (t : Nat → Bool) :=
  ∀ k, B.Runs (atStage s r k) (put (atStage s r k) (r+1) (bit (t k)))

theorem Pass.check (h : Pass B s r t) (k : Nat) :
    Reach (Stack.step (counter r B).flow) ((counter r B).entry (atStage s r k))
      (some (.inr false),put (atStage s r k) (r+1) (bit (t k))) :=
  (h k).embed (counter r B) Sum.inl (some (.inr false)) (fun _ => rfl)

theorem stage_clear (hs : Fresh s r) (k : Nat) : atStage s r k (r+1)=[] := by
  rw [atStage,set_other _ _ _ (by omega : r+1≠r)]
  exact hs _ (by omega)

theorem stage_inc (s : Memory) (r k : Nat) :
    put (atStage s r k) r (true::atStage s r k r)=atStage s r (k+1) := by
  simp [atStage,num,List.replicate_succ]

theorem Pass.done (h : Pass B s r t) (hs : Fresh s r) {k : Nat} (ht : t k=true) :
    (counter r B).Runs (atStage s r k) (atStage s r k) := by
  apply (h.check k).trans
  apply Jump.reach
  apply Jump.one
  rw [ht]
  change Stack.act _ (.pop (r+1) none (some (Sum.inr true)) none) = _
  simp only [Stack.act,set_here,bit,↓reduceIte,overwrite]
  rw [restore (stage_clear hs k)]
  rfl

theorem Pass.advance (h : Pass B s r t) (hs : Fresh s r) {k : Nat} (ht : t k=false) :
    Reach (Stack.step (counter r B).flow)
      ((counter r B).entry (atStage s r k)) ((counter r B).entry (atStage s r (k+1))) := by
  apply (h.check k).trans
  have hx : Stack.step (counter r B).flow
      (some (.inr false),put (atStage s r k) (r+1) (bit (t k))) =
      some (some (.inr true),atStage s r k) := by
    rw [ht]
    change Stack.act _ (.pop (r+1) none (some (Sum.inr true)) none) = _
    simp only [Stack.act,set_here,bit,Bool.false_eq_true,↓reduceIte,overwrite]
    rw [restore (stage_clear hs k)]
    rfl
  apply (Jump.one hx).reach.trans
  apply Jump.reach
  apply Jump.one
  rw [←stage_inc]
  rfl

theorem Pass.through (h : Pass B s r t) (hs : Fresh s r) {k : Nat}
    (ht : ∀ j, j<k → t j=false) :
    Reach (Stack.step (counter r B).flow)
      ((counter r B).entry s) ((counter r B).entry (atStage s r k)) := by
  induction k with
  | zero =>
    rw [atStage,restore (show s r=num 0 from hs.absent)]
    exact .refl _ _
  | succ k ih =>
    exact (ih fun j hj => ht j (by omega)).trans (h.advance hs (ht k (by omega)))

theorem least_total {X : Type} {C : Context X} (test : X → Nat → Bool) (time : X → Nat)
    (ready : ∀ r, C.size≤r → Boolean (C.extend num r) (fun p => test p.1 p.2))
    (hit : ∀ x, test x (time x)=true)
    (miss : ∀ x k, k<time x → test x k=false) :
    Number C time := by
  intro r hr
  obtain ⟨B,hB⟩ := ready r hr (r+1) (show max C.size (r+1)≤r+1 by omega)
  refine ⟨counter r B,?_⟩
  intro x s hx hs
  have h : Pass B s r (test x) := by
    intro k
    exact hB (x,k) _ ⟨C.stable hx hr _,set_here _ _ _⟩ (hs.after _)
  exact (h.through hs (miss x)).trans (h.done hs (hit x))

end StopOctal.Effective

