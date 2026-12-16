import EffectiveNat

/-!
Unbounded stage search, compiled down to the ordinary single-head
binary-input machine. A represented input need not exhaust all bit
strings; no behavior on invalid encodings is assumed.
-/
namespace StopOctal.Effective
open StopOctal.Listed StopOctal.Binary StopOctal.Assembler StopOctal.Steps

variable {X : Type}

def inputCtx (name : X → Bits) : Context X where
  size := 1
  holds x s := s 0=(name x).reverse
  stable h j hj v := by
    rw [set_other _ _ _ (by omega : 0≠j)]
    exact h

theorem input_value (name : X → Bits) : Computes (inputCtx name) name := by
  have h : Computes (inputCtx name) (fun x => (name x).reverse) :=
    projection 0 (by decide : 0<1) (fun _ _ h => h)
  exact h.reverse.eq (fun x => List.reverse_reverse _)

def stageCtx (name : X → Bits) := (inputCtx name).extend num 1

def memory (w : Bits) (n : Nat) := put (Stack.load 0 w) 1 (num n)

theorem memory_zero (w : Bits) : memory w 0=Stack.load 0 w := by
  exact restore (s:=Stack.load 0 w) (r:=1) (v:=num 0) rfl

theorem memory_succ (w : Bits) (n : Nat) :
    put (memory w n) 1 (true::memory w n 1)=memory w (n+1) := by
  simp [memory,num,List.replicate_succ]

theorem staged (name : X → Bits) (x : X) (n : Nat) :
    (stageCtx name).holds (x,n) (memory (name x) n) ∧ Fresh (memory (name x) n) 2 := by
  constructor
  · exact ⟨rfl,set_here _ _ _⟩
  · intro j hj
    simp [memory,Stack.load,put,show j≠0 by omega,show j≠1 by omega]

def tester (f : Nat → Bool) (n : Nat) : Option Nat :=
  if f n then none else some (n+1)

theorem search_iff (f : Nat → Bool) : Stops (tester f) 0 ↔ ∃ n, f n=true := by
  constructor
  · rintro ⟨n,h⟩
    induction n with
    | zero => cases h
    | succ n ih =>
      rw [iter] at h
      cases he : iter (tester f) 0 n with
      | none => exact ih he
      | some i =>
        rw [he] at h
        exact ⟨i,by simpa [tester] using h⟩
  · rintro ⟨n,h⟩
    suffices ∀ j k, n=j+k → Stops (tester f) j from this 0 n (by omega)
    intro j k hk
    induction k generalizing j with
    | zero =>
      have hj : n=j := by omega
      exact Stops.now (by simp [tester,← hj,h])
    | succ k ih =>
      cases he : f j with
      | true => exact Stops.now (by simp [tester,he])
      | false =>
        have ht : tester f j=some (j+1) := by simp [tester,he]
        exact (Jump.one ht).reach.stops_iff.mpr (ih (j+1) (by omega))

def searcher (B : Block) : Block where
  Label := Sum B.Label Bool
  first := .inl B.first
  cmd
    | .inl q => (B.cmd q).mapPC (link Sum.inl (some (.inr false)))
    | .inr false => .pop 2 none (some (.inr true)) none
    | .inr true => .push 1 true (some (.inl B.first))

def Ready (B : Block) (w : Bits) (f : Nat → Bool) :=
  ∀ n, B.Runs (memory w n) (put (memory w n) 2 (bit (f n)))

variable {B : Block} {w : Bits} {f : Nat → Bool}

theorem Ready.check (h : Ready B w f) (n : Nat) :
    Reach (Stack.step (searcher B).flow) ((searcher B).entry (memory w n))
      (some (.inr false),put (memory w n) 2 (bit (f n))) :=
  (h n).embed (searcher B) Sum.inl (some (.inr false)) (fun _ => rfl)

theorem Ready.success (h : Ready B w f) (n : Nat) (hn : f n=true) :
    Stops (Stack.step (searcher B).flow) ((searcher B).entry (memory w n)) := by
  apply (h.check n).stops_iff.mpr
  have k : Stack.step (searcher B).flow (some (.inr false),put (memory w n) 2 (bit (f n))) =
      some ((searcher B).exit (memory w n)) := by
    rw [hn]
    change Stack.act _ (.pop 2 none (some (Sum.inr true)) none) = _
    simp only [Stack.act,set_here,bit,↓reduceIte,overwrite]
    rw [restore (show memory w n 2=[] by rfl)]
    rfl
  exact (Jump.one k).reach.stops_iff.mpr (Stops.now rfl)

theorem Ready.again (h : Ready B w f) (n : Nat) (hn : f n=false) :
    Jump (Stack.step (searcher B).flow) ((searcher B).entry (memory w n))
      ((searcher B).entry (memory w (n+1))) := by
  apply (h.check n).jump
  have k : Stack.step (searcher B).flow (some (.inr false),put (memory w n) 2 (bit (f n))) =
      some (some (.inr true),memory w n) := by
    rw [hn]
    change Stack.act _ (.pop 2 none (some (Sum.inr true)) none) = _
    simp only [Stack.act,set_here,bit,Bool.false_eq_true,↓reduceIte,overwrite]
    rw [restore (show memory w n 2=[] by rfl)]
    rfl
  apply (Jump.one k).reach.jump
  apply Jump.one
  rw [← memory_succ]
  rfl

theorem Ready.correct (h : Ready B w f) :
    Stack.Accepts (searcher B).flow w ↔ ∃ n, f n=true := by
  rw [← search_iff]
  have he : Stack.initial (searcher B).flow w=(searcher B).entry (memory w 0) := by
    rw [memory_zero]
    rfl
  rw [Stack.Accepts,he]
  apply simulation (tester f) _ (fun n s => s=(searcher B).entry (memory w n))
  · rintro n _ rfl hn
    exact h.success _ (by simpa [tester] using hn)
  · rintro n k _ rfl hn
    cases ht : f n with
    | true => simp [tester,ht] at hn
    | false =>
      simp [tester,ht] at hn
      subst k
      exact ⟨_,h.again n ht,rfl⟩
  · rfl

/-- A single finite partial TM accepts precisely when some stage
succeeds, on every valid encoded input. -/
theorem search (name : X → Bits) (test : X → Nat → Bool)
    (ht : Boolean (stageCtx name) (fun p => test p.1 p.2)) :
    ∃ D : Binary.Program, ∀ x, Binary.Accepts D (name x) ↔ ∃ n, test x n=true := by
  obtain ⟨B,hB⟩ := ht 2 (by decide : 2≤2)
  refine ⟨Stack.assemble (searcher B).flow,?_⟩
  intro x
  have h : Ready B (name x) (test x) := by
    intro n
    have k := staged name x n
    exact hB (x,n) _ k.1 k.2
  exact (Stack.assembled _ _).trans h.correct

end StopOctal.Effective


