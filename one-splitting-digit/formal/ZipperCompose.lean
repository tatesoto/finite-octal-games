import ZipperStep

/-! Composition with effective binary preprocessing. The accepted set
of any particular partial table can be pulled back through any stack-
realizable word transformation. It suffices that the transformation be
correct on the specified input domain. -/
namespace StopOctal.ZipTape
open Partial Effective

variable {q a : Nat} {X : Type} {C : Context X} {v : X → View q a}

def viewCode (v : View q a) :=
  pair (finNum v.state) (pair (chain finNum v.left) (chain finNum v.right))

structure Available (C : Context X) (v : X → View q a) : Prop where
  state : Computes C (fun x => finNum (v x).state)
  left : Many C finNum (fun x => (v x).left)
  right : Many C finNum (fun x => (v x).right)

theorem Available.code (h : Available C v) : Computes C (fun x => viewCode (v x)) :=
  h.state.pair (h.left.pair h.right)

theorem available (h : Computes C (fun x => viewCode (v x))) : Available C v := by
  unfold viewCode at h
  obtain ⟨h1,h2⟩ := pair_iff.mp h
  obtain ⟨h2,h3⟩ := pair_iff.mp h2
  exact ⟨h1,h2,h3⟩

theorem Available.read_left (h : Available C v) (P : Spec q a) :
    Computes C (fun x => finNum (read P (v x).left 0)) := by
  simp only [read_head]
  exact Many.headD h.left (g:=fun _ => P.blank) (constant _ _)

theorem Available.read_right (h : Available C v) (P : Spec q a) :
    Computes C (fun x => finNum (read P (v x).right 0)) := by
  simp only [read_head]
  exact Many.headD h.right (g:=fun _ => P.blank) (constant _ _)

theorem Available.exec (h : Available C v) (P : Spec q a) (d : Tape.Action q a) :
    Computes C (fun x => viewCode (ZipTape.exec P (v x) d)) := by
  have hv : Computes C (fun _ => finNum d.write) := constant _ _
  have hs : Computes C (fun _ => finNum d.state) := constant _ _
  have hl := h.left
  have hr := h.right
  cases hm : d.move with
  | stay =>
    simp only [ZipTape.exec,hm]
    exact hs.pair (hl.pair (Many.cons (g:=fun _ => d.write) (Many.tail hr) hv))
  | right =>
    simp only [ZipTape.exec,hm]
    exact hs.pair ((Many.cons (g:=fun _ => d.write) hl hv).pair (Many.tail hr))
  | left =>
    simp only [ZipTape.exec,hm]
    exact hs.pair ((Many.tail hl).pair
      (Many.cons (g:=fun x => read P (v x).left 0)
        (Many.cons (g:=fun _ => d.write) (Many.tail hr) hv) (h.read_left P)))

theorem Available.case_instruction (h : Available C v) (P : Spec q a)
    (g : Option (Tape.Action q a) → X → Binary.Bits)
    (hg : ∀ d, Computes C (g d)) :
    Computes C (fun x => g (query P (v x)) x) :=
  finite_cases (i:=fun x => (v x).state) h.state
    (fun i x => g (P.transition i (read P (v x).right 0)) x) (fun i =>
      finite_cases (i:=fun x => read P (v x).right 0) (h.read_right P)
        (fun j => g (P.transition i j)) (fun _ => hg _))

theorem Available.next (h : Available C v) (P : Spec q a) :
    Computes C (fun x => viewCode (advance P (v x))) := by
  apply h.case_instruction P (fun d x => viewCode (match d with
    | none => v x
    | some z => ZipTape.exec P (v x) z))
  intro d
  cases d with
  | none => exact h.code
  | some d => exact h.exec P d

theorem Available.halted (h : Available C v) (P : Spec q a) :
    Boolean C (fun x => (query P (v x)).isNone) :=
  h.case_instruction P (fun d _ => bit d.isNone) (fun _ => constant _ _)

theorem start {u : X → Binary.Bits} (h : Computes C u) (D : Binary.Program) :
    Available C (fun x => init D.control.spec (D.input (u x))) :=
  ⟨constant C (finNum D.control.spec.start),constant C (chain (finNum (n:=D.a)) []),bitMap h finNum (fun b => if b then D.high else D.low)⟩

theorem bounded {u : X → Binary.Bits} {f : X → Nat}
    (hu : Computes C u) (hf : Number C f) (D : Binary.Program) :
    Available C (fun x => atTime D.control.spec (D.input (u x)) (f x)) := by
  apply available
  exact iterate viewCode (s:=fun _ => advance D.control.spec)
    (z:=fun x => init D.control.spec (D.input (u x))) hf (start hu D).code
    (fun n _ => (available (v:=Prod.snd) (current C viewCode n)).next D.control.spec)

/-- Unconditional composition on any represented source domain.
No interpreter for Lean, external computability assertion, or Turing
universality postulate is used. -/
theorem preimage (name : X → Binary.Bits) {u : X → Binary.Bits}
    (h : Computes (inputCtx name) u) (T : Binary.Program) :
    ∃ D : Binary.Program, ∀ x, Binary.Accepts D (name x) ↔ Binary.Accepts T (u x) := by
  let test (x : X) (n : Nat) :=
    (query T.control.spec (atTime T.control.spec (T.input (u x)) n)).isNone
  have hk : Number (stageCtx name) Prod.snd := current _ _ _
  have hu : Computes (stageCtx name) (fun p => u p.1) := h.lift num 1
  have ht : Boolean (stageCtx name) (fun p => test p.1 p.2) :=
    (bounded hu hk T).halted _
  obtain ⟨D,hd⟩ := search name test ht
  exact ⟨D,fun x => (hd x).trans (halts T.control.spec (T.input (u x))).symm⟩

end StopOctal.ZipTape


