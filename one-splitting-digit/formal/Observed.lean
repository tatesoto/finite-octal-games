import ZipperCompose

/-!
The remaining generator obligation, expressed only in terms of
effective operations on finite lists and numbers. The source coding
may be any binary name of a machine; only its own valid descriptions
are needed for diagonalization.
-/
namespace StopOctal.Effective
open StopOctal.Tape

structure Family (X : Type) where
  q : X → Nat
  a : X → Nat
  M : ∀ x, Machine (q x) (a x)

def direction : Move → Nat
  | .left => 0
  | .stay => 1
  | .right => 2

structure Observed {X : Type} (C : Context X) (F : Family X) : Prop where
  q : Number C F.q
  a : Number C F.a
  start : Number C (fun x => (F.M x).start.val)
  blank : Number C (fun x => (F.M x).blank.val)
  report : ∀ {Y : Type} {D : Context Y} {p : Y → X}, Extends C D p →
    ∀ i : ∀ y, Fin (F.q (p y)), Number D (fun y => (i y).val) →
      Boolean D (fun y => (F.M (p y)).report (i y))
  transition : ∀ {Y : Type} {D : Context Y} {p : Y → X}, Extends C D p →
    ∀ (i : ∀ y, Fin (F.q (p y))) (j : ∀ y, Fin (F.a (p y))),
      Number D (fun y => (i y).val) → Number D (fun y => (j y).val) →
      Number D (fun y => ((F.M (p y)).transition (i y) (j y)).state.val) ∧
      Number D (fun y => ((F.M (p y)).transition (i y) (j y)).write.val) ∧
      Number D (fun y => direction ((F.M (p y)).transition (i y) (j y)).move)

def source (name : Binary.Program → Binary.Bits) : Family Binary.Program where
  q T := Partial.count T.q (T.input (name T)).length
  a T := T.a
  M T := Partial.compile T.control.spec (T.input (name T))

abbrev SourceOK (name : Binary.Program → Binary.Bits) :=
  Observed (inputCtx name) (source name)

variable {X Y Z : Type} {C : Context X} {D : Context Y} {E : Context Z}
variable {p : Y → X} {r : Z → Y} {F : Family X}

theorem Extends.refl (C : Context X) : Extends C C id :=
  ⟨Nat.le_refl _,fun h => h⟩

theorem Extends.trans (h : Extends C D p) (k : Extends D E r) :
    Extends C E (fun z => p (r z)) :=
  ⟨Nat.le_trans h.1 k.1,fun t => h.2 (k.2 t)⟩

def Family.pull (F : Family X) (p : Y → X) : Family Y where
  q y := F.q (p y)
  a y := F.a (p y)
  M y := F.M (p y)

theorem Observed.pull (h : Observed C F) (k : Extends C D p) :
    Observed D (F.pull p) where
  q := h.q.weaken k
  a := h.a.weaken k
  start := h.start.weaken k
  blank := h.blank.weaken k
  report e := h.report (k.trans e)
  transition e := h.transition (k.trans e)

end StopOctal.Effective


