import StackMemory

/-!
Relative realizability. A context specifies the live source registers;
all sufficiently high registers may be used for scratch, provided they
start and end empty. A computation places its result in one fresh
register, preserving all lower registers and clearing every temporary.
-/
namespace StopOctal.Effective
open StopOctal.Listed StopOctal.Binary StopOctal.Assembler

structure Context (X : Type) where
  size : Nat
  holds : X → Memory → Prop
  stable : ∀ {x s}, holds x s → ∀ {j}, size≤j → ∀ v, holds x (put s j v)

variable {X Y : Type} {C : Context X} {D : Context Y}

def Extends (C : Context X) (D : Context Y) (p : Y → X) :=
  C.size≤D.size ∧ ∀ {y s}, D.holds y s → C.holds (p y) s

def Fresh (s : Memory) (n : Nat) := ∀ j, n≤j → s j=[]

def Computes (C : Context X) (f : X → Bits) : Prop :=
  ∀ n, C.size≤n → ∃ B : Block, ∀ x s, C.holds x s → Fresh s n →
    B.Runs s (put s n (f x))

variable {f g : X → Bits} {n j : Nat} {s : Memory}

theorem Fresh.absent (h : Fresh s n) : s n=[] := h n (Nat.le_refl _)

theorem Fresh.above (h : Fresh s n) (hj : n≤j) : Fresh s j :=
  fun _ hk => h _ (Nat.le_trans hj hk)

theorem Fresh.after (h : Fresh s n) (v : Bits) : Fresh (put s n v) (n+1) := by
  intro j hj
  rw [set_other _ _ _ (by omega : j≠n)]
  exact h j (by omega)

theorem Fresh.below (h : Fresh s n) (hj : j<n) (v : Bits) : Fresh (put s j v) n := by
  intro k hk
  rw [set_other _ _ _ (by omega : k≠j)]
  exact h k hk

theorem Computes.weaken (h : Computes C f) {p : Y → X} (e : Extends C D p) :
    Computes D (fun y => f (p y)) := by
  intro n hn
  obtain ⟨B,hB⟩ := h n (Nat.le_trans e.1 hn)
  exact ⟨B,fun _ _ hy hs => hB _ _ (e.2 hy) hs⟩

theorem Computes.eq (h : Computes C f) (e : ∀ x, f x=g x) : Computes C g :=
  (funext e : f=g) ▸ h

theorem projection (j : Nat) (hj : j<C.size)
    (he : ∀ x s, C.holds x s → s j=f x) : Computes C f := by
  intro n hn
  refine ⟨copy j n (n+1),?_⟩
  intro x s hx hs
  rw [← he x s hx]
  exact copy_run (by omega) (by omega) (by omega) hs.absent (hs _ (by omega))

theorem empty (C : Context X) : Computes C (fun _ => []) := by
  intro n _
  exact ⟨skip,fun _ s _ hs => (skip_run s).target (restore hs.absent).symm⟩

theorem Computes.cons (h : Computes C f) (b : Bool) :
    Computes C (fun x => b :: f x) := by
  intro n hn
  obtain ⟨B,hB⟩ := h n hn
  refine ⟨Assembler.seq B (push n b),?_⟩
  intro x s hx hs
  apply ((hB x s hx hs).seq (Assembler.push_run n b _)).target
  simp

theorem constant (C : Context X) (u : Bits) : Computes C (fun _ => u) := by
  induction u with
  | nil => exact empty C
  | cons b u ih => exact ih.cons b

theorem Computes.tail (h : Computes C f) : Computes C (fun x => (f x).tail) := by
  intro n hn
  obtain ⟨B,hB⟩ := h n hn
  refine ⟨Assembler.seq B (branch n skip skip skip),?_⟩
  intro x s hx hs
  apply (hB x s hx hs).seq
  dsimp only
  cases f x with
  | nil => exact branch_empty (set_here _ _ _) (skip_run _) _ _
  | cons b xs =>
    apply branch_bit (set_here _ _ _) _ skip
    simp [skip_run]

/-- A three-way case split consumes the test word and clears its
register before executing the selected computation. -/
def choose (w x y z : Bits) :=
  match w with
  | [] => x
  | false::_ => y
  | true::_ => z

theorem Computes.choose {u v w : X → Bits} (h : Computes C f)
    (hu : Computes C u) (hv : Computes C v) (hw : Computes C w) :
    Computes C (fun x => Effective.choose (f x) (u x) (v x) (w x)) := by
  intro n hn
  obtain ⟨B,hB⟩ := h n hn
  obtain ⟨E,hE⟩ := hu n hn
  obtain ⟨Z,hZ⟩ := hv n hn
  obtain ⟨O,hO⟩ := hw n hn
  refine ⟨Assembler.seq B (branch n E (Assembler.seq (clear n) Z)
    (Assembler.seq (clear n) O)),?_⟩
  intro x s hx hs
  apply (hB x s hx hs).seq
  dsimp only
  cases f x with
  | nil =>
    apply branch_empty (set_here _ _ _) _ _ _
    rw [restore hs.absent]
    exact hE x s hx hs
  | cons b xs =>
    apply branch_bit (set_here _ _ _) _ E
    rw [overwrite]
    cases b
    · apply (clear_run n _).seq
      rw [overwrite,restore hs.absent]
      exact hZ x s hx hs
    · apply (clear_run n _).seq
      rw [overwrite,restore hs.absent]
      exact hO x s hx hs

theorem Computes.reverse (h : Computes C f) : Computes C (fun x => (f x).reverse) := by
  intro n hn
  obtain ⟨B,hB⟩ := h (n+1) (by omega)
  refine ⟨Assembler.seq B (reverseTo (n+1) n),?_⟩
  intro x s hx hs
  apply ((hB x s hx (hs.above (by omega))).seq
    (reverse_run (by omega : n+1≠n) _)).target
  rw [overwrite,restore (hs _ (by omega : n≤n+1))]
  simp [hs.absent]


def Context.pull (C : Context X) (p : Y → X) : Context Y where
  size := C.size
  holds y s := C.holds (p y) s
  stable h _ k v := C.stable h k v

theorem Computes.pull (h : Computes C f) (p : Y → X) :
    Computes (C.pull p) (fun y => f (p y)) := h.weaken ⟨Nat.le_refl _,fun h => h⟩

/-- Reserve address n for a value. Lower original inputs remain live. -/
def Context.extend (C : Context X) (repr : Y → Bits) (n : Nat) :
    Context (X × Y) where
  size := max C.size (n+1)
  holds p s := C.holds p.1 s ∧ s n=repr p.2
  stable h _ k v := by
    refine ⟨C.stable h.1 (Nat.le_trans (Nat.le_max_left _ _) k) v,?_⟩
    rw [set_other _ _ _ (by omega)]
    exact h.2

theorem extends_old (C : Context X) (repr : Y → Bits) (n : Nat) :
    Extends C (C.extend repr n) Prod.fst :=
  ⟨Nat.le_max_left _ _,fun h => h.1⟩

theorem Computes.lift (h : Computes C f) (repr : Y → Bits) (n : Nat) :
    Computes (C.extend repr n) (fun p => f p.1) := h.weaken (extends_old _ _ _)

theorem current (C : Context X) (repr : Y → Bits) (n : Nat) :
    Computes (C.extend repr n) (fun p => repr p.2) :=
  projection n (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_max_right _ _))
    (fun _ _ h => h.2)

end StopOctal.Effective


