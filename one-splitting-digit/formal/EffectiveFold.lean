import EffectiveBits

/-!
Iteration over arbitrary bit strings with an arbitrary represented
accumulator. A primitive-recursion step may read the original context
and the current accumulator. The input bits are consumed left to right.
-/
namespace StopOctal.Effective
open StopOctal.Listed StopOctal.Binary StopOctal.Assembler

variable {X Y : Type} {C : Context X} {n : Nat}
variable {repr : Y → Bits} {step : X → Y → Bool → Y}

def state (s : Memory) (n : Nat) (v xs : Bits) : Memory :=
  put (put s n v) (n+1) xs

def advance (n : Nat) (B : Block) :=
  Assembler.seq B (replaceTo (n+2) n (n+3))

def Body (C : Context X) (repr : Y → Bits) (step : X → Y → Bool → Y)
    (n : Nat) (b : Bool) (B : Block) :=
  ∀ x s, C.holds x s → Fresh s n → ∀ a xs,
    B.Runs (state s n (repr a) xs) (state s n (repr (step x a b)) xs)

theorem body_block (hn : C.size≤n) (b : Bool)
    (h : Computes (C.extend repr n) (fun p => repr (step p.1 p.2 b))) :
    ∃ B, Body C repr step n b B := by
  obtain ⟨B,hB⟩ := h (n+2) (show max C.size (n+1)≤n+2 by omega)
  refine ⟨advance n B,?_⟩
  intro x s hx hs a xs
  have hv : (C.extend repr n).holds (x,a) (state s n (repr a) xs) := by
    refine ⟨C.stable (C.stable hx hn _) (by omega) _,?_⟩
    simp [state]
  have hf : Fresh (state s n (repr a) xs) (n+2) :=
    (hs.after (repr a)).after xs
  have hb := hB (x,a) _ hv hf
  let v := repr (step x a b)
  let t := state s n (repr a) xs
  have hr := replace_run (r:=n+2) (d:=n) (j:=n+3) (s:=put t (n+2) v)
    (by omega) (by omega) (by omega) ((hf.after v).absent)
  apply (hb.seq hr).target
  rw [set_here,overwrite,restore hf.absent]
  unfold state v
  rw [commute _ xs _ (by omega : n+1≠n),overwrite]

theorem loop_run {Z O : Block} (hz : Body C repr step n false Z)
    (ho : Body C repr step n true O) (x : X) (s : Memory)
    (hx : C.holds x s) (hs : Fresh s n) (a : Y) (xs : Bits) :
    (drain (n+1) Z O).Runs (state s n (repr a) xs)
      (put s n (repr (xs.foldl (step x) a))) := by
  induction xs generalizing a with
  | nil =>
    apply (drain_empty (set_here _ _ _) Z O).target
    exact restore ((hs.after (repr a)).absent)
  | cons b xs ih =>
    apply drain_bit (set_here _ _ _) _ (ih (step x a b))
    rw [overwrite]
    cases b
    · exact hz x s hx hs a xs
    · exact ho x s hx hs a xs

theorem fold {f : X → Bits} {init : X → Y}
    (word : Computes C f) (base : Computes C (fun x => repr (init x)))
    (body : ∀ n, C.size≤n → ∀ b, Computes (C.extend repr n)
      (fun p => repr (step p.1 p.2 b))) :
    Computes C (fun x => repr ((f x).foldl (step x) (init x))) := by
  intro n hn
  obtain ⟨B,hB⟩ := base n hn
  obtain ⟨F,hF⟩ := word (n+1) (by omega)
  obtain ⟨Z,hZ⟩ := body_block (step:=step) hn false (body n hn false)
  obtain ⟨O,hO⟩ := body_block (step:=step) hn true (body n hn true)
  refine ⟨Assembler.seq B (Assembler.seq F (drain (n+1) Z O)),?_⟩
  intro x s hx hs
  exact (hB x s hx hs).seq ((hF x _ (C.stable hx hn _) (hs.after _)).seq
    (loop_run hZ hO x s hx hs _ _))

theorem fold_bits {f g : X → Bits} (step : X → Bits → Bool → Bits)
    (hf : Computes C f) (hg : Computes C g)
    (hb : ∀ n, C.size≤n → ∀ b, Computes (C.extend (id : Bits → Bits) n)
      (fun p => step p.1 p.2 b)) :
    Computes C (fun x => (f x).foldl (step x) (g x)) :=
  fold (repr:=id) (init:=g) (step:=step) hf hg hb

theorem foldr_bits {f g : X → Bits} (step : X → Bool → Bits → Bits)
    (hf : Computes C f) (hg : Computes C g)
    (hb : ∀ n, C.size≤n → ∀ b, Computes (C.extend (id : Bits → Bits) n)
      (fun p => step p.1 b p.2)) :
    Computes C (fun x => (f x).foldr (step x) (g x)) := by
  have h := fold_bits (fun x v b => step x b v) hf.reverse hg hb
  exact h.eq (fun x => by simp)

theorem Computes.append {f g : X → Bits} (hf : Computes C f) (hg : Computes C g) :
    Computes C (fun x => f x ++ g x) := by
  have h := foldr_bits (fun _ b w => b::w) hf hg
    (fun n _ b => (current C id n).cons b)
  apply h.eq
  intro x
  induction f x with
  | nil => rfl
  | cons b t ih => simp [ih]

/-- First coordinate is self-delimited: each of its bits occupies
a true tag and one payload bit, with a final false terminator. The
second coordinate follows verbatim. -/
def pair (x y : Bits) : Bits := x.foldr (fun b t => true::b::t) (false::y)

theorem pair_nil (y : Bits) : pair [] y=false::y := rfl
theorem pair_cons (b : Bool) (x y : Bits) : pair (b::x) y=true::b::pair x y := rfl

theorem Computes.pair {f g : X → Bits} (hf : Computes C f) (hg : Computes C g) :
    Computes C (fun x => Effective.pair (f x) (g x)) :=
  foldr_bits (fun _ b w => true::b::w) hf (hg.cons false)
    (fun n _ b => ((current C id n).cons b).cons true)

end StopOctal.Effective


