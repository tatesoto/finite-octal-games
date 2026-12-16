import XTimeBlocks
import EffectiveFold

set_option autoImplicit false
namespace FixedOctal.Cost
open StopOctal Effective Listed List Stack Assembler Timed

def Runs {X : Type} (C : Context X) (f : X → Binary.Bits) (T : X → Nat) : Prop :=
  ∀ n, C.size≤n → ∃ B : Block, ∀ x s, C.holds x s → Fresh s n →
    InTime B s (put s n (f x)) (T x)

variable {X Y A : Type} {C : Context X} {D : Context Y}
variable {f g : X → Binary.Bits} {T U : X → Nat} {n j : Nat} {s : Memory}

theorem Runs.mono (h : Runs C f T) (e : ∀ x,T x≤U x) : Runs C f U := by
  intro n hn
  rcases h n hn with ⟨B,hB⟩
  exact ⟨B,fun x s a b => (hB x s a b).mono (e x)⟩

theorem Runs.eq (h : Runs C f T) (e : ∀ x, f x=g x) : Runs C g T :=
  (funext e : f=g) ▸ h

theorem Runs.weaken (h : Runs C f T) {p : Y → X} (e : Extends C D p) :
    Runs D (fun y => f (p y)) (fun y => T (p y)) := by
  intro n hn
  obtain ⟨B,hB⟩ := h n (Nat.le_trans e.1 hn)
  exact ⟨B,fun _ _ h a => hB _ _ (e.2 h) a⟩

theorem Runs.lift (h : Runs C f T) (repr : Y → Binary.Bits) (n : Nat) :
    Runs (C.extend repr n) (fun p => f p.1) (fun p => T p.1) :=
  h.weaken (extends_old _ _ _)

theorem Runs.projection (j : Nat) (hj : j<C.size)
    (h : ∀ x s, C.holds x s → s j=f x) :
    Runs C f (fun x => 5*(f x).length+4) := by
  intro n hn
  refine ⟨copy j n (n+1),fun x s hx hs => ?_⟩
  dsimp only
  rw [←h x s hx]
  exact copy_time (r:=j) (d:=n) (j:=n+1) (by omega) (by omega) (by omega) s hs.absent (hs _ (by omega))

theorem current (C : Context X) (repr : Y → Binary.Bits) (n : Nat) :
    Runs (C.extend repr n) (fun p => repr p.2) (fun p => 5*(repr p.2).length+4) :=
  .projection n (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_max_right _ _))
    (fun _ _ hx => hx.2)

theorem empty (C : Context X) : Runs C (fun _ => []) (fun _ => 1) :=
  fun _ _ => ⟨skip,fun _ s _ hs => (skip_time s).target (restore hs.absent).symm⟩

theorem Runs.cons (h : Runs C f T) (b : Bool) :
    Runs C (fun x => b::f x) (fun x => T x+1) := by
  intro n hn
  obtain ⟨B,hB⟩ := h n hn
  refine ⟨Assembler.seq B (Assembler.push n b),fun x s hx hs => ?_⟩
  exact ((hB x s hx hs).seq (bit_time n b _)).target (by simp)

theorem const (C : Context X) (w : Binary.Bits) :
    Runs C (fun _ => w) (fun _ => w.length+1) := by
  induction w with
  | nil => exact empty C
  | cons b w ih => simpa [Nat.add_assoc,Nat.add_comm] using ih.cons b

theorem Runs.tail (h : Runs C f T) :
    Runs C (fun x => (f x).tail) (fun x => T x+2) := by
  intro n hn
  obtain ⟨B,hB⟩ := h n hn
  refine ⟨Assembler.seq B (branch n skip skip skip),fun x s hx hs => (hB x s hx hs).seq ?_⟩
  dsimp only
  cases f x with
  | nil => exact branch_done_time (set_here _ _ _) (skip_time _) _ _
  | cons b xs =>
    have p : InTime (if b then skip else skip) (put (put s n (b::xs)) n xs) (put s n xs) 1 := by
      simpa using skip_time (put s n xs)
    exact branch_bit_time (set_here s n (b::xs)) p skip

theorem Runs.reverse (h : Runs C f T) :
    Runs C (fun x => (f x).reverse) (fun x => T x+2*(f x).length+2) := by
  intro n hn
  obtain ⟨B,hB⟩ := h (n+1) (by omega)
  refine ⟨Assembler.seq B (reverseTo (n+1) n),fun x s hx hs => ?_⟩
  have a := reverse_time (r:=n+1) (d:=n) (by omega) (put s (n+1) (f x))
  rw [set_here] at a
  apply (((hB x s hx (hs.above (by omega))).seq a).mono (by dsimp only;omega)).target
  rw [overwrite,restore (hs _ (by omega : n≤n+1))]
  simp [hs.absent]

theorem Runs.choose (h : Runs C f T)
    {u v w : X → Binary.Bits} {E Z O : X → Nat}
    (he : Runs C u E) (hz : Runs C v Z) (ho : Runs C w O) :
    Runs C (fun x => Effective.choose (f x) (u x) (v x) (w x))
      (fun x => T x+(2*(f x).length+3+max (E x) (max (Z x) (O x)))) := by
  intro n hn
  obtain ⟨B,hB⟩ := h n hn
  obtain ⟨P,hP⟩ := he n hn
  obtain ⟨Q,hQ⟩ := hz n hn
  obtain ⟨R,hR⟩ := ho n hn
  refine ⟨Assembler.seq B (branch n P (Assembler.seq (clear n) Q)
    (Assembler.seq (clear n) R)),fun x s hx hs => ?_⟩
  apply (hB x s hx hs).seq
  dsimp only
  cases e : f x with
  | nil =>
    -- Only the branch test is needed when the test word is empty.
    rw [restore hs.absent]
    exact (branch_done_time hs.absent (hP x s hx hs) _ _).mono
      (by simp;have := Nat.le_max_left (E x) (max (Z x) (O x));omega)
  | cons b xs =>
    have clr := clear_time n (put (put s n (b::xs)) n xs)
    rw [set_here,overwrite,overwrite,restore hs.absent] at clr
    cases b with
    | false =>
      have hd : InTime (if false then Assembler.seq (clear n) R else Assembler.seq (clear n) Q)
          (put (put s n (false::xs)) n xs) (put s n (v x)) (2*xs.length+2+Z x) := by
        simpa using clr.seq (hQ x s hx hs)
      dsimp only [Effective.choose]
      exact (branch_bit_time (set_here s n (false::xs)) hd P).mono (by
        have := Nat.le_trans (Nat.le_max_left (Z x) (O x)) (Nat.le_max_right (E x) _)
        simp;omega)
    | true =>
      have hd : InTime (if true then Assembler.seq (clear n) R else Assembler.seq (clear n) Q)
          (put (put s n (true::xs)) n xs) (put s n (w x)) (2*xs.length+2+O x) := by
        simpa using clr.seq (hR x s hx hs)
      dsimp only [Effective.choose]
      exact (branch_bit_time (set_here s n (true::xs)) hd P).mono (by
        have := Nat.le_trans (Nat.le_max_right (Z x) (O x)) (Nat.le_max_right (E x) _)
        simp;omega)

end FixedOctal.Cost

