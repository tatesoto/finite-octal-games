import XCostCore
import EffectiveNat

set_option autoImplicit false
namespace FixedOctal.Cost
open StopOctal Effective List Stack Listed Assembler Timed

variable {X A : Type} {C : Context X} {n : Nat}
variable {repr : A → Binary.Bits} {step : X → A → Bool → A}

def Body (C : Context X) (repr : A → Binary.Bits) (step : X → A → Bool → A)
    (n : Nat) (b : Bool) (cost : X × A → Nat) (B : Block) :=
  ∀ x s, C.holds x s → Fresh s n → ∀ a xs,
    InTime B (Effective.state s n (repr a) xs) (Effective.state s n (repr (step x a b)) xs)
      (cost (x,a) + 2*(repr a).length+4*(repr (step x a b)).length+6)

theorem body_block (hn : C.size≤n) (b : Bool) (cost : X × A → Nat)
    (h : Runs (C.extend repr n) (fun p => repr (step p.1 p.2 b)) cost) :
    ∃ B, Body C repr step n b cost B := by
  obtain ⟨B,hB⟩ := h (n+2) (show max C.size (n+1)≤n+2 by omega)
  refine ⟨advance n B,?_⟩
  intro x s hx hs a xs
  have hv : (C.extend repr n).holds (x,a) (Effective.state s n (repr a) xs) := by
    refine ⟨C.stable (C.stable hx hn _) (by omega) _,?_⟩
    simp [Effective.state]
  have hf : Fresh (Effective.state s n (repr a) xs) (n+2) := (hs.after _).after _
  have hb := hB (x,a) _ hv hf
  let v := repr (step x a b)
  let t := Effective.state s n (repr a) xs
  have hr := replace_time (r:=n+2) (d:=n) (j:=n+3) (s:=put t (n+2) v)
    (by omega) (by omega) (by omega) ((hf.after v).absent)
  have e : (put t (n+2) v) n=repr a := by
    simp [t,Effective.state,set_other _ _ _ (by omega : n≠n+2)]
  rw [set_here,e] at hr
  apply (((hb.seq hr).mono (by dsimp only [v];omega))).target
  rw [overwrite,restore hf.absent]
  unfold Effective.state v
  rw [commute _ xs _ (by omega : n+1≠n),overwrite]

def CostFold (repr : A → Binary.Bits) (step : X → A → Bool → A)
    (cost : Bool → X × A → Nat) (x : X) : A → Binary.Bits → Nat
  | _,[] => 2
  | a,b::rest =>
    1+(cost b (x,a)+2*(repr a).length+4*(repr (step x a b)).length+6)
      +CostFold repr step cost x (step x a b) rest

theorem loop_time {Z O : Block} {cost : Bool → X × A → Nat}
    (hz : Body C repr step n false (cost false) Z)
    (ho : Body C repr step n true (cost true) O)
    (x : X) (s : Memory) (hx : C.holds x s) (hs : Fresh s n) (a : A) (xs : Binary.Bits) :
    InTime (drain (n+1) Z O) (Effective.state s n (repr a) xs)
      (put s n (repr (xs.foldl (step x) a))) (CostFold repr step cost x a xs) := by
  induction xs generalizing a with
  | nil =>
    exact (drain_done_time (set_here _ _ _) Z O).target
      (restore ((hs.after (repr a)).absent))
  | cons b xs ih =>
    have hh : InTime (if b then O else Z)
        (put (Effective.state s n (repr a) (b::xs)) (n+1) xs)
        (Effective.state s n (repr (step x a b)) xs)
        (cost b (x,a)+2*(repr a).length+4*(repr (step x a b)).length+6) := by
      unfold Effective.state
      rw [overwrite]
      cases b
      · exact hz x s hx hs a xs
      · exact ho x s hx hs a xs
    exact drain_more_time (set_here _ _ _) hh (ih (step x a b))

theorem fold {f : X → Binary.Bits} {init : X → A} {S T : X → Nat}
    (word : Runs C f S) (base : Runs C (fun x => repr (init x)) T)
    (cost : Bool → X × A → Nat)
    (body : ∀ n, C.size≤n → ∀ b, Runs (C.extend repr n)
      (fun p => repr (step p.1 p.2 b)) (cost b)) :
    Runs C (fun x => repr ((f x).foldl (step x) (init x)))
      (fun x => T x+(S x+CostFold repr step cost x (init x) (f x))) := by
  intro n hn
  obtain ⟨B,hB⟩ := base n hn
  obtain ⟨F,hF⟩ := word (n+1) (by omega)
  obtain ⟨Z,hZ⟩ := body_block (step:=step) hn false (cost false) (body n hn false)
  obtain ⟨O,hO⟩ := body_block (step:=step) hn true (cost true) (body n hn true)
  exact ⟨Assembler.seq B (Assembler.seq F (drain (n+1) Z O)),fun x s hx hs =>
    (hB x s hx hs).seq ((hF x _ (C.stable hx hn _) (hs.after _)).seq
      (loop_time hZ hO x s hx hs _ _))⟩

theorem fold_budget (repr : A → Binary.Bits) (step : X → A → Bool → A)
    (cost : Bool → X × A → Nat) (x : X) (a : A) (xs : Binary.Bits)
    (B : Nat) (h : ∀ ys zs b, xs=ys++b::zs →
      cost b (x,ys.foldl (step x) a)+2*(repr (ys.foldl (step x) a)).length
        +4*(repr (step x (ys.foldl (step x) a) b)).length+7 ≤ B) :
    CostFold repr step cost x a xs≤B*xs.length+2 := by
  induction xs generalizing a with
  | nil => simp [CostFold]
  | cons b xs ih =>
    have base := h [] xs b rfl
    have next := ih (step x a b) (by
      intro ys zs c hc
      have t := h (b::ys) zs c (by simp [hc])
      simpa only [List.foldl_cons] using t)
    simp only [List.foldl_nil] at base
    simp only [CostFold,List.length_cons,Nat.mul_succ]
    omega

/-- This is the quantitative finite-machine fold used by the DP and
bounded interpreter. The invariant checks only reached accumulators. -/
theorem fold_bounded {f : X → Binary.Bits} {init : X → A} {S T : X → Nat}
    (word : Runs C f S) (base : Runs C (fun x => repr (init x)) T)
    (cost : Bool → X × A → Nat) (bound : X → Nat)
    (body : ∀ n, C.size≤n → ∀ b, Runs (C.extend repr n)
      (fun p => repr (step p.1 p.2 b)) (cost b))
    (check : ∀ x ys zs b, f x=ys++b::zs →
      cost b (x,ys.foldl (step x) (init x))+2*(repr (ys.foldl (step x) (init x))).length
      +4*(repr (step x (ys.foldl (step x) (init x)) b)).length+7≤bound x) :
    Runs C (fun x => repr ((f x).foldl (step x) (init x)))
      (fun x => T x+S x+bound x*(f x).length+2) :=
  (fold word base cost body).mono fun x => by
    have := fold_budget repr step cost x (init x) (f x) (bound x) (check x)
    omega

end FixedOctal.Cost

