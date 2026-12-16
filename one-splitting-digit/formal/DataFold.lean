import DataCode
import Observed

/-! Iteration with variable-size typed state. The new value's type
can itself depend on the original input, as with Fin n. -/
namespace StopOctal.Effective
open StopOctal.Binary StopOctal.Assembler StopOctal.Listed

variable {X : Type} {A : X → Type} [∀ x, Serial (A x)]
variable {C : Context X} {n : Nat} {step : ∀ x, A x → Bool → A x}

def frame (C : Context X) (A : X → Type) [∀ x, Serial (A x)] (n : Nat) :
    Context (Sigma A) where
  size := max C.size (n+1)
  holds p s := C.holds p.1 s ∧ s n=pack p.2
  stable h _ k v := by
    refine ⟨C.stable h.1 (Nat.le_trans (Nat.le_max_left _ _) k) v,?_⟩
    rw [set_other _ _ _ (by omega)]
    exact h.2

theorem frame_ext (C : Context X) (A : X → Type) [∀ x, Serial (A x)] (n : Nat) :
    Extends C (frame C A n) Sigma.fst :=
  ⟨Nat.le_max_left _ _,fun h => h.1⟩

theorem frame_current (C : Context X) (A : X → Type) [∀ x, Serial (A x)] (n : Nat) :
    Gets (frame C A n) (fun p => p.2) :=
  projection n (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_max_right _ _))
    (fun _ _ h => h.2)

def FrameBody (C : Context X) (step : ∀ x, A x → Bool → A x)
    (n : Nat) (b : Bool) (B : Block) :=
  ∀ x s, C.holds x s → Fresh s n → ∀ a xs,
    B.Runs (state s n (pack a) xs) (state s n (pack (step x a b)) xs)

theorem frame_body (hn : C.size≤n) (b : Bool)
    (h : Gets (frame C A n) (fun p => step p.1 p.2 b)) :
    ∃ B, FrameBody C step n b B := by
  obtain ⟨B,hB⟩ := h.bits (n+2) (show max C.size (n+1)≤n+2 by omega)
  refine ⟨advance n B,?_⟩
  intro x s hx hs a xs
  have hv : (frame C A n).holds ⟨x,a⟩ (state s n (pack a) xs) := by
    refine ⟨C.stable (C.stable hx hn _) (by omega) _,?_⟩
    simp [state]
  have hf : Fresh (state s n (pack a) xs) (n+2) := (hs.after _).after _
  have hb := hB ⟨x,a⟩ _ hv hf
  let v := pack (step x a b)
  let t := state s n (pack a) xs
  have hr := replace_run (r:=n+2) (d:=n) (j:=n+3) (s:=put t (n+2) v)
    (by omega) (by omega) (by omega) ((hf.after v).absent)
  apply (hb.seq hr).target
  rw [set_here,overwrite,restore hf.absent]
  unfold state v
  rw [commute _ xs _ (by omega : n+1≠n),overwrite]

theorem frame_loop {Z O : Block} (hz : FrameBody C step n false Z)
    (ho : FrameBody C step n true O) (x : X) (s : Memory)
    (hx : C.holds x s) (hs : Fresh s n) (a : A x) (xs : Bits) :
    (drain (n+1) Z O).Runs (state s n (pack a) xs)
      (put s n (pack (xs.foldl (step x) a))) := by
  induction xs generalizing a with
  | nil =>
    apply (drain_empty (set_here _ _ _) Z O).target
    exact restore ((hs.after (pack a)).absent)
  | cons b xs ih =>
    apply drain_bit (set_here _ _ _) _ (ih (step x a b))
    rw [overwrite]
    cases b
    · exact hz x s hx hs a xs
    · exact ho x s hx hs a xs

theorem frame_fold {f : X → Bits} {init : ∀ x, A x}
    (word : Computes C f) (base : Gets C init)
    (body : ∀ {Y : Type} {D : Context Y} {p : Y → X},
      Extends C D p → ∀ (a : ∀ y, A (p y)), Gets D a →
      ∀ b, Gets D (fun y => step (p y) (a y) b)) :
    Gets C (fun x => (f x).foldl (step x) (init x)) := by
  intro n hn
  obtain ⟨B,hB⟩ := base.bits n hn
  obtain ⟨F,hF⟩ := word (n+1) (by omega)
  have h := body (frame_ext C A n) _ (frame_current C A n)
  obtain ⟨Z,hZ⟩ := frame_body (step:=step) hn false (h false)
  obtain ⟨O,hO⟩ := frame_body (step:=step) hn true (h true)
  refine ⟨Assembler.seq B (Assembler.seq F (drain (n+1) Z O)),?_⟩
  intro x s hx hs
  exact (hB x s hx hs).seq ((hF x _ (C.stable hx hn _) (hs.after _)).seq
    (frame_loop hZ hO x s hx hs _ _))


variable {B : X → Type} [∀ x, Serial (B x)] {w : ∀ x, List (A x)}

theorem Gets.empty_test (h : Gets C w) : Gets C (fun x => (w x).isEmpty) := by
  have he : Computes C (fun x => tailCode pack (w x)) :=
    second_pair (f:=fun x => headCode pack (w x)) (h.bits.eq (fun _ => expose _ _))
  apply (he.choose (Effective.bool C true) (Effective.bool C false) (Effective.bool C false)).eq
  intro x
  dsimp only
  change _=bit (w x).isEmpty
  cases w x with
  | nil => rfl
  | cons a s => exact choose_nonempty (chain_ne _ _) _ _

theorem list_cases {out : ∀ x, B x} (h : Gets C w)
    (nilCase : ∀ {Y : Type} {D : Context Y} {p : Y → X},
      Extends C D p → (∀ y, w (p y)=[]) → Gets D (fun y => out (p y)))
    (consCase : ∀ {Y : Type} {D : Context Y} {p : Y → X},
      Extends C D p → ∀ (a : ∀ y, A (p y)) (t : ∀ y, List (A (p y))),
      Gets D a → Gets D t → (∀ y, w (p y)=a y::t y) → Gets D (fun y => out (p y))) :
    Gets C out := by
  apply by_test (P:=fun x => (w x).isEmpty=true)
    (h.empty_test.eq (fun x => by cases (w x).isEmpty <;> rfl))
  · intro Y D p e he
    exact nilCase e (fun y => List.isEmpty_iff.mp (he y))
  · intro Y D p e he
    have hn : ∀ y, w (p y)≠[] := fun y h => he y (by rw [h];rfl)
    let a := fun y => (w (p y)).head (hn y)
    let t := fun y => (w (p y)).tail
    have hd : ∀ y, w (p y)=a y::t y := fun y => (List.cons_head_tail (hn y)).symm
    have hp : Gets D (fun y => a y::t y) := (h.weaken e).eq hd
    exact consCase e a t
      (first_pair (g:=fun y => pack (t y)) hp.bits)
      (second_pair (f:=fun y => pack (a y)) hp.bits) hd

theorem chain_bound {T : Type} (f : T → Bits) (xs : List T) :
    xs.length ≤ (chain f xs).length := by
  induction xs with
  | nil => simp
  | cons a t ih =>
    rw [chain,List.length_cons]
    cases f a with
    | nil => rw [pair_nil,List.length_cons];omega
    | cons b s =>
      have h : ∀ w, (chain f t).length < (pair w (chain f t)).length := by
        intro w
        induction w with
        | nil => rw [pair_nil,List.length_cons];omega
        | cons b w hw => rw [pair_cons,List.length_cons,List.length_cons];omega
      have := h (b::s)
      omega

def consume {T U : Type} (f : U → T → U) (v : List T × U) (_ : Bool) : List T × U :=
  match v.1 with
  | [] => v
  | a::t => (t,f v.2 a)

theorem consume_all {T U : Type} (f : U → T → U) (xs : List T) (v : U)
    (w : Bits) (hw : xs.length≤w.length) :
    w.foldl (consume f) (xs,v)=([],xs.foldl f v) := by
  induction w generalizing xs v with
  | nil =>
    cases xs with
    | nil => rfl
    | cons _ _ => simp at hw
  | cons b w ih =>
    cases xs with
    | nil => exact ih [] v (Nat.zero_le _)
    | cons a t => exact ih t (f v a) (Nat.le_of_succ_le_succ hw)

theorem Gets.foldl {z : ∀ x, B x} (hw : Gets C w) (hz : Gets C z)
    (op : ∀ x, B x → A x → B x)
    (hop : ∀ {Y : Type} {D : Context Y} {p : Y → X}, Extends C D p →
      ∀ (b : ∀ y, B (p y)) (a : ∀ y, A (p y)), Gets D b → Gets D a →
        Gets D (fun y => op (p y) (b y) (a y))) :
    Gets C (fun x => (w x).foldl (op x) (z x)) := by
  have h : Gets C (fun x => (pack (w x)).foldl (consume (op x)) (w x,z x)) := by
    apply frame_fold (step:=fun x => consume (op x)) hw.bits (hw.prod hz)
    intro Y D p e a ha _
    apply list_cases ha.fst
    · intro Z E s he hh
      apply (ha.weaken he).eq
      intro u
      unfold consume
      rw [hh]
    · intro Z E s he b t hb ht hd
      apply (ht.prod (hop (e.trans he) _ b (ha.snd.weaken he) hb)).eq
      intro u
      unfold consume
      rw [hd]
  apply h.snd.eq
  intro x
  exact congrArg Prod.snd (consume_all (op x) (w x) (z x) _ (chain_bound pack _))

end StopOctal.Effective


