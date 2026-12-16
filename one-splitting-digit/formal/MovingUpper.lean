import MovingEvents
import WindowB
import OutcomeUpper
import NormalPlay
import TransducerClass
import UnaryController

/-! Unconditional machine-level upper bounds. Binary x is identified with
its number rankBits x (unrank and rankBits form an effective bijection).
Transducer.SigmaOne and SigmaTwo use actual *total* one-head machines
for Boolean matrices on all bit strings. -/
namespace Moving
open StopOctal Binary Effective WordCode
open StopOctal.Transducer (SigmaOne SigmaTwo)
open StopOctal.Second.Universal (unrank unrank_ready unrank_rank rank_unrank)

abbrev NatFn := Bits → Nat → Nat
abbrev Test := Bits → Nat → Bool

def Ready (f : NatFn) :=
  ∀ {X : Type} {C : Context X} {w : X → Bits} {n : X → Nat},
    Computes C w → Number C n → Number C (fun x => f (w x) (n x))
def Checks (f : Test) :=
  ∀ {X : Type} {C : Context X} {w : X → Bits} {n : X → Nat},
    Computes C w → Number C n → Boolean C (fun x => f (w x) (n x))

def DoubleChecks (f : Bits → Nat → Nat → Bool) :=
  ∀ {X : Type} {C : Context X} {w : X → Bits} {i j : X → Nat},
    Computes C w → Number C i → Number C j → Boolean C (fun x => f (w x) (i x) (j x))

theorem checked_one {A : Bits → Prop} :
    SigmaOne A ↔ ∃ p : Test, Checks p ∧ ∀ w, A w ↔ ∃ n, p w n=true := by
  constructor
  · rintro ⟨p,hp,h⟩
    exact ⟨fun w n => p (pair w (num n)),fun hw hn =>
      Transducer.Computes.apply hp (hw.pair hn),h⟩
  · rintro ⟨p,hp,h⟩
    have u := Transducer.fields (input_value (id : Bits → Bits))
    refine ⟨fun x => p (Transducer.base x) (Transducer.stageNo x),
      Transducer.of_effective (hp u.1 u.2),fun w => ?_⟩
    rw [h]
    apply exists_congr
    intro n
    dsimp only
    rw [(Transducer.decode_arg w n).1,(Transducer.decode_arg w n).2]

theorem checked_two {A : Bits → Prop} :
    SigmaTwo A ↔ ∃ p : Bits → Nat → Nat → Bool, DoubleChecks p ∧
      ∀ w, A w ↔ ∃ k, ∀ n, p w k n=true := by
  constructor
  · rintro ⟨p,hp,h⟩
    exact ⟨fun w k n => p (pair (pair w (num k)) (num n)),fun hw hk hn =>
      Transducer.Computes.apply hp ((hw.pair hk).pair hn),h⟩
  · rintro ⟨p,hp,h⟩
    have v := Transducer.fields (input_value (id : Bits → Bits))
    have u := Transducer.fields v.1
    refine ⟨fun x => p (Transducer.base (Transducer.base x))
      (Transducer.stageNo (Transducer.base x)) (Transducer.stageNo x),
      Transducer.of_effective (hp u.1 u.2 v.2),fun w => ?_⟩
    rw [h]
    apply exists_congr
    intro k
    apply forall_congr'
    intro n
    dsimp only
    rw [(Transducer.decode_arg (pair w (num k)) n).1,(Transducer.decode_arg w k).1,
        (Transducer.decode_arg w k).2,(Transducer.decode_arg _ n).2]

abbrev Family := Bits → OctalWord
def Emits (G : Family) := Computes (inputCtx id) (fun x => Raw.emit (G x))
abbrev SG (G : Family) (x : Bits) := game (parse (G x))
def Bounded (g : Nat → Nat) := ∃ b, ∀ n, g n≤b

structure Admissible (A B D : Bits → Prop) : Prop where
  first : SigmaOne A
  second : SigmaTwo B
  third : SigmaTwo D
  inclusion : ∀ w, A w → B w ∧ D w

structure Represents (G : Family) (A B D : Bits → Prop) : Prop where
  sg : ∀ x, EP (SG G x) ↔ A x
  bounded : ∀ x, Bounded (SG G x) ↔ B x
  outcome : ∀ x, EP (Loss (SG G x)) ↔ D x

variable {G : Family} {A B D : Bits → Prop} {g : Nat → Nat}

theorem Represents.normal (h : Represents G A B D) (x : Bits) :
    EP (fun n => NormalPlay.losing (parse (G x)) [n]) ↔ D x := by
  simp only [NormalPlay.single]
  exact h.outcome x

theorem Emits.use (h : Emits G) {X : Type} {C : Context X} {w : X → Bits}
    (hw : Computes C w) : Computes C (fun x => Raw.emit (G (w x))) :=
  Transducer.Computes.apply (Transducer.of_effective h) hw

theorem Emits.sg (h : Emits G) : Ready (SG G) :=
  fun hw hn => Ground.game_ready (h.use hw) hn

private theorem cap (f : Nat → Nat) (k : Nat) : ∃ b, ∀ n, n<k → f n≤b := by
  induction k with
  | zero => exact ⟨0,fun _ h => False.elim (Nat.not_lt_zero _ h)⟩
  | succ k ih =>
    obtain ⟨b,h⟩ := ih
    refine ⟨b+f k,fun n hn => ?_⟩
    by_cases hnk : n=k
    · subst n;omega
    · have := h n (by omega);omega

theorem consequences (he : EP g) : Bounded g ∧ EP (Loss g) := by
  obtain ⟨t,p,hp,h⟩ := he
  obtain ⟨b,hb⟩ := cap g (t+p)
  refine ⟨⟨b,?_⟩,t,p,hp,fun n hn => congrArg (· = 0) (h n hn)⟩
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hn : n<t+p
    · exact hb n hn
    · have e := h (n-p) (by omega)
      rw [Nat.sub_add_cancel (by omega : p≤n)] at e
      rw [←e]; exact ih _ (by omega)

theorem necessary (he : Emits G) (h : Represents G A B D) : Admissible A B D := by
  constructor
  · apply checked_one.mpr
    exact ⟨fun w t => stage (G w) t,fun hw hn => Ground.stage_ready (he.use hw) hn,
      fun w => (h.sg w).symm.trans (semitest _)⟩
  · apply checked_two.mpr
    refine ⟨fun w k n => decide (SG G w n≤k),fun hw hk hn => (he.sg hw hn).le hk,?_⟩
    intro w
    rw [←h.bounded]
    simp only [Bounded,decide_eq_true_eq]
  · apply checked_two.mpr
    refine ⟨fun w k n => decide (0<k) && (!(decide (k≤n)) ||
        decide (decide (SG G w n=0)=decide (SG G w (n+k)=0))),?_,?_⟩
    · intro X C w k n hw hk hn
      have a : Gets C (fun x => decide (SG G (w x) (n x)=0)) :=
        (he.sg hw hn).equals (numer C 0)
      have b : Gets C (fun x => decide (SG G (w x) (n x+k x)=0)) :=
        (he.sg hw (hn.add hk)).equals (numer C 0)
      exact hk.positive.conj ((hk.le hn).neg.disj (a.equals b).bool)
    · intro w
      rw [←h.outcome,EP,Second.common_witness]
      apply exists_congr
      intro k
      simp only [Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',decide_eq_true_eq,
        decide_eq_false_iff_not,decide_eq_decide]
      constructor
      · rintro ⟨hk,ht⟩ n
        by_cases hn : k≤n
        · exact ⟨hk,.inr (Iff.of_eq (ht n hn))⟩
        · exact ⟨hk,.inl hn⟩
      · exact fun hh => ⟨(hh 0).1,fun n hn => propext ((hh n).2.resolve_left (not_not_intro hn))⟩
  · intro w hw
    have hh := consequences ((h.sg w).mpr hw)
    exact ⟨(h.bounded w).mp hh.1,(h.outcome w).mp hh.2⟩

end Moving
