import PackedPulse
import Variable

/-! Only the machine/control layer is required. pairName, table and
variable_ready reproduce the interface of the older UniversalTicker;
do not import that independent realization here. -/
namespace StopOctal.Second.Universal
open Binary Effective Assembler

def pairName (x : Binary.Program × Bits) := pair (Source.name x.1) x.2

theorem table {X : Type} {C : Context X} {p : X → Binary.Program}
    (h : Computes C (fun x => Source.name (p x))) : Source.Data C p := by
  have h' := h
  unfold Source.name at h'
  obtain ⟨hq,h'⟩ := pair_iff.mp h'
  obtain ⟨ha,h'⟩ := pair_iff.mp h'
  obtain ⟨hs,h'⟩ := pair_iff.mp h'
  obtain ⟨hb,h'⟩ := pair_iff.mp h'
  obtain ⟨hl,h'⟩ := pair_iff.mp h'
  obtain ⟨hh,hm⟩ := pair_iff.mp h'
  exact ⟨hq,ha,hs,hb,hl,hh,hm,h⟩

theorem variable_ready :
    Boolean (stageCtx pairName) (fun x => Trial.pulse x.1.1 x.1.2 x.2) := by
  have h : Computes (stageCtx pairName) (fun x => pair (Source.name x.1.1) x.1.2) :=
    (input_value pairName).lift num 1
  have hh : Source.Data (stageCtx pairName) (fun x => x.1.1) := table (first_pair h)
  have hn : Number (stageCtx pairName) Prod.snd := current _ _ _
  exact Dynamic.pulse_ready hh (second_pair h) hn


/-! Decode the unary port.  Binary words are ordered by length and
then by the little-endian bit pattern.  In particular 0 codes the empty
word, and the port uses one extra unit so that every encoded input is
strictly positive.  No behavior on malformed machine names is needed. -/

def nextBits : Bits → Bits
  | [] => [false]
  | false::t => true::t
  | true::t => false::nextBits t

theorem next_rank (w : Bits) : rankBits (nextBits w) = rankBits w + 1 := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    cases b <;> simp only [nextBits,rankBits,ih] <;> omega

def unrank : Nat → Bits
  | 0 => []
  | n+1 => nextBits (unrank n)

theorem rank_unrank (n : Nat) : rankBits (unrank n)=n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [unrank,next_rank,ih]

theorem unrank_rank (w : Bits) : unrank (rankBits w)=w :=
  rankBits_inj (rank_unrank _)

def extendBits (z : Bits × Bits) (b : Bool) : Bits × Bits :=
  (b::z.1,if b then false::z.2 else true::z.1)

theorem extend_ready (w : Bits) :
    w.reverse.foldl extendBits ([],[false])=(w,nextBits w) := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    rw [List.reverse_cons,List.foldl_append,ih]
    cases b <;> rfl

variable {X : Type} {C : Context X} {u : X → Bits} {n : X → Nat}

theorem next_ready (hu : Computes C u) : Computes C (fun x => nextBits (u x)) := by
  let r := fun z : Bits × Bits => pair z.1 z.2
  have hh : Computes C (fun x => pair (u x) (nextBits (u x))) := by
    have hf : Computes C (fun x => r ((u x).reverse.foldl extendBits ([],[false]))) := by
      apply fold (repr:=r) (step:=fun _ => extendBits) (init:=fun _ => ([],[false]))
        hu.reverse (constant _ _)
      intro i _ b
      have hp : Computes (C.extend r i) (fun z => pair z.2.1 z.2.2) := current _ _ _
      cases b with
      | false => exact ((first_pair hp).cons false).pair ((first_pair hp).cons true)
      | true => exact ((first_pair hp).cons true).pair ((second_pair hp).cons false)
    exact hf.eq (fun x => by rw [extend_ready])
  exact second_pair hh

theorem unrank_ready (hn : Number C n) : Computes C (fun x => unrank (n x)) := by
  apply iterate_spec id hn (fun _ => unrank) (fun _ => nextBits)
  · exact constant C []
  · intro i _
    exact next_ready (current _ id _)
  · intro x k; rfl

theorem from_positive_rank
    (h : Number C (fun x => rankBits (u x)+1)) : Computes C u := by
  apply (unrank_ready h.pred).eq
  intro x
  rw [Nat.add_sub_cancel,unrank_rank]

def unaryName (x : Binary.Program × Bits) := num (rankBits (pairName x)+1)

theorem pulse_of_pair {f : Binary.Program × Bits → Bits}
    (hp : Computes (stageCtx f) (fun x => pairName x.1)) :
    Boolean (stageCtx f) (fun x => Trial.pulse x.1.1 x.1.2 x.2) := by
  have hw : Computes (stageCtx f) (fun x => pair (Source.name x.1.1) x.1.2) := hp
  have hm : Source.Data (stageCtx f) (fun x => x.1.1) := table (first_pair hw)
  have hn : Number (stageCtx f) Prod.snd := current _ _ _
  exact Dynamic.pulse_ready hm (second_pair hw) hn

theorem unary_input :
    Computes (stageCtx unaryName) (fun x => pairName x.1) := by
  apply from_positive_rank
  exact (input_value unaryName).lift num 1

theorem unary_pulse :
    Boolean (stageCtx unaryName) (fun x => Trial.pulse x.1.1 x.1.2 x.2) :=
  pulse_of_pair unary_input

theorem unary_ready :
    ∃ B : Block, ∀ (T : Binary.Program) (w : Bits),
      Ready B (num (rankBits (pairName (T,w))+1)) (Trial.pulse T w) := by
  obtain ⟨B,hB⟩ := unary_pulse 2 (by decide : 2≤2)
  refine ⟨B,fun T w n => ?_⟩
  have hs := staged unaryName (T,w) n
  exact hB ((T,w),n) _ hs.1 hs.2

end StopOctal.Second.Universal
