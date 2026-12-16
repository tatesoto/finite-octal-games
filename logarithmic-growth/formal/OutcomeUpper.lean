import Quantifier

/-!
Upper bound for eventual periodicity of the one-heap losing word.
A positive witness can play both roles (onset and period): for an
onset T and period p, take k=p*(T+1). This avoids pairing inside
the existential quantifier. A malformed bit length has no witness.
-/
namespace StopOctal.WordCode

def WordLossEP (w : OctalWord) :=
  EventuallyPeriodic (fun n => game (parse w) n=0)

end StopOctal.WordCode

namespace StopOctal.Second
open Binary Effective WordCode Raw

def language (b : Bits) := ∃ w : OctalWord, emit w=b ∧ WordLossEP w

theorem on_word (w : OctalWord) : language (emit w) ↔ WordLossEP w := by
  constructor
  · rintro ⟨v,hv,h⟩; exact emit_injective hv ▸ h
  · exact fun h => ⟨w,rfl,h⟩

def aligned (b : Bits) := 3*(b.length/3)=b.length

theorem parse_language (b : Bits) : language b ↔ aligned b ∧ WordLossEP (unemit b) := by
  constructor
  · rintro ⟨w,rfl,hw⟩
    rw [roundtrip]
    exact ⟨by unfold aligned; rw [emit_len]; omega,hw⟩
  · rintro ⟨hb,hw⟩
    unfold aligned at hb
    exact ⟨unemit b,by rw [take_valid,hb,List.take_length],hw⟩

/-- Valid for arbitrary sequences, including sequences of propositions. -/
theorem common_witness {A : Type} (f : Nat → A) :
    EventuallyPeriodic f ↔ ∃ k, 0<k ∧ PeriodFrom f k k := by
  constructor
  · rintro ⟨T,p,hp,h⟩
    refine ⟨p*(T+1),Nat.mul_pos hp (Nat.succ_pos _),?_⟩
    intro n hn
    have ht : T≤n := Nat.le_trans (Nat.le_succ T)
      (Nat.le_trans (Nat.le_mul_of_pos_left _ hp) hn)
    have he (i : Nat) : f n=f (n+p*i) := by
      induction i with
      | zero => simp
      | succ i ih =>
        rw [Nat.mul_succ,←Nat.add_assoc]
        exact ih.trans (h _ (by omega))
    exact he _
  · rintro ⟨k,hk,h⟩
    exact ⟨k,k,hk,h⟩

def naming (x : Bits × Nat) := arg x.1 x.2

def violates (x : Bits × Nat) (n : Nat) :=
  !(decide (3*(x.1.length/3)=x.1.length)) || !(decide (0<x.2)) ||
    (decide (x.2≤n) &&
      !(decide (decide (game (parse (unemit x.1)) n=0) =
                decide (game (parse (unemit x.1)) (n+x.2)=0))))

theorem clarity (w : Bits) (k n : Nat) :
    violates (w,k) n≠true ↔ aligned w ∧ 0<k ∧
      (k≤n → (game (parse (unemit w)) n=0)=(game (parse (unemit w)) (n+k)=0)) := by
  simp [violates,aligned,Ne,not_and,and_assoc,Nat.pos_iff_ne_zero]

theorem exceeds : ∃ T : Binary.Program, ∀ w k,
    Accepts T (arg w k) ↔ ∃ n, violates (w,k) n=true := by
  have h : Computes (inputCtx naming) (fun p => pair p.1 (num p.2)) := input_value naming
  have hw : Computes (stageCtx naming) (fun p => p.1.1) := (first_pair h).lift num 1
  have hk : Number (stageCtx naming) (fun p => p.1.2) := (second_pair h).lift num 1
  have hn : Number (stageCtx naming) Prod.snd := current _ _ _
  have hl := Source.length_bits hw
  have hu := Ground.usable hw
  have ha : Gets (stageCtx naming)
      (fun p => decide (game (parse (unemit p.1.1)) p.2=0)) :=
    (Ground.game_ready hu hn).equals (numer _ 0)
  have hb : Gets (stageCtx naming)
      (fun p => decide (game (parse (unemit p.1.1)) (p.2+p.1.2)=0)) :=
    (Ground.game_ready hu (hn.add hk)).equals (numer _ 0)
  have hv := (((numer _ 3).mul (Ground.third hl)).equals hl).neg
  obtain ⟨T,hT⟩ := search naming violates
    ((hv.disj hk.positive.neg).disj ((hk.le hn).conj (ha.equals hb).bool.neg))
  exact ⟨T,fun w k => hT (w,k)⟩

theorem upper : SigmaTwo language := by
  obtain ⟨T,hT⟩ := exceeds
  refine ⟨T,fun w => ?_⟩
  rw [parse_language,WordLossEP,common_witness]
  constructor
  · rintro ⟨hw,k,hk,h⟩
    refine ⟨k,fun ha => ?_⟩
    obtain ⟨n,hn⟩ := (hT w k).mp ha
    exact (clarity w k n).mpr ⟨hw,hk,h n⟩ hn
  · rintro ⟨k,hk⟩
    have h (n : Nat) := (clarity w k n).mp (fun he => hk ((hT w k).mpr ⟨n,he⟩))
    exact ⟨(h 0).1,k,(h 0).2.1,fun n => (h n).2.2⟩

end StopOctal.Second

