import MovingUpper

/-! Exact fallback search b_t used in the joint-classification proof.
The effective estimates are total, not just externally decidable. -/
namespace Moving
open StopOctal Binary Effective

abbrev Rising (f : Nat → Nat) := ∀ {i j}, i≤j → f i≤f j

theorem Rising.stop {f : Nat → Nat} (h : Rising f) {b : Nat}
    (hb : ∀ i, f i≤b) : ∃ t, ∀ i, t≤i → f i=f t := by
  induction b with
  | zero => exact ⟨0,fun i _ => by have := hb i; have := hb 0; omega⟩
  | succ b ih =>
    by_cases hit : ∃ i, f i=b+1
    · obtain ⟨i,e⟩ := hit
      exact ⟨i, fun j hj => Nat.le_antisymm (e.symm ▸ hb j) (h hj)⟩
    · exact ih (fun i => by
        have e : f i ≠ b+1 := fun he => hit ⟨i,he⟩
        have := hb i
        omega)

namespace Candidates

def step (q : Nat → Bool) (i z : Nat) :=
  if q i && decide (i≤z) then i else z
def best (q : Nat → Bool) (d : Nat) (l : List Nat) := l.foldr (step q) d

theorem spec (q : Nat → Bool) (d : Nat) (l : List Nat) :
    best q d l≤d ∧ (best q d l=d ∨ (best q d l∈l ∧ q (best q d l)=true)) ∧
    ∀ j, j∈l → q j=true → best q d l≤j := by
  induction l with
  | nil => simp [best]
  | cons i l ih =>
    obtain ⟨hd,hh,hl⟩ := ih
    have eq : best q d (i::l)=step q i (best q d l) := rfl
    rw [eq,step]
    split
    · rename_i h
      obtain ⟨e,h1⟩ := Bool.and_eq_true _ _ |>.mp h
      have h2 := of_decide_eq_true h1
      refine ⟨Nat.le_trans h2 hd,.inr ⟨by simp,e⟩,?_⟩
      intro j hj hq
      rcases List.mem_cons.mp hj with rfl|hj
      · exact Nat.le_refl _
      · exact Nat.le_trans h2 (hl j hj hq)
    · rename_i h
      refine ⟨hd,?_,?_⟩
      · exact hh.imp_right fun e => ⟨List.mem_cons_of_mem i e.1,e.2⟩
      intro j hj hq
      rcases List.mem_cons.mp hj with rfl|hj
      · exact Nat.le_of_not_ge fun he => h (by simp [hq,he])
      · exact hl j hj hq

variable {p : Bits → Nat → Nat → Bool}

def good (p : Bits → Nat → Nat → Bool) (w : Bits) (t j : Nat) :=
  !((List.range (t+1)).any fun n => !p w j n)

theorem good_iff (w : Bits) (t j : Nat) :
    good p w t j=true ↔ ∀ n, n≤t → p w j n=true := by
  simp [good,Nat.lt_succ_iff]

def b (p : Bits → Nat → Nat → Bool) (w : Bits) (t : Nat) :=
  best (good p w t) (t+1) (List.range (t+1))

theorem formula (w : Bits) (t : Nat) :
    b p w t≤t+1 ∧
    (b p w t=t+1 ∨ (b p w t≤t ∧ ∀ n, n≤t → p w (b p w t) n=true)) ∧
    ∀ j, j≤t → (∀ n, n≤t → p w j n=true) → b p w t≤j := by
  simpa only [b,List.mem_range,Nat.lt_succ_iff,good_iff] using
    spec (good p w t) (t+1) (List.range (t+1))

theorem mono (p : Bits → Nat → Nat → Bool) (w : Bits) : Rising (b p w) := by
  intro i j hij
  obtain ⟨hi,_,hm⟩ := formula (p:=p) w i
  by_cases lt : b p w j≤i
  · rcases (formula (p:=p) w j).2.1 with he|he
    · omega
    · exact hm _ lt (fun n hn => he.2 n (Nat.le_trans hn hij))
  · omega

theorem bounded (p : Bits → Nat → Nat → Bool) (w : Bits) :
    Bounded (b p w) ↔ ∃ k, ∀ n, p w k n=true := by
  constructor
  · rintro ⟨k,hk⟩
    obtain ⟨t,ht⟩ := Rising.stop (f:=b p w) (mono p w) hk
    refine ⟨b p w t,fun n => ?_⟩
    let j := t+k+n
    have e := ht j (by unfold j;omega)
    rcases (formula (p:=p) w j).2.1 with h|h
    · have := hk j
      unfold j at *
      omega
    · rw [←e]
      exact h.2 n (by unfold j;omega)
  · rintro ⟨k,hk⟩
    refine ⟨k,fun t => ?_⟩
    obtain ⟨h,_,hm⟩ := formula (p:=p) w t
    by_cases h1 : k≤t
    · exact hm k h1 (fun n _ => hk n)
    · omega

theorem ready (hp : DoubleChecks p) : Ready (b p) := by
  intro X C w t hw ht
  have hl : Gets C (fun x => List.range (t x+1)) := Gets.range (n:=fun x => t x+1) ht.inc
  have h0 : Gets C (fun x => t x+1) := ht.inc
  apply Gets.nat
  apply hl.foldr h0 (fun x => step (good p (w x) (t x)))
  intro Y D f u i z hi hz
  have hh : Gets D (fun x => good p (w (f x)) (t (f x)) (i x)) := by
    have ha := (hl.weaken u).any (fun x n => !p (w (f x)) (i x) n) (by
      intro Z E g v n hn
      exact (hp (hw.weaken (u.trans v)) (hi.weaken v).nat hn.nat).neg)
    exact ha.bool.neg
  exact Boolean.ite num (u:=i) (v:=z) (hh.bool.conj (hi.nat.le hz.nat)) hi.nat hz.nat

/-- Delay by one to start from zero, even when the first fallback is 1. -/
def start (f : NatFn) (w : Bits) (t : Nat) := if 0<t then f w (t-1) else 0
theorem initial (f : NatFn) (w : Bits) : start f w 0=0 := rfl

theorem start_ready {f : NatFn} (h : Ready f) : Ready (start f) := by
  intro X C w t hw ht
  exact Ground.select_nat ht.positive (h hw ht.pred) (numer C 0)

theorem start_mono {f : NatFn} {w : Bits} (h : Rising (f w)) : Rising (start f w) := by
  intro i j hij
  unfold start
  split
  · rename_i hi
    rw [ite_eq_left (show 0<j by omega)]
    exact h (by omega)
  · exact Nat.zero_le _

theorem start_bound (f : NatFn) (w : Bits) : Bounded (start f w) ↔ Bounded (f w) := by
  constructor
  · rintro ⟨b,h⟩
    exact ⟨b,fun t => by simpa [start] using h (t+1)⟩
  · rintro ⟨b,h⟩
    refine ⟨b,fun n => ?_⟩
    unfold start
    split
    · exact h _
    · omega

end Candidates
end Moving
