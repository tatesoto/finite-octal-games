import MarkedPatterns
import TransducerClass

/-! Put a complete predicate on the last cell before each positive
square. At all other cells retain a universal computable word.
Only a single total query to the old predicate is needed. -/

namespace StopOctal.Marked
open Binary WordCode Effective Second.Universal

namespace Dense
def tag (k : Nat) := k*k+2*k

theorem tag_next (k : Nat) : tag k+1=(k+1)*(k+1) := by
  rw [tag,Nat.mul_succ (k+1) k,Nat.succ_mul k k]
  omega

theorem tag_ge (k : Nat) : k≤tag k := by unfold tag;omega

theorem tag_lt {j k : Nat} (h : j<k) : tag j < k*k := by
  have := Nat.mul_self_le_mul_self (show j+1≤k by omega)
  rw [←tag_next] at this
  exact this

theorem tag_inj {j k : Nat} (h : tag j=tag k) : j=k := by
  rcases Nat.lt_trichotomy j k with hj|hj|hj
  · have := tag_lt hj
    unfold tag at *;omega
  · exact hj
  · have := tag_lt hj
    unfold tag at *;omega

def pull (n : Nat) (w : Bits) : Nat → Bits
  | 0 => w
  | m+1 => if n=tag m then unrank m else pull n w m

theorem pull_at (k : Nat) (w : Bits) {m : Nat} (h : k<m) :
    pull (tag k) w m=unrank k := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases he : k=m
    · subst m
      rw [pull,ite_eq_left rfl]
    · rw [pull,ite_eq_right (fun ht => he (tag_inj ht)),ih (by omega)]

theorem pull_else (n : Nat) (w : Bits) (m : Nat) (h : ∀ i, n≠tag i) :
    pull n w m=w := by
  induction m with
  | zero => rfl
  | succ m ih => rw [pull,ite_eq_right (h m),ih]

def read (yes no : Bits) (n : Nat) :=
  pull n (if UniversalWord.probe n then yes else no) (n+1)

def write (w : Bits) := unrank (tag (rankBits w))
def decodeWord (yes no w : Bits) := read yes no (rankBits w)
def language (A : Bits → Prop) (yes no p : Bits) := A (decodeWord yes no p)

theorem inverse (yes no w : Bits) : decodeWord yes no (write w)=w := by
  rw [decodeWord,write,rank_unrank,read,pull_at _ _ (by have := tag_ge (rankBits w);omega),
    unrank_rank]

theorem letter (yes no w : Bits) {i : Nat} (hi : i<w.length) :
    read yes no (rankBits w*rankBits w+i) = if w[i] then yes else no := by
  have h := UniversalWord.length_bound w
  have hn : ∀ j, rankBits w*rankBits w+i ≠ tag j := by
    intro j
    by_cases hj : j<rankBits w
    · have := tag_lt hj;omega
    · have := Nat.mul_self_le_mul_self (Nat.le_of_not_gt hj)
      unfold tag;omega
  rw [read,pull_else _ _ _ hn,UniversalWord.probe_letter _ hi]

variable {X : Type} {C : Context X} {m n : X → Nat}

theorem tag_ready (hn : Number C n) : Number C (fun x => tag (n x)) :=
  (hn.mul hn).add ((numer _ 2).mul hn)

theorem read_ready (yes no : Bits) (hn : Number C n) :
    Computes C (fun x => read yes no (n x)) := by
  let z := fun x => if UniversalWord.probe (n x) then yes else no
  let s := fun (x : X) (i : Nat) (u : Bits) =>
    if decide (n x=tag i) then unrank i else u
  have hz : Computes C z :=
    (UniversalWord.probe_ready hn).cond (constant _ yes) (constant _ no)
  have hs : ∀ k, C.size≤k →
      Computes (C.extend (prodCode num (id : Bits → Bits)) k)
        (fun p => s p.1 p.2.1 p.2.2) := by
    intro k _
    have hu : Number (C.extend (prodCode num (id : Bits → Bits)) k) (fun p => n p.1) :=
      hn.weaken (extends_old _ _ _)
    have hi := current_count C (id : Bits → Bits) k
    exact (hu.equals (tag_ready hi)).cond (unrank_ready hi) (current_value C id k)
  have h := primitive (id : Bits → Bits) (z:=z) (s:=s) hn.inc hz hs
  apply h.eq
  intro x
  have hh (k : Nat) : recur (z x) (s x) k=pull (n x) (z x) k := by
    induction k with
    | zero => rfl
    | succ i ih => rw [recur,ih];simp only [s,decide_eq_true_eq,pull]
  exact hh (n x+1)

theorem encode_ready : Transducer.Computes write :=
  Transducer.of_effective (unrank_ready (tag_ready (input_value (id : Bits → Bits)).rank))

theorem decode_ready (yes no : Bits) : Transducer.Computes (decodeWord yes no) :=
  Transducer.of_effective (read_ready yes no (input_value (id : Bits → Bits)).rank)

theorem full {A : Bits → Prop} {yes no : Bits} (hy : A yes) (hn : ¬A no) :
    FullStride (fun n => language A yes no (unrank n)) 1 := by
  refine ⟨by decide,fun w B => ?_⟩
  let t := w ++ List.replicate B false
  have ht : t.length=w.length+B := by simp [t]
  have hb := UniversalWord.length_bound t
  have hs := UniversalWord.square_ge (rankBits t)
  refine ⟨rankBits t*rankBits t,by omega,fun i hi => ?_⟩
  dsimp only [language,decodeWord]
  rw [rank_unrank,Nat.one_mul,letter _ _ t (by omega),show t[i]'(by omega)=w[i] from
    List.getElem_append_left hi]
  cases w[i] <;> simp [hy,hn]

open Transducer
variable {A B L : Bits → Prop}

theorem preimage (ha : SigmaTwo A) (h : ReducesTo B A) : SigmaTwo B := by
  obtain ⟨p,hp,hh⟩ := ha
  obtain ⟨f,hf,he⟩ := h
  have h1 := fields (input_value (id : Bits → Bits))
  have h2 := fields h1.1
  have hm := ((hf.apply h2.1).pair h2.2).pair h1.2
  refine ⟨fun w => p (pair (pair (f (base (base w))) (num (stageNo (base w)))) (num (stageNo w))),
    of_effective (Transducer.Computes.apply hp hm),fun w => (he w).trans ((hh _).trans ?_)⟩
  simp only [(decode_arg (pair w (num _)) _).1,(decode_arg (pair w (num _)) _).2,
    (decode_arg w _).1,(decode_arg w _).2]

theorem compose (hf : ReducesTo A B) (hg : ReducesTo B L) : ReducesTo A L := by
  obtain ⟨f,hf,he⟩ := hf
  obtain ⟨g,hg,hh⟩ := hg
  exact ⟨_,hg.comp hf,fun w => (he w).trans (hh _)⟩

theorem compl (h : ReducesTo A B) : ReducesTo (fun w => ¬A w) (fun w => ¬B w) := by
  obtain ⟨f,hf,he⟩ := h
  exact ⟨f,hf,fun w => not_congr (he w)⟩

theorem transport (ha : TwoComplete A) (ab : ReducesTo A B) (ba : ReducesTo B A) :
    TwoComplete B := by
  apply complete_two
  · intro L
    rw [ha.2.2.2.2 L]
    exact ⟨fun h => compose h ab,fun h => compose h ba⟩
  · exact fun h => ha.2.1 (preimage h (compl ab))

theorem forward (A : Bits → Prop) (yes no : Bits) :
    ∀ w, A w ↔ language A yes no (write w) := by
  intro w;rw [language,inverse]

theorem backward (A : Bits → Prop) (yes no : Bits) :
    ReducesTo (language A yes no) A := ⟨_,decode_ready yes no,fun _ => Iff.rfl⟩

theorem has_yes (h : ¬SigmaOne A) : ∃ w, A w := by
  apply Classical.byContradiction
  intro hn
  apply h
  refine ⟨fun _ => false,of_effective (constant _ [false]),fun w => ?_⟩
  simp [show ¬A w from fun hw => hn ⟨w,hw⟩]

theorem complete (ha : TwoComplete A) (yes no : Bits) :
    TwoComplete (language A yes no) :=
  transport ha ⟨_,encode_ready,forward _ yes no⟩ (backward A yes no)

end Dense

open Transducer

theorem dense_transfer {A : Bits → Prop} (ha : SigmaTwo A)
    {yes no : Bits} (hy : A yes) (hn : ¬A no) :
    ∃ (B : Bits → Prop) (f : Bits → Bits), SigmaTwo B ∧ Transducer.Computes f ∧
      (∀ w, A w ↔ B (f w)) ∧ FullStride (fun n => B (unrank n)) 1 :=
  ⟨_,_,Dense.preimage ha (Dense.backward A yes no),Dense.encode_ready,
    Dense.forward _ yes no,Dense.full hy hn⟩

theorem dense_complete {A : Bits → Prop} (hA : TwoComplete A) :
    ∃ B, TwoComplete B ∧ FullStride (fun n => B (unrank n)) 1 := by
  obtain ⟨yes,hy⟩ := Dense.has_yes hA.2.2.1
  obtain ⟨no,hn⟩ := Dense.has_yes hA.2.2.2.1
  exact ⟨_,Dense.complete hA yes no,Dense.full hy hn⟩

theorem dense_windows {A : Bits → Prop} (hA : TwoComplete A) :
    ∃ B, TwoComplete B ∧
      (∀ L K, DistinctWindows (fun n => B (unrank n)) L K (2^L)) ∧
      ¬EventuallyPeriodic (fun n => B (unrank n)) := by
  obtain ⟨B,hB,h⟩ := dense_complete hA
  exact ⟨B,hB,fun L K => by simpa only [Nat.div_one] using h.windows L K,h.nonperiodic⟩

end StopOctal.Marked
