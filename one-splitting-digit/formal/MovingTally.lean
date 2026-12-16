import MovingSchedules

/-! An effective counting procedure agrees exactly with support size.
The proof does not assume that the support is finite. -/
namespace Moving
open StopOctal Binary Effective

def hits (b : Nat → Bool) : Nat → Nat
  | 0 => 0
  | t+1 => hits b t + (if b t then 1 else 0)

def before (b : Nat → Bool) (t : Nat) := fun n => n < t ∧ b n=true

namespace Hits

theorem rising (b : Nat → Bool) : Rising (hits b) := by
  intro i j hij
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le hij
  clear hij
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih => rw [←Nat.add_assoc,hits];omega

theorem ready {p : Test} (h : Checks p) : Ready (fun w => hits (p w)) := by
  intro X C w t hw ht
  apply Ground.rec_number ht (fun x => hits (p (w x)))
    (fun x i z => z + (if p (w x) i then 1 else 0)) (numer C 0)
  · intro r _
    have hz : Number (C.extend (prodCode num num) r) (fun y => y.2.2) := current_value C num r
    exact hz.add (Boolean.ite num (u:=fun _ => 1) (v:=fun _ => 0)
      (h (hw.lift (prodCode num num) r) (current_count C num r)) (numer _ _) (numer _ _))
  · intro x i; rfl

theorem lower (b : Nat → Bool) (t : Nat) : (size (before b t)).has (hits b t) := by
  induction t with
  | zero => exact (size _).zero
  | succ t ih =>
    rw [hits]
    split
    · rename_i he
      obtain ⟨f,hf,hs⟩ := ih
      let m := hits b t
      refine ⟨fun i => if i<m then f i else t,?_,?_⟩
      · intro i hi
        change i<m+1 at hi
        dsimp only
        split
        · rename_i h
          have hz := hf i h
          exact ⟨Nat.lt_succ_of_lt hz.1,hz.2⟩
        · exact ⟨Nat.lt_succ_self _,he⟩
      · intro i j hij hj
        change j<m+1 at hj
        have hi : i<m := by omega
        dsimp only
        rw [ite_eq_left hi]
        split
        · rename_i h
          exact hs i j hij h
        · exact (hf i hi).1
    · rw [Nat.add_zero]
      exact packing_mono (fun n h => ⟨Nat.lt_succ_of_lt h.1,h.2⟩) ih

theorem upper (b : Nat → Bool) (t k : Nat) (h : (size (before b t)).has k) : k≤hits b t := by
  induction t generalizing k with
  | zero =>
    by_cases e : k=0
    · omega
    obtain ⟨f,hf,_⟩ := h
    have := (hf 0 (by omega)).1
    omega
  | succ t ih =>
    obtain ⟨f,hf,hs⟩ := h
    rw [hits]
    cases k with
    | zero => omega
    | succ k =>
      by_cases e : b t=true
      · have h1 : (size (before b t)).has k := by
          refine ⟨f,?_,fun i j hij hj => hs i j hij (by omega)⟩
          intro i hi
          have hl := hs i k hi (by omega)
          have := (hf k (by omega)).1
          exact ⟨by omega,(hf i (by omega)).2⟩
        rw [ite_eq_left e]
        have := ih k h1
        omega
      · have h1 : (size (before b t)).has (k+1) := by
          refine ⟨f,?_,hs⟩
          intro i hi
          obtain ⟨hl,hb⟩ := hf i hi
          have hne : f i ≠ t := fun q => e (q ▸ hb)
          exact ⟨by omega,hb⟩
        rw [ite_eq_right e]
        exact ih _ h1

theorem exact_count (b : Nat → Bool) :
    Count.sup (hits b)=size (fun n => b n=true) := by
  apply Count.ext
  intro k
  constructor
  · rintro ⟨t,ht⟩
    exact (size _).down ht (packing_mono (fun _ e => e.2) (lower b t))
  · rintro ⟨f,hf,hs⟩
    refine ⟨f (k-1)+1,upper _ _ _ ⟨f,?_,hs⟩⟩
    intro i hi
    refine ⟨?_,hf i hi⟩
    by_cases e : i=k-1
    · rw [e];omega
    · have := hs i (k-1) (by omega) (by omega)
      omega

theorem final (b : Nat → Bool) (t : Nat) (h : ∀ i, t≤i → b i≠true) :
    size (fun n => b n=true)=Count.of (hits b t) := by
  apply Count.ext
  intro k
  constructor
  · rintro ⟨f,hf,hs⟩
    exact upper b t k ⟨f,fun i hi =>
      ⟨Nat.lt_of_not_ge (fun e => h _ e (hf i hi)),hf i hi⟩,hs⟩
  · intro hk
    exact (size _).down hk (packing_mono (fun _ e => e.2) (lower b t))

end Hits

def tally (p : Test) (h : Checks p) : Counter :=
  ⟨fun w => hits (p w),Hits.ready h,fun _ => rfl,fun _ => Hits.rising _⟩

theorem tally_total {p : Test} (h : Checks p) (w : Bits) :
    (tally p h).total w = size (fun n => p w n=true) := Hits.exact_count _

end Moving
