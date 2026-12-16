import MovingTally

/-! A direct fair solver for one Σ₂ test.  One call to the total
matrix at each step.  State (j,t) means t successive checks of
candidate j have already succeeded.  No search rectangle and no
assumption about external scheduling or evaluation speeds. -/
namespace Moving.Cursor
open StopOctal Binary Effective

abbrev Matrix := Bits → Nat → Nat → Bool

def next (p : Matrix) (w : Bits) (q : Nat × Nat) :=
  if p w q.1 q.2 then (q.1,q.2+1) else (q.1+1,0)

def state (p : Matrix) (w : Bits) : Nat → Nat × Nat
  | 0 => (0,0)
  | i+1 => next p w (state p w i)

def reject (p : Matrix) (w : Bits) (i : Nat) :=
  !(p w (state p w i).1 (state p w i).2)

variable {p : Matrix} {w : Bits}

theorem total (h : DoubleChecks p) : Checks (reject p) := by
  intro X C w t hw ht
  let enc := prodCode num num
  have hu : Computes C (fun x => enc (state p (w x) (t x))) := by
    apply iterate_spec enc ht (fun x => state p (w x)) (fun x => next p (w x))
    · exact (numer _ 0).pair (numer _ 0)
    · intro i _
      have hj : Number (C.extend enc i) (fun y => y.2.1) :=
        first_pair (g:=fun y => num y.2.2) (current C enc i)
      have hk : Number (C.extend enc i) (fun y => y.2.2) :=
        second_pair (f:=fun y : X × (Nat × Nat) => num y.2.1) (current C enc i)
      exact Boolean.ite enc (u:=fun y : X × (Nat × Nat) => (y.2.1,y.2.2+1)) (v:=fun y : X × (Nat × Nat) => (y.2.1+1,0))
        (h (hw.lift enc i) hj hk) (hj.pair hk.inc) (hj.inc.pair (numer _ 0))
    · intro x i; rfl
  exact (h hw (first_pair hu) (second_pair hu)).neg

theorem tally (p : Matrix) (w : Bits) (i : Nat) :
    hits (reject p w) i = (state p w i).1 := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [hits,ih,state,next]
    unfold reject
    cases p w (state p w i).1 (state p w i).2 <;> simp

theorem tested (p : Matrix) (w : Bits) (i : Nat) :
    ∀ k, k<(state p w i).2 → p w (state p w i).1 k=true := by
  induction i with
  | zero => simp [state]
  | succ i ih =>
    rw [state,next]
    split
    · rename_i h
      intro k hk
      simp only at hk ⊢
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk) with e|rfl
      · exact ih k e
      · exact h
    · simp

theorem progress (p : Matrix) (w : Bits) :
    Rising (fun i => (state p w i).1) := by
  intro i j hij
  simp only
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le hij
  clear hij
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    rw [←Nat.add_assoc,state,next]
    split <;> simp only <;> omega

theorem least (p : Matrix) (w : Bits) {b : Nat} (h : ∀ k, p w b k=true) (i : Nat) :
    (state p w i).1≤b := by
  induction i with
  | zero => simp [state]
  | succ i ih =>
    rw [state,next]
    split
    · exact ih
    · rename_i e
      have ne : (state p w i).1≠b := fun eq => e (eq.symm ▸ h _)
      simp only
      omega

theorem stable (p : Matrix) (w : Bits) {b : Nat}
    (h : ∀ i, (state p w i).1≤b) :
    ∃ j, (∀ k, p w j k=true) ∧ ∃ s, ∀ i, s≤i → (state p w i).1=j := by
  obtain ⟨s,hs⟩ := Rising.stop (progress p w) h
  refine ⟨(state p w s).1,?_,s,hs⟩
  have grows (n : Nat) : n≤(state p w (s+n)).2 := by
    induction n with
    | zero => exact Nat.zero_le _
    | succ n ih =>
      have h1 := hs (s+n+1) (by omega)
      have h2 := hs (s+n) (by omega)
      rw [←Nat.add_assoc]
      rw [state,next] at h1 ⊢
      split
      · exact Nat.succ_le_succ ih
      · rename_i bad
        rw [ite_eq_right bad] at h1
        simp only at h1
        omega
  intro k
  have h0 := tested p w (s+(k+1)) k (grows (k+1))
  rw [hs _ (by omega)] at h0
  exact h0

/-- Equality to the least witness, or infinity if there is none. -/
theorem cardinal (p : Matrix) (w : Bits) (b : Nat) :
    size (fun i => reject p w i=true)=Count.of b ↔
    (∀ t, p w b t=true) ∧ ∀ j, (∀ t, p w j t=true) → b≤j := by
  rw [←Hits.exact_count,funext (tally p w)]
  constructor
  · intro h
    have hb (i : Nat) : (state p w i).1≤b := by
      have hh : (Count.sup (fun n => (state p w n).1)).has (state p w i).1 :=
        ⟨i,Nat.le_refl _⟩
      rw [h] at hh
      exact hh
    obtain ⟨j,hj,s,hs⟩ := stable p w hb
    have hm : (Count.sup (fun n => (state p w n).1)).has b := h.symm ▸
      (show (Count.of b).has b from Nat.le_refl _)
    obtain ⟨i,hi⟩ := hm
    have hg := progress p w (show i≤s+i by omega)
    have hr := hs (s+i) (by omega)
    have eq : b=j := by have := hb (s+i); simp only at hi hg;omega
    exact ⟨eq.symm ▸ hj,fun k hk => Nat.le_trans hi (least p w hk i)⟩
  · rintro ⟨hb,hm⟩
    obtain ⟨j,hj,s,hs⟩ := stable p w (least p w hb)
    apply Count.ext
    intro k
    exact ⟨fun ⟨i,hi⟩ => Nat.le_trans hi (least p w hb i),
      fun e => ⟨s,Nat.le_trans (Nat.le_trans (show k≤b from e) (hm j hj))
        (Nat.le_of_eq (hs s (Nat.le_refl _)).symm)⟩⟩

theorem finite (p : Matrix) (w : Bits) :
    (size (fun i => reject p w i=true)).finite ↔ ∃ j, ∀ k, p w j k=true := by
  rw [←Hits.exact_count,funext (tally p w),Count.finite_sup]
  constructor
  · rintro ⟨b,hb⟩
    obtain ⟨j,hj,_⟩ := stable p w hb
    exact ⟨j,hj⟩
  · rintro ⟨j,hj⟩
    exact ⟨j,least p w hj⟩

end Moving.Cursor
