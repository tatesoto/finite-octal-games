import MovingSingle

/-! Many-one degrees of onset sets. For computable families, `Moving.onset_ce`
gives the upper bound. Conversely, `degree` realizes every nontrivial c.e.
degree under `Implements` and periodicity of the reference sequence from
index zero. Total one-head transducers compute the reductions. -/
namespace Moving.Single
open StopOctal Binary Effective
open StopOctal.Transducer (ReducesTo)

variable {X : Bits → Prop} {T : Bits → Nat} {p : Nat → Prop} {G : Family}
  {c : Nat}

/-- Only the post-cutoff region is allowed at most one discrepancy.
No bound on the number of earlier discrepancies is needed. -/
structure Promise (G : Family) (p : Nat → Prop) (T : Bits → Nat) (c : Nat)
    (X : Bits → Prop) : Prop where
  emits : Emits G
  time : Scalar T
  positive : 0<c
  reference : PeriodFrom p 0 c
  period : ∀ w, Per (Loss (SG G w)) c
  one : ∀ w, size (diff p (Loss (SG G w)) (T w))=point (X w)

theorem Promise.late (h : Promise G p T c X) (w : Bits) (k : Nat) :
    Late (Loss (SG G w)) k ↔ ∃ n, diff p (Loss (SG G w)) k n :=
  late_diff (T:=T w) h.positive h.reference (h.period w)
    (by rw [h.one w]; exact point_finite _) k

theorem Promise.direct (h : Promise G p T c X) : ReducesTo X (OnsetSet G) := by
  apply (Transducer.reduction_iff _ _).mpr
  refine ⟨fun w => pair w (num (T w)),
    (input_value id).pair (h.time (input_value id)),fun w => ?_⟩
  dsimp only
  rw [coded_onset,h.late]
  exact point_present (h.one w)

def reverseMap (b : Test) (T : Bits → Nat) (yes no w : Bits) (k : Nat) :=
  if seek b w k (T w) then yes else if seek b w (T w) k then no else w

theorem reverse_ready {b : Test} (hb : Checks b) (ht : Scalar T) (yes no : Bits) :
    Computes (inputCtx id)
      (fun z => reverseMap b T yes no (Transducer.base z) (Transducer.stageNo z)) := by
  obtain ⟨hw,hk⟩ := Transducer.fields (input_value (id : Bits → Bits))
  exact (seek_ready hb hw hk (ht hw)).cond (constant _ _)
    ((seek_ready hb hw (ht hw) hk).cond (constant _ _) hw)

theorem reverse_iff {b : Test} (w : Bits) (k : Nat) {yes no : Bits}
    (hy : X yes) (hn : ¬X no)
    (he : size (Tail (T w) (fun n => b w n=true))=point (X w)) :
    (∃ n, k≤n ∧ b w n=true) ↔ X (reverseMap b T yes no w k) := by
  unfold reverseMap
  split
  · rename_i h
    obtain ⟨i,_,hi,e⟩ := (seek_iff _ _ _ _).mp h
    exact iff_of_true ⟨i,hi,e⟩ hy
  · rename_i a
    split
    · rename_i h
      obtain ⟨i,hi,ht,ha⟩ := (seek_iff _ _ _ _).mp h
      apply iff_of_false _ hn
      rintro ⟨j,hj,hb⟩
      exact point_separate he (i:=i) (j:=j) ⟨ht,ha⟩ ⟨by omega,hb⟩ (by omega)
    · rename_i d
      rw [point_present he]
      constructor
      · rintro ⟨i,hi,e⟩
        exact ⟨i,Nat.le_of_not_lt fun lt => a ((seek_iff _ _ _ _).mpr ⟨i,lt,hi,e⟩),e⟩
      · rintro ⟨i,hi,e⟩
        exact ⟨i,Nat.le_of_not_lt fun lt => d ((seek_iff _ _ _ _).mpr ⟨i,lt,hi,e⟩),e⟩

theorem Promise.reverse (h : Promise G p T c X)
    {yes no : Bits} (hy : X yes) (hn : ¬X no) : ReducesTo (OnsetSet G) X := by
  obtain ⟨r,hr,he⟩ := Reference.effective (show EP p from ⟨0,c,h.positive,h.reference⟩)
  let b := mark G r (fun _ => 0)
  have hb : Checks b := mark_checked h.emits hr (fun _ => numer _ 0)
  have desc (w : Bits) (k : Nat) :
      diff p (Loss (SG G w)) k = Tail k (fun n => b w n=true) := by
    unfold b
    rw [mark_iff G he]
    ext n
    simp [Tail,diff]
  apply (Transducer.reduction_iff _ _).mpr
  refine ⟨_,reverse_ready hb h.time yes no,fun z => ?_⟩
  rw [OnsetSet,h.late,desc]
  exact reverse_iff _ _ hy hn (by rw [←desc,h.one])

def Dominated (G : Family) :=
  ∃ B : Bits → Nat, Scalar B ∧ ∀ w, Starts (Loss (SG G w)) (B w)

/-- A computable upper bound on onsets would give a finite membership
test, so even the complement of X would be c.e. -/
theorem Promise.forces (h : Promise G p T c X) (hd : Dominated G) :
    Transducer.SigmaOne (fun w => ¬X w) := by
  obtain ⟨B,hb,hs⟩ := hd
  obtain ⟨r,hr,he⟩ := Reference.effective (show EP p from ⟨0,c,h.positive,h.reference⟩)
  let b := mark G r T
  have hm : Checks b := mark_checked h.emits hr h.time
  have test (w : Bits) : X w ↔ seek b w 0 (B w)=true := by
    rw [point_present (h.one w),seek_iff]
    change (∃ n, diff p (Loss (SG G w)) (T w) n) ↔ _
    have de : diff p (Loss (SG G w)) (T w) = (fun i => b w i=true) := (mark_iff G he T w).symm
    constructor
    · rintro ⟨n,hn⟩
      have lt : n<B w := Nat.lt_of_not_ge fun e =>
        ((h.late w (B w)).mpr ⟨n,e,hn.2⟩) (hs w)
      exact ⟨n,lt,Nat.zero_le _,congrFun de n ▸ hn⟩
    · rintro ⟨n,_,_,hn⟩; exact ⟨n,(congrFun de n).symm ▸ hn⟩
  apply checked_one.mpr
  refine ⟨fun w _ => !seek b w 0 (B w),
    fun hw _ => (seek_ready hm hw (numer _ 0) (hb hw)).neg,fun w => ?_⟩
  simp [test]

theorem degree {L : Line} (h : Implements L) (h0 : PeriodFrom L.reference 0 L.a.C)
    (he : Transducer.SigmaOne X) (hy : ∃ w, X w) (hn : ∃ w, ¬X w) :
    ∃ a, Witness L a X ∧ Transducer.SigmaOne (OnsetSet (L.family (code a))) ∧
      ReducesTo X (OnsetSet (L.family (code a))) ∧ ReducesTo (OnsetSet (L.family (code a))) X ∧
      (¬Transducer.SigmaOne (fun w => ¬X w) → ¬Dominated (L.family (code a))) := by
  obtain ⟨a,ha⟩ := realize h he
  obtain ⟨y,ey⟩ := hy
  obtain ⟨n,en⟩ := hn
  have u : Promise (L.family (code a)) L.reference (L.cutoffAt (code a)) L.a.C X :=
    ⟨L.emit (code_affine a),L.cutoff_ready (code_affine a),L.a.pos,h0,
      fun w => (ha.least w).1,ha.exact⟩
  exact ⟨a,ha,onset_ce u.emits u.period,u.direct,u.reverse ey en,mt u.forces⟩

end Moving.Single
