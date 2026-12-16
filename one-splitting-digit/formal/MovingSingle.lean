import MovingOnset

/-! One optional late discrepancy. Its presence carries exactly one
membership bit but its position can encode an arbitrarily late onset. -/
namespace Moving
open StopOctal Binary Effective

def point (B : Prop) : Count where
  has k := k≤1 ∧ (0<k → B)
  zero := ⟨by decide,fun e => False.elim (by omega)⟩
  down := by
    rintro i j h ⟨hl,hb⟩
    exact ⟨by omega,fun e => hb (by omega)⟩

theorem point_finite (B : Prop) : (point B).finite := ⟨1,fun _ h => h.1⟩

theorem point_present {B : Prop} {P : Nat → Prop} (h : size P=point B) :
    B ↔ ∃ n, P n := by
  constructor
  · intro e
    have h1 : (size P).has 1 := by rw [h];exact ⟨by decide,fun _ => e⟩
    obtain ⟨f,hf,_⟩ := h1
    exact ⟨f 0,hf 0 (by decide)⟩
  · rintro ⟨n,hn⟩
    have h1 : (size P).has 1 :=
      ⟨fun _ => n,fun _ _ => hn,fun i j hij hj => False.elim (by omega)⟩
    rw [h] at h1
    exact h1.2 (by decide)

theorem point_separate {B : Prop} {P : Nat → Prop} (h : size P=point B)
    {i j : Nat} (hi : P i) (hj : P j) (lt : i<j) : False := by
  have h2 : (size P).has 2 := by
    refine ⟨fun k => if k=0 then i else j,?_,?_⟩
    · intro k _
      dsimp only
      split <;> assumption
    · intro l m hl hm
      rw [show l=0 by omega,show m=1 by omega]
      exact lt
  rw [h] at h2
  exact Nat.not_succ_le_self 1 h2.1

namespace Single

def quota (p : Test) (w : Bits) (t : Nat) :=
  if decide (0<t) && reached p w (t-1) then 1 else 0

theorem counter (p : Test) (h : Checks p) :
    ∃ f : Counter, ∀ w, f.total w=point (∃ i, p w i=true) := by
  have hm (w : Bits) : Rising (quota p w) := by
    intro i j hij
    unfold quota
    split
    · rename_i he
      obtain ⟨hi,hf⟩ := Bool.and_eq_true _ _ |>.mp he
      have hi' := of_decide_eq_true hi
      have hj : reached p w (j-1)=true := by
        unfold reached
        rw [Cut.stays (t:=i-1) hf (by omega)]
        exact hf
      simp [show 0<j by omega,hj]
    · exact Nat.zero_le _
  have hr : Ready (quota p) := by
    intro X C w n hw hn
    exact Boolean.ite num (u:=fun _ => 1) (v:=fun _ => 0)
      (hn.positive.conj (reached_check h hw hn.pred)) (numer _ _) (numer _ _)
  let a : Counter := ⟨quota p,hr,fun w => rfl,hm⟩
  refine ⟨a,fun w => Count.ext (fun k => ?_)⟩
  change (∃ i, k≤quota p w i) ↔ k≤1 ∧ (0<k → ∃ i, p w i=true)
  constructor
  · rintro ⟨i,hi⟩
    unfold quota at hi
    split at hi
    · rename_i he
      exact ⟨hi,fun _ => ⟨_,(Bool.and_eq_true _ _ |>.mp he).2⟩⟩
    · exact ⟨by omega,fun e => False.elim (by omega)⟩
  · rintro ⟨hk,he⟩
    by_cases h0 : 0<k
    · obtain ⟨i,hi⟩ := he h0
      have e : reached p w i=true := Cut.found hi (Nat.le_refl _)
      exact ⟨i+1,by simp [quota,e,hk]⟩
    · exact ⟨0,by omega⟩

theorem prescription {X : Bits → Prop} (h : Transducer.SigmaOne X) :
    Prescribable (fun _ => False) (fun _ => Count.of 0) (fun w => point (X w)) := by
  obtain ⟨p,hp,e⟩ := checked_one.mp h
  obtain ⟨f,hf⟩ := counter p hp
  have hj : Joint (fun _ => False) (fun _ => Count.of 0) (fun w => point (X w)) :=
    ⟨fun _ _ => false,fun _ _ => 0,fun _ _ => 0,fun _ _ => bool _ false,
      fun _ _ => numer _ 0,fun _ _ => numer _ 0,by simp,by simp⟩
  obtain ⟨hc,hl,hr⟩ := synchronized.mp hj
  let z : Counter := ⟨fun _ _ => 0,fun _ _ => numer _ 0,fun _ => rfl,
    fun _ _ _ _ => Nat.le_refl _⟩
  exact ⟨hc,⟨z,fun w => z.reached (t:=0) (fun _ _ => rfl)⟩,
    ⟨f,fun w => by dsimp only;rw [hf,e]⟩,hl,hr⟩

structure Witness (L : Line) (a : Nat) (X : Bits → Prop) : Prop where
  nonperiodic : ∀ w, ¬EP (SG (L.family (code a)) w)
  bounded : ∀ w, (∀ n, SG (L.family (code a)) w n≤L.a.floor) ∧
    ∃ n, SG (L.family (code a)) w n=L.a.floor
  least : ∀ w, Least (Loss (SG (L.family (code a)) w)) L.a.C
  erased : ∀ w n, diff L.reference (Loss (SG (L.family (code a)) w))
    (L.cutoffAt (code a) w) n → L.reference n ∧ ¬Loss (SG (L.family (code a)) w) n
  exact : ∀ w, size (diff L.reference (Loss (SG (L.family (code a)) w))
    (L.cutoffAt (code a) w))=point (X w)

theorem realize {L : Line} {X : Bits → Prop} (h : Implements L)
    (he : Transducer.SigmaOne X) : ∃ a, Witness L a X := by
  obtain ⟨p,ha,hu,hv⟩ := exact_plan.mpr (prescription he)
  obtain ⟨a,hp⟩ := h p
  refine ⟨a,fun w hg => (ha w).mp ((hp w).sg.mp hg),fun w => ?_,fun w => ?_,
    fun w => (hp w).erased,fun w => (hp w).losses.trans (hv w)⟩
  · simpa only [Line.G,Line.family,SG,Nat.mul_zero,Nat.add_zero] using (hp w).height.exact (hu w)
  · exact (hp w).least_loss ((hp w).outcome.mpr (by rw [hv];exact point_finite _))

end Single
end Moving
