import MovingUniversal
import MovingDegree

/-! A literal residue tag modulo three puts three complete sets on
one progression, without supposing any hierarchy fact outside Lean. -/
namespace Moving.Degrees
open StopOctal Binary Effective
open StopOctal.Transducer (SigmaOne SigmaTwo ReducesTo OneComplete TwoComplete)
open StopOctal.Second.Universal (unrank rank_unrank unrank_ready unrank_rank)

abbrev tag (w : Bits) (i : Nat) := rankBits w % 3=i
def base (w : Bits) := unrank (rankBits w/3)
def attach (i : Nat) (w : Bits) := unrank (3*rankBits w+i)

theorem tagging (i : Nat) {X : Type} {C : Context X} {w : X → Bits} (h : Computes C w) :
    Boolean C (fun x => decide (tag (w x) i)) := by
  apply ((h.rank.sub ((numer _ 3).mul (Ground.third h.rank))).equals (numer C i)).eq
  intro x
  dsimp only [tag]
  rw [Nat.mod_def]

theorem untag {X : Type} {C : Context X} {w : X → Bits} (h : Computes C w) :
    Computes C (fun x => base (w x)) := unrank_ready (Ground.third h.rank)

theorem attach_ready (i : Nat) : Transducer.Computes (attach i) :=
  Transducer.of_effective (unrank_ready
    (((numer _ 3).mul (input_value (id : Bits → Bits)).rank).add (numer _ i)))

theorem attached {i : Nat} (hi : i<3) (w : Bits) :
    tag (attach i w) i ∧ base (attach i w)=w := by
  unfold tag base attach
  rw [rank_unrank, show (3*rankBits w+i)/3=rankBits w by omega,unrank_rank]
  exact ⟨by omega,rfl⟩

def zero (A : Bits → Prop) (w : Bits) := tag w 0 ∧ A (base w)
def join (A B : Bits → Prop) (i : Nat) (w : Bits) := zero A w ∨ (tag w i ∧ B (base w))

variable {A B : Bits → Prop}

theorem zero_complete (h : OneComplete A) : OneComplete (zero A) := by
  apply hard_one h
  · refine ⟨attach 0,attach_ready _,fun w => ?_⟩
    obtain ⟨h0,e⟩ := attached (by decide : 0<3) w
    simp only [zero,iff_true_intro h0,e,true_and]
  · obtain ⟨p,hp,e⟩ := checked_one.mp h.1
    refine checked_one.mpr ⟨fun w t => decide (tag w 0) && p (base w) t,
      fun hw ht => (tagging 0 hw).conj (hp (untag hw) ht),fun w => ?_⟩
    simp [zero,e]

theorem join_complete (h : OneComplete A) (hb : TwoComplete B)
    {i : Nat} (h0 : 0<i) (hi : i<3) : TwoComplete (join A B i) := by
  apply hard_two hb
  · refine ⟨attach i,attach_ready _,fun w => ?_⟩
    obtain ⟨ht,e⟩ := attached hi w
    have hz : ¬tag (attach i w) 0 := fun r => Nat.ne_of_gt h0 (ht.symm.trans r)
    simp only [join,zero,hz,iff_true_intro ht,e,false_and,false_or,true_and]
  · obtain ⟨p,hp,e⟩ := checked_two.mp (Transducer.promotes h.1).1
    obtain ⟨q,hq,f⟩ := checked_two.mp hb.1
    let m := fun w k t => (decide (tag w 0) && p (base w) k t) ||
      (decide (tag w i) && q (base w) k t)
    refine checked_two.mpr ⟨m,fun hw hk ht =>
      ((tagging 0 hw).conj (hp (untag hw) hk ht)).disj
        ((tagging i hw).conj (hq (untag hw) hk ht)),fun w => ?_⟩
    by_cases z : tag w 0
    · have nz : ¬tag w i := fun r => Nat.ne_of_gt h0 (r.symm.trans z)
      simp [m,join,zero,iff_true_intro z,nz,e]
    · by_cases y : tag w i
      · simp [m,join,zero,z,iff_true_intro y,f]
      · simp [m,join,zero,z,y]

theorem triple_source :
    ∃ A B D, Admissible A B D ∧ OneComplete A ∧ TwoComplete B ∧ TwoComplete D := by
  obtain ⟨A,hA⟩ := complete_source_one
  obtain ⟨B,hB⟩ := complete_source_two
  have h := zero_complete hA
  have i := join_complete hA hB (i:=1) (by decide) (by decide)
  have j := join_complete hA hB (i:=2) (by decide) (by decide)
  exact ⟨_,_,_,⟨h.1,i.1,j.1,fun _ e => ⟨.inl e,.inl e⟩⟩,h,i,j⟩

def allComplete (G : Family) := OneComplete (fun w => EP (SG G w)) ∧
  TwoComplete (fun w => Bounded (SG G w)) ∧ TwoComplete (fun w => EP (Loss (SG G w)))

theorem joint_complete {L : Line} (h : Implements L) :
    ∃ a, allComplete (L.family (code a)) := by
  obtain ⟨A,B,D,h1,h2,h3,h4⟩ := triple_source
  obtain ⟨a,ha⟩ := h.prescribe h1
  have a1 : (fun w => EP (SG (L.family (code a)) w))=A := funext fun w => propext (ha.sg w)
  have a2 : (fun w => Bounded (SG (L.family (code a)) w))=B := funext fun w => propext (ha.bounded w)
  have a3 : (fun w => EP (Loss (SG (L.family (code a)) w)))=D := funext fun w => propext (ha.outcome w)
  exact ⟨a,by rw [allComplete,a1,a2,a3];exact ⟨h2,h3,h4⟩⟩

theorem a_noncomputable_degree {L : Line} (h : Implements L)
    (h0 : PeriodFrom L.reference 0 L.a.C) :
    ∃ X a, OneComplete X ∧ Single.Witness L a X ∧
      OneComplete (OnsetSet (L.family (code a))) ∧ ¬Single.Dominated (L.family (code a)) := by
  obtain ⟨X,hX⟩ := complete_source_one
  have nonempty : ∃ w, X w := by
    apply Classical.byContradiction
    intro e
    exact hX.2.1 (checked_one.mpr ⟨fun _ _ => true,fun _ _ => bool _ _,
      fun w => iff_of_true (fun q => e ⟨w,q⟩) ⟨0,rfl⟩⟩)
  have proper : ∃ w, ¬X w := by
    apply Classical.byContradiction
    intro e
    exact hX.2.1 (checked_one.mpr ⟨fun _ _ => false,fun _ _ => bool _ _,
      fun w => iff_of_false (fun q => e ⟨w,q⟩) (by simp)⟩)
  obtain ⟨a,ha,hce,hd,_,hu⟩ := Single.degree h h0 hX.1 nonempty proper
  exact ⟨X,a,hX,ha,hard_one hX hd hce,hu hX.2.1⟩

end Moving.Degrees
