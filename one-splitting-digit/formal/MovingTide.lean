import MovingStrokeRestricted

/-! Only the firing condition on a marked column, not the numerical
high label.  Must is the pair of compulsory seeds; Allowed includes
subsequent repeats of an already propagating pair. -/
namespace Moving.AddressBook
open Moving.Addr Moving.Early Moving.Uniform

def ignition (I : Ink) (i : Nat) : Mark → Prop
  | .Z => I.bit 0 (i+19*I.s)
  | .U k => I.bit k (i+18*I.s)
  | .T k => I.bit k (i+14*I.s)
  | .K k l => both (I.bit k) (I.bit l) (i+27*I.s)
  | .B k l => both (I.bit k) (I.bit l) (i+14*I.s)
  | .S _ | .R _ => I.record (i+10*I.s)
  | _ => False

def active (I : Ink) (z : Mark) (i j : Nat) : Prop :=
  match paired z with
  | some (u,_) => Live (u*I.s) i j
  | none =>
    match singles z with
    | some (u,_) => (j=0 ∧ i=u*I.s) ∨ (j=2 ∧ i=1 ∧ ∃ k,z=.pX k)
    | none => j=0 ∧ ignition I i z

def plug (z : Mark) (i j : Nat) := (∃ k,z=.pX k) ∧ i=1 ∧ j=1

def allowed (I : Ink) (z : Mark) (i j : Nat) := active I z i j ∨ plug z i j

def seeds (q i j : Nat) := (j=0 ∧ i=q) ∨ (j=2 ∧ i=q+1)

def must (I : Ink) (z : Mark) (i j : Nat) : Prop :=
  match paired z with
  | some (u,_) => seeds (u*I.s) i j
  | none => allowed I z i j

variable {n i j k l a b u v x : Nat} {z : Mark} {I : Ink}

theorem pulse_fires (I : Ink) (z : Mark) (i : Nat) (hl : l<4) :
    4≤I.pulse z i l ↔ ignition I i z := by
  cases z <;> simp only [Ink.pulse,ignition] <;> try exact ⟨Nat.not_le_of_gt hl,False.elim⟩
  all_goals unfold dropInk;split
  all_goals first | (rename_i h;exact ⟨fun _ => h,fun _ => by first | omega | (split <;> omega)⟩) | (rename_i h;exact ⟨fun w => False.elim (by omega),fun w => False.elim (h w)⟩)

theorem stripe_fires (I : Ink) (z : Mark) (i j : Nat) (hj : j≤2) (hl : l<4) :
    4≤I.stripe z i j l ↔ active I z i j := by
  unfold active
  split
  · rename_i u v h
    constructor
    · simp only [Ink.stripe,h]
      unfold Ink.pairInk
      have hh : z.ground.toNat<4 := by have := z.ground_range;omega
      unfold Live
      split
      · split <;> omega
      · split
        · split
          · exact fun e => False.elim ((Nat.not_le_of_gt hh) e)
          · omega
        · omega
    · exact I.active h _ 
  · rename_i h
    split
    · rename_i u v q
      simp only [Ink.stripe,h,q]
      have hv := single_high q
      split
      · rename_i e;exact ⟨fun _ => e,fun _ => hv⟩
      · rename_i e;exact ⟨fun b => False.elim (by omega),fun w => False.elim (e w)⟩
    · rename_i q
      simp only [Ink.stripe,h,q]
      by_cases eq : j=0
      · rw [ite_eq_left eq,and_iff_right eq,pulse_fires _ _ _ hl]
      · rw [ite_eq_right eq];omega

theorem active.index (h : active I z i j) : j=0 ∨ j=2 := by
  unfold active at h;split at h
  · unfold Live at h;omega
  · split at h <;> omega

theorem allowed.bound (h : allowed I z i j) : j≤2 := by
  rcases h with h|h
  · have := h.index;omega
  · have := h.2.2;omega

theorem must.allowed (h : must I z i j) : allowed I z i j := by
  unfold must at h
  split at h
  · rename_i u v q
    left;simp only [active,q];unfold Live;unfold seeds at h;omega
  · exact h

structure Coherent (n : Nat) (I : Ink) : Prop extends Awake I where
  copy : ∀ b,I.bit (chosen n b)=I.record

theorem coherent {ι : Type} {D : Design ι} {K : Fabric D}
    (A : Catalogue.Index K.erase (K.raise false) (K.raise true))
    {V : K.κ → Sig} {s β L : Nat}
    (h : Switch.Solves (27*s) L (atBias β K.program) V) : Coherent A.n (system A s V) := by
  refine ⟨awake A h,?_⟩
  intro b
  cases b
  · rw [show chosen A.n false=A.atGate true (K.raise false) from A.first.symm,selected];rfl
  · rw [show chosen A.n true=A.atGate true (K.raise true) from A.second.symm,selected]
    change V (K.raise true)=V (K.raise false)
    funext w
    apply propext
    rw [h,h]
    unfold Switch.fired
    rw [atBias,atBias,K.same]

end Moving.AddressBook
