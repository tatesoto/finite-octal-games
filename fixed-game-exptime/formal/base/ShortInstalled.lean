import ShortGap

/-! Ordinary wires and the programmable one-heap digit. All distances
    use the actual integer addresses, including both exceptional shifts. -/
namespace Octal.Binary.Short.Board.Timing.Numerical
open Literal
variable (w : Nat)

def BoundedWire (x : Int) : Prop :=
  removal w < x ∧ x < 3*(origin w*(layout w).C) ∧ x%2=1

theorem take_valid (s t : Port w) (hs : ordinary w s=true) (ht : t≠.key .master) :
    wire (lane w .U s).tag (lane w .X t).tag=true := by
  rw [lane_tag,lane_tag,wire]
  have h := (no_master w t).mpr ht
  unfold ordinary at hs
  rw [h,hs]
  simp

theorem fire_valid (s t : Port w) (hs : isPrimary w s=true) (ht : t≠.key .master) :
    wire (lane w .T s).tag (lane w .Y t).tag=true := by
  rw [lane_tag,lane_tag,wire,(no_master w t).mpr ht]
  simpa [isPrimary] using hs

theorem add_valid (s : Port w) (j : A w) (t : Port w) (ht : t≠.key .master) :
    wire (joinSite w s j).tag (lane w .Y t).tag=true := by
  rw [lane_tag]
  simp [joinSite,sumSite,wire,(no_master w t).mpr ht]

theorem take_bounds (s t : Port w) (hs : ordinary w s=true)
    (ht : t≠.key .master) (ord : index w s ≤ index w t) :
    BoundedWire w (takeWire w s t) := by
  have f := (frame w).scale
  have h := origin_span w
  have e := offset_bounds w (lane_legal w .U s) (lane_legal w .X t)
    (take_valid w s t hs ht) 0 ⟨0,by simp⟩ (by omega) (by omega)
    (.inl (take_gap w s t hs ht ord))
  rw [Int.add_zero] at e
  exact e

theorem fire_bounds (s t : Port w) (u : Int) (hs : isPrimary w s=true)
    (ht : t≠.key .master) (ord : s=.key .master ∨ index w s < index w t)
    (lo : 0≤u) (hi : u≤origin w) :
    BoundedWire w (fireWire w s t u) := by
  have p := (frame w).scale.2.1
  have q := Int.le_of_lt p
  have h := Int.mul_nonneg lo q
  exact offset_bounds w (lane_legal w .T s) (lane_legal w .Y t)
    (fire_valid w s t hs ht) _ (period_offset w u) (by omega)
    (Int.mul_le_mul_of_nonneg_right hi q) (.inl (fire_gap w s t hs ht ord))

theorem add_bounds (s : Port w) (j : A w) (t : Port w) (_hs : isPrimary w s=true)
    (ht : t≠.key .master) : BoundedWire w (addWire w s j t) := by
  have f := (frame w).scale
  have h := origin_span w
  exact offset_bounds w (join_legal w s j) (lane_legal w .Y t)
    (add_valid w s j t ht) (origin w*(layout w).C) (period_offset w (origin w)) (by omega)
    (Int.le_refl _) (.inr rfl)

theorem master_bounds : BoundedWire w (masterWire w) := by
  have f := (frame w).scale
  have p := (frame w).pos
  have h := origin_span w
  have t := master_times w
  have e := offset_bounds w (lane_legal w .U (.key .master))
    (lane_legal w .X (.key .master)) rfl (-(layout w).C+2*(layout w).R)
    ⟨-(periodIndex w+1)+2,by rw [Int.add_mul,Int.neg_mul,←span]⟩
    (by omega) (by omega) (.inl (by omega))
  have a : masterWire w = addr w (lane w .X (.key .master))+
      (-(layout w).C+2*(layout w).R)-addr w (lane w .U (.key .master)) := by
    unfold masterWire takeWire
    omega
  rw [a]
  exact e

theorem twin_bounds (t : Port w) (ht : t≠.key .master) :
    BoundedWire w (twinWire w t) := by
  have f := (frame w).scale
  have p := (frame w).pos
  have h := origin_span w
  have e := offset_bounds w (lane_legal w .T (.key .master)) (lane_legal w .Y t)
    (fire_valid w _ _ rfl ht) (-2*(layout w).R) ⟨-2,rfl⟩ (by omega)
    (by omega) (.inl (fire_gap w _ _ rfl ht (.inl rfl)))
  unfold twinWire
  rw [Int.neg_mul,←Int.sub_eq_add_neg] at e
  exact e

def selector (t : Port w) (τ : Nat) : Int :=
  fireWire w (.key .master) t (((τ:Int)-1)*origin w)

theorem selector_bounds (t : Port w) (τ : Nat) (ht : t≠.key .master) (st : 32≤τ) :
    3*(origin w*(layout w).C)<selector w t τ ∧ (selector w t τ)%2=1 := by
  have e := fire_bounds w (.key .master) t 0 rfl ht (.inl rfl)
    (by decide) (by have := origin_size w;omega)
  have f := (frame w).scale
  have h := origin_span w
  have v : 0 < fireWire w (.key .master) t 0 := by
    have := e.1
    have := (frame w).pos
    omega
  have he : selector w t τ = fireWire w (.key .master) t 0 +
      ((τ:Int)-1)*(origin w*(layout w).C) := by
    unfold selector fireWire
    rw [Int.mul_assoc, Int.zero_mul]
    omega
  have hu := Int.mul_le_mul_of_nonneg_right (show (3:Int) ≤ (τ:Int)-1 by omega)
    (show 0≤origin w*(layout w).C by omega)
  have hm : (((τ:Int)-1)*(origin w*(layout w).C))%2=0 := by
    rw [span,Int.mul_emod,Int.mul_emod (origin w),Int.mul_emod (periodIndex w+1),
      (layout w).r_even]
    simp
  rw [he]
  have := e.2.2
  omega

/-- The envelope for ordinary long wire lengths; the programmable final
    digit is deliberately not included. -/
inductive Installed : Int → Prop
  | take (s t : Port w) (hs : ordinary w s=true) (ht : t≠.key .master)
      (ord : index w s ≤ index w t) : Installed (takeWire w s t)
  | fire (s t : Port w) (u : Int) (hs : isPrimary w s=true) (ht : t≠.key .master)
      (ord : s=.key .master ∨ index w s < index w t)
      (lo : 0≤u) (hi : u≤origin w) : Installed (fireWire w s t u)
  | add (s : Port w) (j : A w) (t : Port w) (hs : isPrimary w s=true)
      (ht : t≠.key .master) : Installed (addWire w s j t)
  | master : Installed (masterWire w)
  | twin (t : Port w) (ht : t≠.key .master) : Installed (twinWire w t)

theorem installed_bounds (t : Int) : Installed w t → BoundedWire w t := by
  intro ht
  cases ht with
  | take s t hs ht ord => exact take_bounds w s t hs ht ord
  | fire s t u hs ht ord lo hi => exact fire_bounds w s t u hs ht ord lo hi
  | add s j t hs ht => exact add_bounds w s j t hs ht
  | master => exact master_bounds w
  | twin t ht => exact twin_bounds w t ht

theorem selector_eq (t : Port w) (τ : Nat) :
    selector w t τ = fireWire w (.key .master) t 0 +
      ((τ:Int)-1)*(origin w*(layout w).C) := by
  unfold selector fireWire
  rw [Int.mul_assoc, Int.zero_mul]
  omega

end Octal.Binary.Short.Board.Timing.Numerical

