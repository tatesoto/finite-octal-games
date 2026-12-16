import Neighbors

/-! Exact short-option sets after isolated replacements and five-site
pulses. The only required separation here is one changed site per 64-row.
Different rows in otherwise adjacent groups do not interfere. -/
namespace StopOctal.Short

structure LowChanges (g : Nat → Nat) : Prop where
  column : ∀ m, 2*P ≤ m → g m ≠ background m → Usable m
  unique : ∀ m y, 2*P ≤ m → 2*P ≤ y → g m ≠ background m →
           g y ≠ background y → m/64=y/64 → m=y
  lowered : ∀ m, 2*P ≤ m → g m ≠ background m → g m < S →
             ∃ x, x%64=5 ∧ m=x+A ∧ g m=background x

def Value (g : Nat → Nat) (n z : Nat) : Prop :=
  ∃ m, 0<m ∧ m<n ∧ Shift (n-m) ∧ g m=z

def Erased (g : Nat → Nat) (n z : Nat) : Prop :=
  ∃ x, x%64 = 5 ∧ g x ≠ background x ∧ n=x+A ∧ z=background x

def Inserted (g : Nat → Nat) (n z : Nat) : Prop :=
  ∃ x, x%64 = 5 ∧ g (x+A) = background x ∧ n=x+P+8 ∧ z=background x

theorem short_low_iff {g : Nat → Nat} (hw : LowChanges g) {n z : Nat}
    (hn : 3*P ≤ n) (hz : z<S) :
    Value g n z ↔ (z ≠ background n ∧ ¬Erased g n z) ∨ Inserted g n z := by
  constructor
  · rintro ⟨m,_,hm,hd,hg⟩
    have hb := shift_bounds hd
    have hm0 : 2*P ≤ m := by omega
    by_cases hmn : g m = background m
    · have zz := hmn.symm.trans hg
      refine .inl ⟨fun h => distinct hm hd (zz.trans h),?_⟩
      rintro ⟨x,hx,hx',rfl,rfl⟩
      have hm' := only_source hx hm hd zz
      exact hx' (hm' ▸ hmn)
    · obtain ⟨y,hy,hmy,hgy⟩ := hw.lowered m hm0 hmn (hg ▸ hz)
      have zz := hg.symm.trans hgy
      rw [hmy] at hm hd hgy
      by_cases he : z = background n
      · exact .inr ⟨y,hy,hgy,only_extra hy hm hd (he.symm.trans zz),zz⟩
      refine .inl ⟨he,?_⟩
      rintro ⟨x,_,_,rfl,rfl⟩
      rw [show x+A-(y+A)=x-y by omega] at hd
      exact distinct (show y<x by omega) hd zz.symm
  · rintro (⟨hneq,hgone⟩|⟨x,_,hg,rfl,rfl⟩)
    · obtain ⟨m,hm0,hm,hd,hb⟩ := all_low hn hz hneq
      by_cases he : g m = background m
      · exact ⟨m,by unfold P at *; omega,hm,hd,he.trans hb⟩
      have hc := hw.column m hm0 he
      have hex : ¬(m%64=5 ∧ n=m+A) := fun hu =>
        hgone ⟨m,hu.1,he,hu.2,hb.symm⟩
      obtain ⟨y,hy,hym,hr,hyb,hyn,hyd⟩ := repair hc hm hd hex
      have hyl : 2*P ≤ y := by unfold P at *; omega
      have hye : g y = background y := by
        by_cases hyes : g y = background y
        · exact hyes
        · exact False.elim (hym (hw.unique y m hyl hm0 hyes he hr))
      exact ⟨y,hy,hyn,hyd,hye.trans (hyb.trans hb)⟩
    · refine ⟨x+A,by unfold A; omega,by unfold P A; omega,?_,hg⟩
      rw [show x+P+8-(x+A)=P-A+8 by unfold P A; omega]
      decide

theorem inserted_background {g : Nat → Nat} {n z : Nat}
    (h : Inserted g n z) : z=background n := by
  obtain ⟨x,hc,_,rfl,rfl⟩ := h
  unfold background P H
  omega

theorem erased_not_background {g : Nat → Nat} {n z : Nat}
    (h : Erased g n z) : z≠background n := by
  obtain ⟨x,_,_,rfl,rfl⟩ := h
  exact distinct (by unfold A; omega) (by rw [Nat.add_sub_cancel_left]; decide)

theorem low_holes {g : Nat → Nat} (hw : LowChanges g) {n z : Nat}
    (hn : 3*P ≤ n) (hz : z<S) :
    ¬Value g n z ↔ (z = background n ∧ ¬Inserted g n z) ∨ Erased g n z := by
  rw [short_low_iff hw hn hz]
  by_cases he : z=background n
  · have hne : ¬Erased g n z := fun h => erased_not_background h he
    simp [he] at hne
    simp [he,hne]
  · have hni : ¬Inserted g n z := fun h => he (inserted_background h)
    simp [he,hni]

end StopOctal.Short
