import Std.Tactic

/-! Realizing the even-column lookup table.  No computability or uniqueness of
the asks is required: the only assumption is consistency on each column. -/
namespace FixedOctal.Phase

def page (R x : Int) := (x-1)/R
def column (R x : Int) := (x-1)%R+1
def background (R : Int) (J : Int → Bool) (x : Int) : Nat :=
  (x%2).toNat + 2 * (Bool.xor (decide (page R x%2=1)) (J (column R x))).toNat

theorem column_parity (R x : Int) (he : R%2=0) : column R x % 2=x%2 := by
  have h := Int.emod_add_mul_ediv (x-1) R
  have hz : R * ((x-1)/R) % 2=0 := by rw [Int.mul_emod,he];simp
  unfold column
  omega

theorem background_bound (R : Int) (J : Int → Bool) (x : Int) :
    background R J x<4 ∧ background R J x%2=(x%2).toNat := by
  unfold background
  cases Bool.xor (decide (page R x%2=1)) (J (column R x)) <;> simp <;> omega

structure Demands (R : Int) (ι : Type) where
  addr : ι → Int
  value : ι → Nat
  below : ∀ c, value c < 4
  parity : ∀ c, value c%2 = (addr c%2).toNat
  forbid2 : ∀ c, column R (addr c) ≠ 2
  forbid4 : ∀ c, column R (addr c) ≠ 4
  equal : ∀ c d, column R (addr c) = column R (addr d) → addr c=addr d ∧ value c=value d
  odd : ∀ c, addr c%2=1 → background R (fun _ => false) (addr c)=value c

namespace Demands
variable {R : Int} {ι : Type} (D : Demands R ι)
def desired (c : ι) : Bool :=
  Bool.xor (decide (page R (D.addr c)%2=1)) (decide (2≤D.value c))

noncomputable def choose (j : Int) : Bool := by
  classical
  exact decide (j%2=0 ∧ (j=4 ∨ ∃ c, column R (D.addr c)=j ∧ D.desired c=true))

theorem choose2 : D.choose 2=false := by
  classical
  simp [choose,D.forbid2]

theorem choose4 : D.choose 4=true := by
  classical
  simp [choose]

theorem choose_even {j : Int} (h : D.choose j=true) : j%2=0 := by
  classical
  unfold choose at h
  exact (of_decide_eq_true h).1

theorem exact_choice (c : ι) (he : column R (D.addr c)%2=0) :
    D.choose (column R (D.addr c))=D.desired c := by
  classical
  apply Bool.eq_iff_iff.mpr
  unfold choose
  simp only [decide_eq_true_eq]
  constructor
  · rintro ⟨_,eq|⟨d,hd,h⟩⟩
    · exact False.elim (D.forbid4 c eq)
    · obtain ⟨ha,hv⟩ := D.equal c d hd.symm
      unfold desired at *
      rwa [ha,hv]
  · exact fun h => ⟨he,Or.inr ⟨c,rfl,h⟩⟩

theorem rendered (hR : R%2=0) (c : ι) :
    background R D.choose (D.addr c) = D.value c := by
  have hp := column_parity R (D.addr c) hR
  by_cases ho : D.addr c%2=1
  · have off : D.choose (column R (D.addr c))=false := by
      apply Bool.eq_false_iff.mpr
      intro h
      have := D.choose_even h
      omega
    unfold background
    rw [off]
    exact D.odd c ho
  · have hb := D.below c
    have hr := D.parity c
    unfold background
    rw [D.exact_choice c (by omega)]
    unfold desired
    by_cases v : 2≤D.value c
    · cases decide (page R (D.addr c)%2=1) <;> simp [v] <;> omega
    · cases decide (page R (D.addr c)%2=1) <;> simp [v] <;> omega

theorem exists_colour (hR : R%2=0) : ∃ J : Int → Bool,
    J 2=false ∧ J 4=true ∧ (∀ j,J j=true → j%2=0) ∧
    ∀ c, background R J (D.addr c)=D.value c :=
  ⟨D.choose,D.choose2,D.choose4,fun _ => D.choose_even,D.rendered hR⟩

end Demands
end FixedOctal.Phase

