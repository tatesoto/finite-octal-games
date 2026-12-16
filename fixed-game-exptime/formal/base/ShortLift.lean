import ShortProbe

/-! Universal consequences of the local tests. No bound at all on the
    alphabet sizes P and A is used, and these types need not be inhabited. -/

namespace Octal.Binary.Short.Board

variable {P A : Type}

theorem correct_of_needs {q : Op} {x y : Shape} {v : Nat}
    (h : Needs q x y v) : correctLow q x y v = true := by
  cases h with
  | base hn =>
    have h := (Bool.and_eq_true _ _).mp (single_ok x)
    simpa [hn] using h.1
  | hh h =>
    exact List.all_eq_true.mp ((Bool.and_eq_true _ _).mp (pair_ok x y)).1 v h
  | hl h =>
    exact List.all_eq_true.mp ((Bool.and_eq_true _ _).mp (pair_ok x y)).2 v h
  | witnessAt h =>
    have h' := List.all_eq_true.mp ((Bool.and_eq_true _ _).mp (single_ok x)).2 _ h
    exact ((Bool.and_eq_true _ _).mp h').2

theorem witness_unmarked {x y : Shape} {s : Nat} (h : (y,s) ∈ witness x) :
    marked (Op.partner.point probe x y) = false := by
  have h' := List.all_eq_true.mp ((Bool.and_eq_true _ _).mp (single_ok x)).2 _ h
  simpa using ((Bool.and_eq_true _ _).mp h').1

/-- Use the numerical bit *only* on even forms. The bit at an odd form
    is prescribed by its phase, not by the choice of J. -/
def rendered (p u z : Int) : Nat :=
  if (p%2).toNat = 0 then 2*evenBit z
  else if (u%20000).toNat < 10000 then 1 else 3

def Demanded (p u z : Int) (v : Nat) : Prop :=
  z ≠ 0 ∧ (p%2).toNat = v%2 ∧ v = rendered p u z ∧ v < 4 ∧
    (v = 1 → 0 < u%20000 ∧ u%20000 < 10000) ∧
    (v = 3 → 10000 < u%20000 ∧ u%20000 < 20000)

private theorem unpack {p u z : Int} {v : Nat}
    (h : (z != 0 && (p%2).toNat == v%2 &&
      (if (p%2).toNat == 0 then v == 2*evenBit z
       else if v == 1 then 0 < (u%20000).toNat && (u%20000).toNat < 10000
       else v == 3 && 10000 < (u%20000).toNat && (u%20000).toNat < 20000)) = true) :
    Demanded p u z v := by
  simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at h
  refine ⟨h.1.1,h.1.2,?_⟩
  unfold rendered
  have hh : evenBit z < 2 := Nat.mod_lt _ (by decide : 0 < 2)
  rcases h with ⟨⟨_,hp⟩,h⟩
  by_cases h₀ : (p%2).toNat = 0
  · simp [h₀] at h ⊢
    omega
  · by_cases h₁ : v = 1
    · simp [h₀,h₁] at h ⊢
      omega
    · simp [h₀,h₁] at h ⊢
      split <;> omega

theorem finite_demands {q : Op} {x y : Shape} {v : Nat} (h : Needs q x y v) :
    Demanded (q.point par x y) (q.point phase x y) (q.point probe x y) v :=
  unpack (correct_of_needs h)

structure Claim (P A : Type) where
  q : Op
  x : Mark P A
  y : Mark P A
  v : Nat
  hx : legal x
  hy : legal y
  need : Needs q x.tag y.tag v

def Claim.form (c : Claim P A) := c.q.form c.x c.y

def Claim.atTint (c : Claim P A) (t : Tint) : Int :=
  c.form t.fixed (fun _ => t.prim) (fun _ => t.aux)

theorem Claim.small (c : Claim P A) (t : Tint) :
    c.atTint t = c.q.point t c.x.tag c.y.tag := c.q.point_eq c.hx c.hy t

theorem Claim.valid (c : Claim P A) :
    Demanded (c.atTint par) (c.atTint phase) (c.atTint probe) c.v := by
  rw [c.small par,c.small phase,c.small probe]
  exact finite_demands c.need

/-- Every required column comes from a nonzero formal expression. -/
theorem Claim.nonzero (c : Claim P A) : ¬ ∀ v p a, c.form v p a = 0 := by
  intro h
  exact c.valid.1 (h _ _ _)

/-- The central consistency theorem. Equal formal expressions cannot
    receive conflicting values, regardless of the number of gates. -/
theorem Claim.consistent (c d : Claim P A) (h : ∀ v p a, c.form v p a = d.form v p a) :
    c.v = d.v := by
  rw [c.valid.2.2.1,d.valid.2.2.1]
  unfold Claim.atTint
  rw [h,h,h]

end Octal.Binary.Short.Board
