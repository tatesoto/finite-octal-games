import XCarryGrid
import XThreshold

/-! Recognition of the ordinary and shifted diagonals of the two-power grid in §5.1. -/
namespace FixedOctal.Pack

theorem digits_inj {p q : Point} {n : Nat} (l : Bdd p n) (r : Bdd q n)
    (h : ∀ j,j<n → digits p j=digits q j) : p=q := by
  have eq (j : Nat) (hj : j<n) : bit p.i j=bit q.i j ∧ bit p.j j=bit q.j j ∧ bit p.r j=bit q.r j := by
    have a := bit_bound p.i j
    have b := bit_bound p.j j
    have c := bit_bound p.r j
    have d := bit_bound q.i j
    have e := bit_bound q.j j
    have f := bit_bound q.r j
    have g := h j hj
    unfold digits at g
    have k := seperate3 (x:=bit p.i j-bit q.i j)
      (y:=bit p.j j-bit q.j j) (z:=bit p.r j-bit q.r j)
      (by omega) (by omega) (by omega) (by omega)
    omega
  have a := eval_eq 2 n (fun j h => (eq j h).1)
  have b := eval_eq 2 n (fun j h => (eq j h).2.1)
  have c := eval_eq 2 n (fun j h => (eq j h).2.2)
  rw [eval_two l.1,eval_two r.1] at a
  rw [eval_two l.2.1,eval_two r.2.1] at b
  rw [eval_two l.2.2,eval_two r.2.2] at c
  cases p;cases q;simp at *;omega

theorem grid_inj {p q : Point} (h : grid p=grid q) : p=q := by
  obtain ⟨n,l,r,_⟩ := liftBdd p q 0
  rw [grid_eq l,grid_eq r] at h
  refine digits_inj l r (eval_inj (B:=64) (n:=n) (by decide) (fun j _ => ?_) (by omega))
  have a := bit_bound p.i j
  have b := bit_bound p.j j
  have c := bit_bound p.r j
  have d := bit_bound q.i j
  have e := bit_bound q.j j
  have f := bit_bound q.r j
  unfold digits
  omega

theorem spread_pow (k : Nat) : spread (2^k)=64^k := by
  induction k with
  | zero => rw [Nat.pow_zero,Int.pow_zero,spread_step,bit_first];simp [spread_zero]
  | succ k ih =>
    conv => lhs; rw [Nat.pow_succ,spread_step,bit_first]
    rw [Nat.mul_mod_left,Int.natCast_zero,Int.zero_add,
        Nat.mul_div_cancel (2^k) (by decide : 0<2),ih,Int.pow_succ,Int.mul_comm]

def powerPair (i j : Nat) : Int := 64^i+4*64^j

theorem pair_grid (i j : Nat) :
    grid ⟨2^i,2^j,0⟩=powerPair i j+1 := by
  simp only [grid,powerPair,spread_pow,spread_zero,Int.mul_zero,Int.add_zero]
  omega

theorem pair_inj {i j a b : Nat} (h : powerPair i j=powerPair a b) : i=a ∧ j=b := by
  have q : grid ⟨2^i,2^j,0⟩=grid ⟨2^a,2^b,0⟩ := by rw [pair_grid,pair_grid,h]
  have v := grid_inj q
  have u : (2:Nat)^i=2^a ∧ (2:Nat)^j=2^b := by simpa using v
  exact ⟨(Nat.pow_right_inj (by decide : 1<(2:Nat))).mp u.1,
    (Nat.pow_right_inj (by decide : 1<(2:Nat))).mp u.2⟩

theorem diagLine (i j : Nat) :
    (∃ h, powerPair i j=5*64^h) ↔ i=j := by
  constructor
  · rintro ⟨h,e⟩
    have u : powerPair i j=powerPair h h := by rw [e];unfold powerPair;omega
    obtain ⟨rfl,rfl⟩ := pair_inj u
    rfl
  · rintro rfl
    exact ⟨i,by unfold powerPair;omega⟩

theorem offsetLine (c i j : Nat) :
    (∃ h, powerPair i j=(64^c+4)*64^h) ↔ i=j+c := by
  have eq (h : Nat) : (64^c+4)*64^h=powerPair (h+c) h := by
    unfold powerPair
    rw [Int.pow_add,Int.add_mul,Int.mul_comm (64^c)]
  constructor
  · rintro ⟨h,e⟩
    rw [eq] at e
    obtain ⟨a,b⟩ := pair_inj e
    omega
  · intro h
    exact ⟨j,by rw [eq,h]⟩

/-- All addresses from a positive diagonal coordinate have the claimed expansion. -/
theorem observed_pair {i j r k : Nat}
    (h : grid ⟨i,j,r⟩=1+5*64^k+16*spread r) : i=2^k ∧ j=2^k := by
  have e : grid ⟨i,j,r⟩=grid ⟨2^k,2^k,r⟩ := by
    rw [h]
    simp [grid,spread_pow]
    omega
  have t := grid_inj e
  simpa using t

end FixedOctal.Pack

