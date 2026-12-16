import Std

/-! Exact separation by signed digits. We use integer linear functionals
    rather than maps with finite support; the norm bound is retained as
    an operator inequality. The argument needs no choice of coefficients
    or small-board enumeration. -/
namespace Octal.Binary.Short

variable {ι : Type}

abbrev Form (ι : Type) := (ι → Int) → Int

structure Norm (N : Nat) (F : Form ι) : Prop where
  add : ∀ f g, F (fun i => f i + g i) = F f + F g
  mul : ∀ (c : Int) f, F (fun i => c * f i) = c * F f
  bound : ∀ f (B : Int), 0 ≤ B → (∀ i, -B ≤ f i ∧ f i ≤ B) →
    -((N:Int)*B) ≤ F f ∧ F f ≤ (N:Int)*B

namespace Norm

variable {F G : Form ι} {N M : Nat}

theorem atom (i : ι) : Norm 1 (fun x : ι → Int => x i) := by
  refine ⟨fun _ _ => rfl, fun _ _ => rfl, ?_⟩
  intro f B _ h
  simpa using h i

theorem null : Norm 0 (fun _ : ι → Int => 0) := by
  constructor <;> intros <;> simp

theorem inc (h : Norm N F) (e : N ≤ M) : Norm M F := by
  refine ⟨h.add,h.mul,?_⟩
  intro f B p g
  have r := h.bound f B p g
  have t := Int.mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr e) p
  omega

theorem plus (h : Norm N F) (j : Norm M G) :
    Norm (N+M) (fun v => F v + G v) := by
  constructor
  · intro f g
    rw [h.add,j.add]; omega
  · intro c f
    rw [h.mul,j.mul,Int.mul_add]
  · intro f B p g
    have a := h.bound f B p g
    have b := j.bound f B p g
    rw [Int.natCast_add,Int.add_mul]
    omega

theorem minus (h : Norm N F) (j : Norm M G) :
    Norm (N+M) (fun v => F v - G v) := by
  constructor
  · intro f g
    rw [h.add,j.add]; omega
  · intro c f
    rw [h.mul,j.mul,Int.mul_sub]
  · intro f B p g
    have a := h.bound f B p g
    have b := j.bound f B p g
    rw [Int.natCast_add,Int.add_mul]
    omega

theorem zero (h : Norm N F) : F (fun _ => 0) = 0 := by
  have g := h.bound (fun _ => 0) 0 (by decide) (by simp)
  omega

end Norm

def cent (i : Nat) : Int := ((100^i : Nat) : Int)

theorem cent_pos (i : Nat) : 0 < cent i :=
  Int.ofNat_lt.mpr (Nat.pow_pos (by decide))

theorem cent_mono {i j : Nat} (h : i ≤ j) : cent i ≤ cent j :=
  Int.ofNat_le.mpr (Nat.pow_le_pow_right (by decide) h)

theorem cent_succ (i : Nat) : cent (i+1) = 100*cent i := by
  rw [cent,cent,Nat.pow_succ,Nat.mul_comm,Int.natCast_mul]
  rfl

def chunk (σ : ι → Nat) (j : Nat) (i : ι) : Int :=
  if j ≤ σ i then cent (σ i-j) else 0

def unit (σ : ι → Nat) (j : Nat) (i : ι) : Int :=
  if σ i = j then 1 else 0

private theorem digit (σ : ι → Nat) (j : Nat) :
    chunk σ j = fun i => unit σ j i + 100 * chunk σ (j+1) i := by
  funext i
  by_cases e : σ i = j
  · simp [chunk,unit,e,cent,show ¬ j+1 ≤ j by omega]
  by_cases b : j < σ i
  · have r : σ i-j = (σ i-(j+1))+1 := by omega
    rw [chunk,unit,chunk,ite_eq_right e,ite_eq_left (show j ≤ σ i by omega),
      ite_eq_left (show j+1 ≤ σ i by omega),r,cent_succ,Int.zero_add]
  · simp [chunk,unit,e,show ¬ j ≤ σ i by omega,show ¬ j+1 ≤ σ i by omega]

variable {F : Form ι} {σ : ι → Nat} {l : Nat}

private theorem digits (h : Norm 38 F) (h₀ : F (fun i => cent (σ i)) = 0) (j : Nat) :
    F (unit σ j) = 0 := by
  have step (k : Nat) (g : F (chunk σ k) = 0) :
      F (unit σ k) = 0 ∧ F (chunk σ (k+1)) = 0 := by
    rw [digit σ k,h.add,h.mul] at g
    have he := h.bound (unit σ k) 1 (by decide) (by
      intro i; unfold unit; split <;> decide)
    omega
  have rep (k : Nat) : F (chunk σ k) = 0 := by
    induction k with
    | zero => unfold chunk; simpa using h₀
    | succ k ih => exact (step k ih).2
  exact (step j (rep j)).1

private theorem slice {u : ι → Int} (inj : ∀ i j, σ i = σ j → i=j) (k : Nat) :
    ∃ c : Int, (fun i => if k ≤ σ i then u i else 0) =
      (fun i => c * unit σ k i + (if k+1 ≤ σ i then u i else 0)) := by
  have witness : ∃ c, ∀ i, σ i=k → u i=c := by
    by_cases e : ∃ i, σ i=k
    · obtain ⟨i,hi⟩ := e
      exact ⟨u i,fun j hj => congrArg u (inj j i (hj.trans hi.symm))⟩
    · exact ⟨0,fun i hi => False.elim (e ⟨i,hi⟩)⟩
  obtain ⟨c,hc⟩ := witness
  refine ⟨c,?_⟩
  funext i
  unfold unit
  split <;> split <;> split <;> simp_all only [Int.mul_one,Int.mul_zero] <;>
    first | omega | rw [hc i (by omega)];omega

/-- Base-100 powers separate all 38-bounded forms, on any bounded
    injection of symbols into natural-number places. -/
theorem cent_separates (h : Norm 38 F) (inj : ∀ i j, σ i = σ j → i=j)
    (top : ∀ i, σ i ≤ l) (h₀ : F (fun i => cent (σ i)) = 0) : ∀ u, F u = 0 := by
  intro u
  have cut (k : Nat) : F u = F (fun i => if k ≤ σ i then u i else 0) := by
    induction k with
    | zero => simp
    | succ k ih =>
      obtain ⟨c,hc⟩ := slice (u:=u) inj k
      rw [ih,hc,h.add,h.mul,digits h h₀ k,Int.mul_zero,Int.zero_add]
  have e : (fun i => if l+1 ≤ σ i then u i else 0) = (fun _ => 0) := by
    funext i
    exact ite_eq_right (by have := top i;omega)
  rw [cut (l+1),e,h.zero]

end Octal.Binary.Short
