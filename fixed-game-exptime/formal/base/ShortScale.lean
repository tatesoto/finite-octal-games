import ShortRack
import XLogic

/-! Arithmetic of the repeated clock and Boolean interpretation of an
arbitrary causal Design; clocks begin at a, not at zero. -/
namespace FixedOctal.Board.Compile
open Circuit
open Octal.Binary.Short.Board.Literal

variable {N : Nat} (C : Design N) (τ : Nat) (b : Bool)

def eval (t : Nat) (i : Fin N) : Prop :=
  0<t ∧ match C.gate i with
  | .singleton => t=1
  | .threshold => b=true ∧ τ≤t
  | .nor js => ∀ j∈js, ¬eval t (inc i j)
  | .sum x y => ∃ h l : Fin t,t=h.val+l.val ∧ eval h.val x ∧ eval l.val y
termination_by (t,i.val)
decreasing_by
  · exact Prod.Lex.right _ j.isLt
  · exact Prod.Lex.left _ _ h.isLt
  · exact Prod.Lex.left _ _ l.isLt

theorem eval_eq (t : Nat) (i : Fin N) :
    eval C τ b t i ↔ 0<t ∧ match C.gate i with
      | .singleton => t=1
      | .threshold => b=true ∧ τ≤t
      | .nor js => ∀ j∈js, ¬eval C τ b t (inc i j)
      | .sum x y => ∃ h l : Fin t,t=h.val+l.val ∧ eval C τ b h.val x ∧ eval C τ b l.val y := by
  conv => lhs; rw [eval]

theorem eval_pos (i : Fin N) : Positive (fun t => eval C τ b t i) :=
  fun t h => ((eval_eq C τ b t i).mp h).1

theorem enabled (t : Nat) (i : Fin N) : eval C τ true t i ↔ Circuit.run C τ t i := by
  apply Circuit.unique (P:=eval C τ true) _ (exact_run C τ)
  intro t i
  rw [eval_eq,law]
  cases C.gate i <;> simp

theorem eval_sum {i x y : Fin N} (h : C.gate i=.sum x y) :
    (fun t => eval C τ b t i)=Circuit.sum (fun t => eval C τ b t x) (fun t => eval C τ b t y) := by
  funext t
  apply propext
  rw [eval_eq,h]
  constructor
  · rintro ⟨_,i,j,e,a,b⟩
    exact ⟨i.val,j.val,a,b,e⟩
  · rintro ⟨i,j,u,v,e⟩
    have := eval_pos C τ b x i u
    have := eval_pos C τ b y j v
    exact ⟨by omega,⟨i,by omega⟩,⟨j,by omega⟩,e,u,v⟩

variable (a : Nat)

def domain (a n : Nat) := ∃ t : Nat, a+n=a*t

def high (i : Fin N) (n : Nat) := scaled a (fun t => eval C τ b t i) n

theorem domain_step (ha : 0<a) (n : Nat) :
    domain a n ↔ n=0 ∨ Rack.Sum a (fun t => t=0) (domain a) n := by
  constructor
  · rintro ⟨t,h⟩
    cases t with
    | zero => simp at h;omega
    | succ t =>
      rw [Nat.mul_succ] at h
      by_cases e : t=0
      · subst t; simp at h
        exact .inl (by omega)
      · have d := Nat.mul_le_mul_left a (show 1≤t by omega)
        rw [Nat.mul_one] at d
        exact .inr ⟨0,n-a,by omega,rfl,t,by omega⟩
  · rintro (rfl|⟨i,j,h,rfl,t,e⟩)
    · exact ⟨1,by simp⟩
    · exact ⟨t+1,by rw [Nat.mul_succ];omega⟩

theorem old_enough (ha : 0<a) (hτ : 0<τ) {t n : Nat} (e : a+n=a*t) :
    τ≤t ↔ (τ-1)*a≤n := by
  rw [Nat.mul_comm _ a]
  have v : a*τ=a*(τ-1)+a := by
    have := Nat.mul_succ a (τ-1)
    rwa [Nat.succ_eq_add_one,Nat.sub_add_cancel (by omega : 1≤τ)] at this
  rw [←Nat.mul_le_mul_left_iff ha]
  omega

theorem high_singleton {i : Fin N} (h : C.gate i=.singleton) (n : Nat) :
    high C τ b a i n ↔ n=0 := by
  constructor
  · rintro ⟨t,p,e⟩
    rw [eval_eq,h] at p
    have q : t=1 := p.2
    subst t
    rw [Nat.mul_one] at e
    omega
  · rintro rfl
    exact ⟨1,(eval_eq C τ b _ _).mpr ⟨by decide,by rw [h]⟩,by simp⟩

theorem high_clock (ha : 0<a) (ht : 0<τ) {i : Fin N} (h : C.gate i=.threshold) (n : Nat) :
    high C τ b a i n ↔ domain a n ∧ b=true ∧ (τ-1)*a≤n := by
  constructor
  · rintro ⟨t,p,e⟩
    rw [eval_eq,h] at p
    exact ⟨⟨t,e⟩,p.2.1,(old_enough τ a ha ht e).mp p.2.2⟩
  · rintro ⟨⟨t,e⟩,u,v⟩
    have d := (old_enough τ a ha ht e).mpr v
    exact ⟨t,(eval_eq C τ b _ _).mpr ⟨by omega,by rw [h];exact ⟨u,d⟩⟩,e⟩

theorem high_nor (ha : 0<a) {i : Fin N} {js : List (Fin i.val)} (h : C.gate i=.nor js)
    (n : Nat) :
    high C τ b a i n ↔ domain a n ∧ ∀ j∈js,¬high C τ b a (inc i j) n := by
  constructor
  · rintro ⟨t,p,e⟩
    rw [eval_eq,h] at p
    refine ⟨⟨t,e⟩,?_⟩
    rintro j m ⟨l,f,g⟩
    have q := Nat.eq_of_mul_eq_mul_left ha (e.symm.trans g)
    subst l
    exact p.2 j m f
  · rintro ⟨⟨t,e⟩,f⟩
    have p : 0<t := by
      cases t with
      | zero => rw [Nat.mul_zero] at e;omega
      | succ => omega
    refine ⟨t,(eval_eq C τ b t i).mpr ⟨p,?_⟩,e⟩
    rw [h]
    exact fun j m q => f j m ⟨t,q,e⟩

theorem high_sum (ha : 0<a) {i x y : Fin N} (h : C.gate i=.sum x y) (n : Nat) :
    high C τ b a i n ↔ Rack.Sum a (high C τ b a x) (high C τ b a y) n := by
  unfold high
  rw [eval_sum C τ b h,sum_delay (eval_pos C τ b x) (eval_pos C τ b y) ha]
  unfold Rack.Sum
  constructor
  · rintro ⟨u,v,x,y,e⟩
    exact ⟨u,v,e.symm,x,y⟩
  · rintro ⟨u,v,e,x,y⟩
    exact ⟨u,v,x,y,e.symm⟩

end FixedOctal.Board.Compile

