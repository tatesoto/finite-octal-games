import XPolyData

set_option autoImplicit false
namespace FixedOctal.DP
open StopOctal Effective Assembler Listed FixedOctal Bits Cost

variable {X Y : Type} {C : Context X} {s p q z : X → Nat} {u : X → Word}

/-- Carry a previously computed quantity into the body of an iteration,
counting the local variable as well. -/
theorem lifted (h : Poly C s u) (v : Y → Word) :
    Poly (C.extend v C.size) (wt s v) (fun x => u x.1) :=
  (h.lift v C.size).scale (scale_in s v)

theorem halve (l : Local C) (h : PolyN C s p) : PolyN C s (fun x => p x/2) := by
  let code := prodCode Effective.num Effective.num
  have a := Poly.current (C:=C) s code C.size
  have j := a.right
  have inc := j.plus (Poly.numeral _ _ 1)
  let f := fun (_ : X) (i b : Nat) => if 2*b<i then b+1 else b
  have step : PolyN (C.extend code C.size) (wt s code)
      (fun x : X×Nat×Nat => f x.1 x.2.1 x.2.2) := by
    apply (((j.fixed_num_mul 2).lt a.left).ite inc j).eq
    intro x
    by_cases g : 2*x.2.2<x.2.1 <;> simp [f,g]
  refine Poly.primitive (repr:=Effective.num) l h (fun _ i => i/2)
    (Poly.numeral _ _ 0) f step p h.as_num ?_ ?_
  · intro x i
    dsimp only [f]
    split <;> omega
  · intro x i hi
    simp only [Effective.num,List.length_replicate]
    omega

theorem bitAt (l : Local C) (h : PolyN C s p) (j : PolyN C s q) :
    PolyB C s (fun x => (p x).testBit (q x)) := by
  let V := fun (x : X) (i : Nat) => p x / 2^i
  have init : PolyN C s (fun x => V x 0) := by simpa [V] using h
  have d := halve (l.extends Effective.num C.size)
    (Poly.current (C:=C) s Effective.num C.size)
  have hr : PolyN C s (fun x => V x (q x)) := by
    refine Poly.iterate_spec (repr:=Effective.num) (step:=fun _ n => n/2)
      l j V init d p h.as_num ?_ ?_
    · intro x i
      simp only [V,Nat.pow_succ,Nat.div_div_eq_div_mul]
    · intro x i _
      simp only [V,Effective.num,List.length_replicate]
      exact Nat.div_le_self _ _
  apply (((halve l hr).fixed_num_mul 2).lt hr).eq
  intro x
  apply congrArg Effective.bit
  simp only [V,Nat.testBit_eq_decide_div_mod_eq]
  exact Bool.eq_iff_iff.mpr (by simp;omega)

theorem xor_flag {a b : X → Bool} (h : PolyB C s a) (k : PolyB C s b) :
    PolyB C s (fun x => a x ^^ b x) := by
  apply (h.ite k.not k).eq
  intro x
  cases e : a x <;> cases t : b x <;> simp [e,t]

def mismatch (a b c i : Nat) := a.testBit i ^^ b.testBit i ^^ c.testBit i

theorem mismatch_iff (a b c : Nat) :
    (!(List.range (a+b+c)).any (mismatch a b c)) = decide ((a ^^^ b)=c) := by
  have check (i : Nat) : mismatch a b c i=false ↔
      (a ^^^ b).testBit i=c.testBit i := by
    rw [Nat.testBit_xor]
    unfold mismatch
    cases a.testBit i <;> cases b.testBit i <;> cases c.testBit i <;> decide
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.not_eq_true',List.any_eq_false,List.mem_range,Bool.not_eq_true,
    check,decide_eq_true_eq]
  constructor
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases small : i<a+b+c
    · exact h i small
    have u : i<2^i := Nat.lt_two_pow_self
    have v : a ^^^ b < 2^i := Nat.xor_lt_two_pow (by omega) (by omega)
    simp only [Nat.testBit_eq_decide_div_mod_eq,Nat.div_eq_of_lt v,
      Nat.div_eq_of_lt (by omega : c<2^i)]
  · intro h i _
    rw [h]

theorem xor_equals (l : Local C) (h : PolyN C s p) (k : PolyN C s q)
    (a : PolyN C s z) : PolyB C s (fun x => decide ((p x ^^^ q x)=z x)) := by
  let f := fun (x : X) (i : Nat) => mismatch (p x) (q x) (z x) i
  have i := (Poly.current (C:=C) s counterRep C.size).left
  have l' := l.extends counterRep C.size
  have body := xor_flag (xor_flag (bitAt l' (lifted h counterRep) i)
    (bitAt l' (lifted k counterRep) i)) (bitAt l' (lifted a counterRep) i)
  apply (Poly.any_below l ((h.plus k).plus a) f body).not.eq
  exact fun x => congrArg Effective.bit (mismatch_iff _ _ _)

end FixedOctal.DP
