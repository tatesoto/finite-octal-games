import XDPE

set_option autoImplicit false
namespace FixedOctal.FixedCode
open StopOctal Effective Assembler Listed FixedOctal Bits Cost

abbrev scale := DP.scale
abbrev ctx : Context Word := inputCtx id

def letters (a b : Word) (v : Bool) := if v then b else a
def image (u v a b : Word) (x : Word) := u++x.flatMap (letters a b)++v

theorem inner_eq (a b z w : Word) :
    w.foldl (fun u c => u++letters a b c) z=z++w.flatMap (letters a b) := by
  induction w generalizing z with
  | nil => simp
  | cons c w ih =>
    simp only [List.foldl_cons,List.flatMap_cons,ih,List.append_assoc]

theorem len_inner (a b w : Word) : (w.flatMap (letters a b)).length≤(a.length+b.length)*w.length := by
  induction w with
  | nil => simp
  | cons c w ih =>
    have h : (letters a b c).length≤a.length+b.length := by cases c <;> simp [letters]
    simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.mul_succ]
    omega

theorem words_poly (u v a b : Word) :
    Poly ctx scale (image u v a b) := by
  have hc := input_local (id : Word → Word)
  let add (x : Word) (z : Word) (c : Bool) := z++letters a b c
  let K (x : Word) : Nat := (a.length+b.length)*x.length
  have hl : Growth scale (fun x : Word => x.length) :=
    (Growth.base scale).bound (fun x=> Nat.le_trans (Nat.le_succ _) (Nat.le_of_lt Nat.lt_two_pow_self))
  have hK : Growth scale K := hl.mulC (a.length+b.length)
  have addH (c : Bool) :
      Poly (ctx.extend (id : Word → Word) ctx.size) (wt scale id) (fun y => add y.1 y.2 c) :=
    (Poly.current (C:=ctx) scale id ctx.size).append (Poly.constant _ _ (letters a b c))
  have h := Poly.fold (repr:=id) (step:=add) (init:=fun _=>[]) hc DP.raw
    (Poly.constant _ _ []) addH K hK (by
      intro x y z e
      change x=y++z at e
      change (y.foldl (fun u c => u++letters a b c) []).length≤(a.length+b.length)*x.length
      rw [inner_eq,List.nil_append]
      apply Nat.le_trans (len_inner _ _ _)
      apply Nat.mul_le_mul_left
      rw [e,List.length_append]
      omega)
  apply ((Poly.constant _ _ u).append (h.append (Poly.constant _ _ v))).eq
  intro x
  change u++((x.foldl (fun z c => z++letters a b c) [])++v)=_
  rw [inner_eq,List.nil_append]
  simp only [image,List.append_assoc]

theorem image_bound (u v a b x : Word) :
    (image u v a b x).length ≤ (u.length+v.length+a.length+b.length+1)*(x.length+1) := by
  have h := len_inner a b x
  have j := Nat.mul_le_mul_right x.length
      (show a.length+b.length≤u.length+v.length+a.length+b.length+1 by omega)
  rw [Nat.mul_succ]
  simp only [image,List.length_append]
  omega

theorem heap_poly (u v a b : Word) :
    PolyN ctx scale (fun x => value (image u v a b x)) := by
  apply Poly.decodeNat (input_local id) (words_poly u v a b)
  let k := u.length+v.length+a.length+b.length+1
  have H : Growth scale (fun x => (2^(x.length+1))^k) := (Growth.base scale).pow k
  apply H.bound
  intro x
  apply Nat.le_trans (Nat.le_of_lt (value_lt _))
  rw [←Nat.pow_mul,Nat.mul_comm (x.length+1)]
  exact Nat.pow_le_pow_right (by decide) (image_bound _ _ _ _ _)

def difference (R G : Rules) (u v a b x : Word) : Bool :=
  decide (0<game R (value (image u v a b x))) &&
    decide (game G (value (image u v a b x))=0)

theorem difference_E (R G : Rules) (u v a b : Word) :
    Standard.E (difference R G u v a b) := by
  let p := heap_poly u v a b
  exact Poly.closedE (((DP.poly_game R (input_local id) p).pos).and
    ((DP.poly_game G (input_local id) p).equals (Poly.numeral _ _ 0)))

/-- Converse for any fixed letterwise binary code with fixed end
strings (equal-length blocks and injectivity are not needed). -/
theorem converse (R G : Rules) (u v a b : Word) (L : Word → Prop)
    (h : ∀ x,
      (¬NormalPlay.losing R [value (image u v a b x)] ∧
        NormalPlay.losing G [value (image u v a b x)]) ↔ L x) :
    ∃ f : Word → Bool, Standard.E f ∧ ∀ x, f x=true ↔ L x := by
  refine ⟨_,difference_E R G u v a b,fun x=>?_⟩
  rw [←h,NormalPlay.single,NormalPlay.single,difference,Bool.and_eq_true,
    decide_eq_true_eq,decide_eq_true_eq,Nat.pos_iff_ne_zero]

end FixedOctal.FixedCode

