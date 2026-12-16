import ShortBridge
import ShortGeometry

/-! Moving the background along a phase column.  The signs in a
    sum and in a difference make no distinction after reducing
    the page index mod 2. -/

namespace FixedOctal.Phase

private theorem turn (p q r : Bool) (a : Nat) (h : a<2) :
    a+2*(Bool.xor (Bool.xor p q) r).toNat =
    ((a+2*(Bool.xor p r).toNat) ^^^ (2*q.toNat)) := by
  have : a=0 ∨ a=1 := by omega
  rcases this with rfl|rfl <;> cases p <;> cases q <;> cases r <;> decide

theorem slide {R : Int} (hr : 0<R) (he : R%2=0) (j : Int → Bool) (x i : Int) :
    background R j (x+i*R) = background R j x ^^^ (2*(i%2).toNat) := by
  have a : page R (x+i*R)=page R x+i := by
    unfold page
    rw [show x+i*R-1=x-1+i*R by omega, Int.add_mul_ediv_right _ _ (Int.ne_of_gt hr)]
  have b : column R (x+i*R)=column R x := by
    unfold column
    rw [show x+i*R-1=x-1+i*R by omega, Int.add_mul_emod_self_right]
  have c : (x+i*R)%2=x%2 := by
    rw [Int.add_emod,Int.mul_emod i,he]
    simp
  have j₁ : decide ((page R x+i)%2=1) =
      Bool.xor (decide (page R x%2=1)) (decide (i%2=1)) := by
    by_cases d : page R x%2=1 <;> by_cases e : i%2=1 <;>
      simp [d,e] <;> omega
  have j₂ : (i%2).toNat=(decide (i%2=1)).toNat := by
    by_cases e : i%2=1 <;> simp [e] <;> omega
  unfold background
  rw [a,b,c,j₁,j₂]
  exact turn _ _ _ _ (by omega)

end FixedOctal.Phase

namespace FixedOctal.Board

open Octal.Binary.Short Octal.Binary.Short.Board Octal.Binary.Short.Board.Literal
open Octal.Binary.Short.Board.Timing

variable {w : Nat} {a b : Site w} {i j : Int}

theorem background_on {k x : Int} {s : Shape}
    (h : Occurs (layout w).R (layout w).C s k) :
    Phase.background (layout w).R (J w) (x+k) =
    Phase.background (layout w).R (J w) x ^^^ eta s := by
  obtain ⟨q,e,hq⟩ := h.rail (Numerical.even_stride w)
  rw [e,Phase.slide (layout w).rpos (layout w).r_even,hq]

theorem background_off {k x : Int} {s : Shape}
    (h : Occurs (layout w).R (layout w).C s k) :
    Phase.background (layout w).R (J w) (x-k) =
    Phase.background (layout w).R (J w) x ^^^ eta s := by
  obtain ⟨q,e,hq⟩ := h.rail (Numerical.even_stride w)
  rw [e,Int.sub_eq_add_neg,←Int.neg_mul,Phase.slide (layout w).rpos (layout w).r_even,
    show (-q)%2=q%2 by omega,hq]

theorem bg_partner (ha : legal a) (hb : legal b)
    (hi : Occurs (layout w).R (layout w).C a.tag i)
    (hj : Occurs (layout w).R (layout w).C b.tag j)
    {v : Nat} (h : Needs .partner a.tag b.tag v) :
    Phase.background (layout w).R (J w)
      (addr w a+i-(addr w b+j)-removal w) = v ^^^ eta b.tag ^^^ eta a.tag := by
  rw [show addr w a+i-(addr w b+j)-removal w =
    addr w a-addr w b-removal w-j+i by omega,background_on hi,background_off hj]
  exact congrArg (fun t => t ^^^ eta b.tag ^^^ eta a.tag)
    (background_req w .partner a b v ha hb h)

theorem col_partner (hi : Occurs (layout w).R (layout w).C a.tag i)
    (hj : Occurs (layout w).R (layout w).C b.tag j) :
    col w (addr w a+i-(addr w b+j)-removal w) =
    col w (addr w a-addr w b-removal w) := by
  obtain ⟨r,hr,_⟩ := hi.rail (Numerical.even_stride w)
  obtain ⟨s,hs,_⟩ := hj.rail (Numerical.even_stride w)
  rw [←translate_col w (addr w a-addr w b-removal w) (r-s), Int.sub_mul]
  congr 1
  omega

theorem bg_pair (ha : legal a) (hb : legal b)
    (hi : Occurs (layout w).R (layout w).C a.tag i)
    (hj : Occurs (layout w).R (layout w).C b.tag j)
    {v : Nat} (h : Needs .pair a.tag b.tag v) :
    Phase.background (layout w).R (J w)
      (addr w a+i+(addr w b+j)+removal w) = v ^^^ eta b.tag ^^^ eta a.tag := by
  rw [show addr w a+i+(addr w b+j)+removal w =
    addr w a+addr w b+removal w+j+i by omega,background_on hi,background_on hj]
  exact congrArg (fun t => t ^^^ eta b.tag ^^^ eta a.tag)
    (background_req w .pair a b v ha hb h)

theorem col_pair (hi : Occurs (layout w).R (layout w).C a.tag i)
    (hj : Occurs (layout w).R (layout w).C b.tag j) :
    col w (addr w a+i+(addr w b+j)+removal w) =
    col w (addr w a+addr w b+removal w) := by
  obtain ⟨r,hr,_⟩ := hi.rail (Numerical.even_stride w)
  obtain ⟨s,hs,_⟩ := hj.rail (Numerical.even_stride w)
  rw [←translate_col w (addr w a+addr w b+removal w) (r+s), Int.add_mul]
  congr 1
  omega

end FixedOctal.Board
