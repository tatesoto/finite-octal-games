import XPolyOps

set_option autoImplicit false
namespace FixedOctal.Decode
open StopOctal Effective Assembler Timed Listed
open FixedOctal Bits Cost

def tailU (w : Word) := w.drop (onesPrefix w+1)
def presentU (w : Word) := decide (onesPrefix w<w.length)

theorem tailU_length (w : Word) : (tailU w).length≤w.length := by simp [tailU]

theorem parsedU (w : Word) : Binary.getNat w =
    if presentU w then some (onesPrefix w,tailU w) else none := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    cases b
    · simp [Binary.getNat,presentU,onesPrefix,tailU]
    · have e : 1+onesPrefix w<w.length+1 ↔ onesPrefix w<w.length := by omega
      have tr : (true::w).drop (1+onesPrefix w+1)=tailU w := by
        rw [List.drop_succ_cons]
        simp [tailU,Nat.add_comm 1]
      simp only [Binary.getNat,ih,presentU,onesPrefix,List.length_cons,e,tailU] at *
      change (if decide (onesPrefix w<w.length) = true then some (onesPrefix w,w.drop (onesPrefix w+1)) else none).map _=_
      rw [tr]
      split <;> simp_all [Nat.add_comm 1]

def firstArgument (w : Word) := w.tail
def secondArgument (w : Word) := tailU (firstArgument w)
def directionWord (w : Word) := tailU (secondArgument w)
def aNext (w : Word) := onesPrefix (firstArgument w)
def aWrite (w : Word) := onesPrefix (secondArgument w)
def aDir (w : Word) :=
  if (directionWord w).headD false then
    if (directionWord w).tail.headD false then 2 else 1
  else 0

def aTail (w : Word) :=
  if w.headD false then
    if (directionWord w).headD false then (directionWord w).tail.tail
    else (directionWord w).tail
  else w.tail

def aValid (q a : Nat) (w : Word) :=
  if w.headD false then
    presentU (firstArgument w) && decide (aNext w<q) &&
    presentU (secondArgument w) && decide (aWrite w<a) &&
    (if (directionWord w).headD false then decide (0<(directionWord w).tail.length)
     else decide (0<(directionWord w).length))
  else decide (0<w.length)

def aStop (w : Word) := !(w.headD false)

theorem aTail_le (w : Word) : (aTail w).length≤w.length := by
  have l := tailU_length (secondArgument w)
  have h := tailU_length (firstArgument w)
  change (directionWord w).length≤(secondArgument w).length at l
  change (secondArgument w).length≤w.tail.length at h
  rw [List.length_tail] at h
  unfold aTail
  by_cases e : w.headD false = true
  · rw [ite_eq_left e]
    by_cases k : (directionWord w).headD false = true
    · rw [ite_eq_left k,List.length_tail,List.length_tail];omega
    · rw [ite_eq_right k,List.length_tail];omega
  · rw [ite_eq_right e,List.length_tail];omega

variable {X : Type} {C : Context X} {s : X → Nat} {w : X → Word} {p q : X → Nat}

theorem tailU_poly (h : Poly C s w) : Poly C s (fun x => tailU (w x)) :=
  h.drop (h.onesPrefix.plus (Poly.numeral C s 1))

theorem presentU_poly (hc : Local C) (h : Poly C s w) :
    PolyB C s (fun x => presentU (w x)) :=
  h.onesPrefix.lt (Poly.wordLen hc h)

theorem next_poly (h : Poly C s w) : PolyN C s (fun x => aNext (w x)) :=
  h.tail.onesPrefix

theorem write_poly (h : Poly C s w) : PolyN C s (fun x => aWrite (w x)) :=
  (tailU_poly h.tail).onesPrefix

theorem direction_poly (h : Poly C s w) : PolyN C s (fun x => aDir (w x)) := by
  have d := tailU_poly (tailU_poly h.tail)
  exact d.head.nIf (d.tail.head.nIf (Poly.numeral C s 2) (Poly.numeral C s 1)) (Poly.numeral C s 0)

theorem aTail_poly (h : Poly C s w) : Poly C s (fun x => aTail (w x)) := by
  have d := tailU_poly (tailU_poly h.tail)
  exact h.head.ite (d.head.ite d.tail.tail d.tail) h.tail

theorem aValid_poly (hc : Local C) (h : Poly C s w) (hq : PolyN C s p) (ha : PolyN C s q) :
    PolyB C s (fun x => aValid (p x) (q x) (w x)) := by
  have d1 := h.tail
  have d2 := tailU_poly d1
  have d3 := tailU_poly d2
  exact h.head.bIf
    (((((presentU_poly hc d1).and ((next_poly h).lt hq)).and (presentU_poly hc d2)).and
       ((write_poly h).lt ha)).and (d3.head.bIf ((d3.tail.wordLen hc).pos) ((d3.wordLen hc).pos)))
    ((h.wordLen hc).pos)

theorem aStop_poly (h : Poly C s w) : PolyB C s (fun x => aStop (w x)) :=
  h.head.not

end FixedOctal.Decode

