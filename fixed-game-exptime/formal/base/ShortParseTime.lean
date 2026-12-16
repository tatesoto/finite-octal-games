import ShortParseMacros

set_option autoImplicit false

/-! For all words, including the empty word, the concrete input parser
uses a number of instructions linear in the number of consumed bits. -/
namespace FixedOctal.Parse
open StopOctal Listed Bits Timed Block

variable {R : Type} [DecidableEq R] (r : Registers R) {c : Nat}

theorem marker (hc : 3≤c) (x : Word) (j : Nat) :
    (tape c x).testBit (j*c+1+(c-2))=true ↔ j<x.length+2 := by
  rw [show j*c+1+(c-2)=c-1+j*c by omega,tape_bits hc _ _ _ (by omega)]
  simp

theorem quiet (hc : 3≤c) (x : Word) (j : Nat) (hj : j<c-2) :
    (tape c x).testBit (1+j)=false := by
  apply Bool.eq_false_iff.mpr
  intro e
  have h := tape_bits hc x 0 (1+j) (by omega)
  rw [Nat.zero_mul,Nat.add_zero] at h
  rcases (h.mp e).2 with f|⟨f,_⟩ <;> omega

theorem letter (hc : 3≤c) (x : Word) (j : Nat) (hj : j<x.reverse.length) :
    (tape c x).testBit ((j+2)*c)=x.reverse[j] := by
  apply Bool.eq_iff_iff.mpr
  have h := tape_bits hc x (j+2) 0 (by omega)
  rw [Nat.zero_add] at h
  have e : j+2<x.length+2 := by rw [List.length_reverse] at hj;omega
  simpa [e,show 0≠c-1 by omega,content,List.getElem?_eq_getElem hj] using h

theorem start (hc : 3≤c) (x : Word) :
    Go r (tape c x).testBit ((parser r).start,0,fun _=>[])
      (atQ r (.first true) (2*c) (c-2) 0 []) (7*c) := by
  let bits := (tape c x).testBit
  have b : Go r bits ((parser r).start,0,fun _=>[]) (atQ r .measure 1 0 0 []) 1 := by
    apply Within.one
    simp [step,parser,atQ,mem_blank]
  have h := (marker hc x 0).mpr (by omega)
  rw [Nat.zero_mul,Nat.zero_add] at h
  have d := b.trans (measure r bits 1 0 (c-2) (quiet hc x) h)
  rw [show 1+(c-2)+1=c by omega,Nat.zero_add] at d
  have j := (marker hc x 1).mpr (by omega)
  rw [Nat.one_mul] at j
  have g := d.trans (collect r bits false c (c-2) [] j)
  rw [show c+(c-2+2)=2*c by omega] at g
  exact g.mono (by omega)

theorem words (hc : 3≤c) (x : Word) (j : Nat) (hj : j≤x.length) :
    Go r (tape c x).testBit (atQ r (.first true) (2*c) (c-2) 0 [])
      (atQ r (.first true) ((j+2)*c) (c-2) 0 (x.reverse.take j).reverse) (5*(j*c)) := by
  induction j with
  | zero =>
    simp only [Nat.zero_mul,Nat.mul_zero,List.take_zero,List.reverse_nil]
    exact ⟨0,Nat.le_refl _,rfl⟩
  | succ j ih =>
    have u : j<x.reverse.length := by rw [List.length_reverse];omega
    have d := collect r (tape c x).testBit true ((j+2)*c) (c-2) (x.reverse.take j).reverse
      ((marker hc x (j+2)).mpr (by omega))
    rw [letter hc x j u] at d
    rw [List.take_succ_eq_append_getElem u,List.reverse_append,List.reverse_singleton,
      List.singleton_append,show (j+1+2)*c=(j+2)*c+(c-2+2) by rw [Nat.sub_add_cancel (by omega),show j+1+2=(j+2)+1 by omega,Nat.succ_mul]]
    exact ((ih (by omega)).trans d).mono (by rw [Nat.succ_mul j c];omega)

theorem parser_ok (hc : 3≤c) (x : Word) :
    Within (step (parser r) (tape c x).testBit) ((parser r).start,0,fun _ => [])
      (.done,c*(x.length+3),Stack.load r.width x) (10*(c*(x.length+3)+1)) := by
  have g := (start r hc x).trans (words r hc x x.length (Nat.le_refl _))
  rw [List.take_of_length_le (by rw [List.length_reverse];exact Nat.le_refl _),
    List.reverse_reverse] at g
  have t := close r (tape c x).testBit ((x.length+2)*c) (c-2) x
    (Bool.eq_false_iff.mpr (fun h => Nat.lt_irrefl _ ((marker hc x _).mp h)))
  rw [show (x.length+2)*c+(c-2+2)=c*(x.length+3) by
    rw [Nat.mul_comm c (x.length+3),Nat.succ_mul (x.length+2) c];omega] at t
  apply (g.trans t).mono
  rw [Nat.mul_comm c (x.length+3),Nat.add_mul]
  have s := Nat.mul_le_mul_left x.length hc
  omega

#print axioms parser_ok

end FixedOctal.Parse

