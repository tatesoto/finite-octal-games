import MovingStone

/-! The actual bounded painting from Appendix A, written as a table of
one-time positions, paired positions and main pulses. The four terminal
entries deliberately use 16,17 in place of their unbounded labels. -/
namespace Moving.AddressBook
open Moving.Addr Moving.Early Moving.Catalogue Moving.Terminal
open Classical

structure Ink where
  s : Nat
  bit : Nat → Sig
  record : Sig

def singles : Mark → Option (Nat × Nat)
  | .pM | .pL _ | .pJ | .pI | .pPhase2 .origin | .pW | .pX _ => some (0,4)
  | .M => some (1,5)
  | .L _ => some (1,4)
  | .J | .I => some (2,8)
  | .E0 .D => some (3,9)
  | .E0 _ => some (3,8)
  | .phase2 .origin | .W => some (2,4)
  | .phase .origin | .WW => some (4,4)
  | .E => some (4,12)
  | .O => some (5,12)
  | .A => some (6,14)
  | .RR => some (7,12)
  | .UV => some (7,11)
  | .P => some (12,6)
  | _ => none

def paired : Mark → Option (Nat × Nat)
  | .pPhase2 (.gate _) => some (0,4)
  | .phase2 (.gate _) => some (2,4)
  | .phase (.gate _) => some (4,4)
  | .X _ => some (2,8)
  | .Y _ => some (5,11)
  | _ => none

noncomputable def dropInk (P : Prop) (a b : Nat) : Nat := if P then b else a

namespace Ink
variable (I : Ink)

noncomputable def pairInk (z : Mark) (u v i j low : Nat) : Nat :=
  if j=0 then
    if u*I.s≤i then
      match z with
      | .X k => dropInk (k≠1 ∧ I.bit k (i+18*I.s)) 8 11
      | .Y k => dropInk (I.bit k (i+22*I.s)) 11 8
      | _ => v
    else low
  else if u*I.s<i then (if j=1 then z.ground.toNat else v) else low

noncomputable def pulse (z : Mark) (i low : Nat) :=
  match z with
  | .Z => dropInk (I.bit 0 (i+19*I.s)) low 4
  | .U k => dropInk (I.bit k (i+18*I.s)) low 8
  | .T k => dropInk (I.bit k (i+14*I.s)) low (if 0<k ∧ k%2=0 then 11 else 8)
  | .K k l => dropInk (both (I.bit k) (I.bit l) (i+27*I.s)) low 4
  | .B k l => dropInk (both (I.bit k) (I.bit l) (i+14*I.s)) low 8
  | .S b | .R b => dropInk (I.record (i+10*I.s)) low (16+offset b)
  | _ => low

noncomputable def stripe (z : Mark) (i j low : Nat) :=
  match paired z with
  | some (u,v) => I.pairInk z u v i j low
  | none =>
    match singles z with
    | some (u,v) => if (j=0 ∧ i=u*I.s) ∨ (j=2 ∧ i=1 ∧ ∃ k : Nat,z=Mark.pX k) then v else low
    | none => if j=0 then I.pulse z i low else low

end Ink

def towerAt (n x : Nat) := x≤crown n ∧ x%radix n=crown n%radix n

noncomputable def towerLabel (n x : Nat) : Nat :=
  Classical.choose (Plain.occurs (m:=depth n) (i:=((crown n-x)/radix n:Nat)))

noncomputable def underlay (n : Nat) (J : Int → Prop) (x : Nat) :=
  (bg (ell n) J x).toNat

noncomputable def render (n : Nat) (J : Int → Prop) (I : Ink) (x : Nat) : Nat :=
  if x=0 then 0
  else if towerAt n x then towerLabel n x
  else if h : ∃ c : Stone, c.At n x then
    let c := Classical.choose h
    I.stripe c.root c.row c.shift (underlay n J x)
  else underlay n J x

variable {n x : Nat} {J : Int → Prop} {I : Ink}

theorem start_render (n : Nat) (J : Int → Prop) (I : Ink) : render n J I 0=0 := by
  rw [render,ite_eq_left rfl]

theorem stroke (h : 15≤n) {c : Stone} (e : c.At n x) :
    render n J I x=I.stripe c.root c.row c.shift (underlay n J x) := by
  have hx := e.positive h
  have u : ¬towerAt n x := fun p => e.not_Q h p.2
  have q : ∃ c : Stone, c.At n x := ⟨c,e⟩
  rw [render,ite_eq_right (Nat.ne_of_gt hx),ite_eq_right u,dite_eq_left q]
  dsimp only
  rw [Stone.At.unique h (Classical.choose_spec q) e]

theorem render_misc (hx : 0<x) (e : ¬towerAt n x)
    (p : ¬∃ c : Stone, c.At n x) :
    render n J I x=underlay n J x := by
  rw [render,ite_eq_right (Nat.ne_of_gt hx),ite_eq_right e,dite_eq_right p]

theorem render_ordinary (n : Nat) (J : Int → Prop) (I : Ink) : Ordinary n J (render n J I) := by
  intro x hx e
  have c : loc n .Q=crown n := by rw [loc,←crown_eq];simp
  have u : ¬towerAt n x := fun p => e ⟨.Q,trivial,by rw [c];exact p.2⟩
  have v : ¬∃ z : Stone,z.At n x :=
    fun ⟨z,t⟩ => e ⟨z.root,t.1.1,t.mod_radix⟩
  rw [render_misc hx u v,underlay]
  exact Int.toNat_of_nonneg (by unfold bg;split <;> omega)

end Moving.AddressBook
