import XBoard

namespace FixedOctal.Board
open Octal.Binary.Short Octal.Binary.Short.Board Octal.Binary.Short.Board.Literal
open Octal.Binary.Short.Board.Timing

structure Signals (w : Nat) where
  bit : Site w → Nat → Bool
  on : Site w → Nat → Bool

def kIndex (w : Nat) (k : Int) :=
  ((k+((2*(layout w).R) * (if k%(layout w).C=0 then 0 else 1)))/(layout w).C).toNat

def voltage (b : Bool) : Nat := if b then 11 else 8

def potential {w : Nat} (S : Signals w) (x : Site w) (k : Int) : Option Nat :=
  let j := kIndex w k
  let main := decide (k%(layout w).C=0)
  let bit := S.bit x j
  let on := S.on x j
  let pulse := fun b n => if b=true then some n else none
  match x.tag with
  | .Q | .M => some 5
  | .N | .padM | .padL _ | .L _ | .lane .padY _ => some 4
  | .b .A => some 11
  | .b .D => some 9
  | .b .P | .ra | .rb => some 12
  | .rc => some 13
  | .b .H | .b .G | .J | .I => some 8
  | .lane .X r => some (voltage (main && (master r || bit)))
  | .lane .Y r => some (voltage (!master r && (!main || !bit)))
  | .lane .U r => pulse (master r || on) 8
  | .lane .T r => pulse (master r || (!reserved r && on)) (if principal r then 8 else 11)
  | .sum b _ => pulse on (if b then 8 else 14)
  | .Z => pulse on 4
  | .E _ | .O _ => none

theorem potential_range {w : Nat} (S : Signals w) (x : Site w) (k : Int) (z : Nat)
    (h : potential S x k=some z) : 4≤z ∧ z≤14 := by
  simp only [potential,voltage] at h
  split at h
  all_goals try split at h
  all_goals try split at h
  all_goals simp_all <;> omega

noncomputable def paintValue {w : Nat} (S : Signals w) (x : Site w) (k : Int) : Option Nat := by
  classical
  exact if Occurs (layout w).R (layout w).C x.tag k then potential S x k else none

theorem paintValue_occ {w : Nat} (S : Signals w) {x : Site w} {k : Int} {z : Nat}
    (h : paintValue S x k=some z) : Occurs (layout w).R (layout w).C x.tag k := by
  classical
  unfold paintValue at h
  split at h <;> simp_all

theorem paintValue_range {w : Nat} (S : Signals w) {x : Site w} {k : Int} {z : Nat}
    (h : paintValue S x k=some z) : 4≤z ∧ z≤14 := by
  classical
  unfold paintValue at h
  split at h
  · exact potential_range S x k z h
  · simp at h

noncomputable def paint {w : Nat} (S : Signals w) (l : Nat → Nat)
    (h : ∀n,l n<4) (p : ∀n,l n%2=n%2) : Paint w where
  value := paintValue S
  occurrence := fun _ _ _ => paintValue_occ S
  range := fun _ _ _ => paintValue_range S
  low := l
  low_range := h
  low_par := p

theorem potential_labels {w : Nat} (S : Signals w) (x : Site w) (k : Int) (z : Nat)
    (h : potential S x k=some z) : z∈labels x.tag := by
  simp only [potential,voltage] at h
  split at h
  all_goals try split at h
  all_goals try split at h
  all_goals simp_all [labels]

theorem pv_labels {w : Nat} (S : Signals w) {x : Site w} {k : Int} {z : Nat}
    (h : paintValue S x k=some z) : z∈labels x.tag := by
  classical
  unfold paintValue at h
  split at h
  · exact potential_labels S x k z h
  · simp at h

theorem certain_high {w : Nat} (S : Signals w) {x : Site w} {k : Int}
    (c : certain x.tag=true) (h : Occurs (layout w).R (layout w).C x.tag k) :
    ∃ z,paintValue S x k=some z := by
  classical
  unfold paintValue
  rw [ite_eq_left h]
  simp only [potential]
  split
  all_goals first
    | exact ⟨_,rfl⟩
    | simp_all [certain]

theorem paint_high {w : Nat} (S : Signals w) (l : Nat → Nat)
    (h : ∀n,l n<4) (p : ∀n,l n%2=n%2) {x : Site w} {k : Int} {z : Nat}
    (hx : legal x) (v : paintValue S x k=some z) :
    (paint S l h p).label (addr w x+k).toNat=z := by
  have t := (Numerical.timed w x hx).site (Numerical.frame w) (paintValue_occ S v)
  have u := (Numerical.frame w).scale
  have a : 0≤addr w x+k := by omega
  apply (paint S l h p).marked
  refine ⟨x,hx,?_⟩
  change paintValue S x (↑(addr w x+k).toNat-addr w x)=some z
  rwa [Int.toNat_of_nonneg a,show addr w x+k-addr w x=k by omega]

theorem ready_value {w : Nat} (S : Signals w) {x : Site w} (h : ready x.tag=true) :
    paintValue S x (chosen (layout w).R x.tag)=some (donorValue x.tag) := by
  classical
  have o := (ready_site h (Numerical.frame w)).2.1
  unfold paintValue
  rw [ite_eq_left o]
  cases hx : x.tag with
  | b b => cases b <;> simp [potential,hx,donorValue,labels]
  | lane k role =>
    cases k <;> cases role <;>
      simp only [hx,ready,single,Bool.false_eq_true] at h
    all_goals try contradiction
    all_goals (rename_i a; cases a) <;>
      simp_all [chosen,potential,donorValue,master,voltage,labels]
  | _ => simp_all [ready,single,potential,donorValue,labels]

end FixedOctal.Board
