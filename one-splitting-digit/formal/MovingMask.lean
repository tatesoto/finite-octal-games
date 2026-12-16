import MovingInert
import MovingPlainPaint

/-! Turn two bounded sets of removals into a fixed clean octal prefix.
Its extensions by one final digit 4 add the requested split and do not
change any other option. -/
namespace Moving.Mask
open StopOctal WordCode

structure Fixed (A B : Nat → Prop) (R : Rules) (d : Nat) : Prop where
  zero : ∀ n, allow R 0 n ↔ A n
  one : ∀ n, allow R 1 n ↔ B n
  two : ∀ n, allow R 2 n ↔ 0<d ∧ n=d

def Limited (A : Nat → Prop) := ∃ w, ∀ n, A n → 0<n ∧ n≤w

variable {A B : Nat → Prop} {R : Rules} {U : OctalWord} {d n k : Nat}

theorem sum_dom {w : List Nat} {a : Nat} (e : a∈w) : a≤w.sum := by
  induction w with
  | nil => simp at e
  | cons b w ih =>
    rw [List.sum_cons]
    rcases List.mem_cons.mp e with rfl|h
    · omega
    · have := ih h;omega

theorem store (u : Limited A) (v : Limited B) :
    ∃ U : OctalWord, Clean U ∧ Fixed A B (parse U) 0 := by
  classical
  obtain ⟨s,h⟩ := u
  obtain ⟨t,g⟩ := v
  let R : Rules := ⟨s+t,fun n => (decide (A n)).toNat+2*(decide (B n)).toNat⟩
  have bits (x y : Bool) :
      let z := x.toNat+2*y.toNat
      z<4 ∧ z.testBit 0=x ∧ z.testBit 1=y ∧ z.testBit 2=false := by
    cases x <;> cases y <;> decide
  have lo (i : Nat) : R.digit i<4 := (bits _ _).1
  refine ⟨digits R,?_,⟨?_,?_,?_⟩⟩
  · intro x hx
    obtain ⟨i,hi,e⟩ := List.mem_iff_getElem.mp hx
    subst x
    simp only [digits,List.getElem_ofFn]
    exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) (lo _)
  · intro n
    rw [parse_allow R (by decide),allow]
    change 0<n ∧ n≤s+t ∧ ((decide (A n)).toNat+2*(decide (B n)).toNat).testBit 0=true ↔ _
    rw [(bits _ _).2.1,decide_eq_true_eq]
    exact ⟨fun e => e.2.2,fun e => ⟨(h n e).1,by have := (h n e).2;omega,e⟩⟩
  · intro n
    rw [parse_allow R (by decide),allow]
    change 0<n ∧ n≤s+t ∧ ((decide (A n)).toNat+2*(decide (B n)).toNat).testBit 1=true ↔ _
    rw [(bits _ _).2.2.1,decide_eq_true_eq]
    exact ⟨fun e => e.2.2,fun e => ⟨(g n e).1,by have := (g n e).2;omega,e⟩⟩
  · intro n
    rw [parse_allow R (by decide),allow]
    change 0<n ∧ n≤s+t ∧ ((decide (A n)).toNat+2*(decide (B n)).toNat).testBit 2=true ↔ _
    rw [(bits _ _).2.2.2]
    simp

theorem preserved (hd : U.length<d) (hk : k≤1) :
    allow (parse (slot U d 4)) k n ↔ allow (parse U) k n := by
  have wd : (parse (slot U d 4)).width=d := slot_width hd _
  have wu : (parse U).width=U.length := rfl
  by_cases same : n=d
  · subst n
    change allow (Inert.RulesAt U d 4) k d ↔ _
    rw [Inert.at_end hd,allow,wu]
    rcases (show k=0 ∨ k=1 by omega) with rfl|rfl <;>
      exact iff_of_false (by decide) (fun e => (by omega : ¬d≤U.length) e.2.1)
  rw [allow,allow,wd,wu]
  apply and_congr_right
  intro pos
  by_cases right : n≤d
  · let w := U ++ List.replicate (d-U.length-1) 0
    have hw : w.length+1=d := by simp only [w,List.length_append,List.length_replicate];omega
    have e : (parse (slot U d 4)).digit n=((w[n-1]?).getD 0).val := by
      change (if n=0 then 0 else (((w++[4])[n-1]?).getD 0).val)=_
      rw [ite_eq_right (show n≠0 by omega),List.getElem?_append_left (show n-1<w.length by omega)]
    rw [e]
    by_cases lo : n≤U.length
    · have h : (parse U).digit n=((U[n-1]?).getD 0).val := by
        simp [parse,show n≠0 by omega]
      rw [h]
      unfold w
      rw [List.getElem?_append_left (show n-1<U.length by omega),and_iff_right lo,and_iff_right right]
    · have z : w[n-1]?=some 0 := by
        unfold w
        rw [List.getElem?_append_right (by omega),List.getElem?_replicate]
        simp [show n-1-U.length<d-U.length-1 by omega]
      rw [z]
      simp [lo]
  · have : ¬ n≤U.length := by omega
    simp [right,this]

theorem extend (c : Clean U) (u : Fixed A B (parse U) 0) (hd : U.length<d) :
    Fixed A B (parse (slot U d 4)) d where
  zero := fun n => (preserved hd (by decide : 0≤1)).trans (u.zero n)
  one := fun n => (preserved hd (by decide : 1≤1)).trans (u.one n)
  two := fun n => (sole_split c hd (by decide) n).trans (and_iff_right (by omega)).symm

end Moving.Mask
