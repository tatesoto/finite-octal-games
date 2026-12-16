import GeomSpace

namespace StopOctal.One17.Geo
open Atom Lane
variable {A B : Type} [DecidableEq A] [DecidableEq B]

def read (a : Atom A B) : Lane A B → Nat
  | .single b => if a=b then 1 else 0
  | .twin b => if a=.pin b false ∨ a=.pin b true then 1 else 0

namespace Space
variable (c : Space A B)

omit [DecidableEq A] [DecidableEq B] in
theorem ids (x y : Atom A B) : c.id x=c.id y ↔ x=y := ⟨c.inj,fun e => e ▸ rfl⟩

theorem count (x : Lane A B) (a : Atom A B) :
    (c.marks x).count (c.id a+1)=read a x := by
  cases x with
  | single b =>
    by_cases h : a=b
    · subst a;simp [marks,read]
    · simp [marks,read,c.ids,h,Ne.symm h]
  | twin b =>
    simp only [marks,read,List.count_cons,List.count_nil,beq_iff_eq,
      Nat.add_right_cancel_iff,c.ids]
    by_cases hf : a=.pin b false
    · subst a;simp
    by_cases ht : a=.pin b true
    · subst a;simp
    simp [hf,ht,Ne.symm hf,Ne.symm ht]

omit [DecidableEq B] in
theorem pair_dist (x y : Lane A B) :
    c.dist x+c.dist y=(c.level x+c.level y)*16^(c.m+1)+mass (c.marks x++c.marks y) := by
  simp only [dist,scale,mass,List.map_append,List.sum_append,Nat.add_mul];omega

omit [DecidableEq B] in
theorem triple_dist (x y z : Lane A B) :
    c.dist x+c.dist y+c.dist z=(c.level x+c.level y+c.level z)*16^(c.m+1)+
      mass (c.marks x++c.marks y++c.marks z) := by
  simp only [dist,scale,mass,List.map_append,List.sum_append,Nat.add_mul];omega

omit [DecidableEq A] [DecidableEq B] in
theorem one_fit (x : Lane A B) : Fits (c.m+1) (c.marks x) :=
  ⟨by have := c.mark_bounds x;omega,(c.mark_bounds x).2⟩

omit [DecidableEq A] [DecidableEq B] in
theorem pair_fit (x y : Lane A B) : Fits (c.m+1) (c.marks x++c.marks y) := by
  have hx := c.mark_bounds x;have hy := c.mark_bounds y
  exact ⟨by rw [List.length_append];omega,
    fun i h => (List.mem_append.mp h).elim (hx.2 i) (hy.2 i)⟩

omit [DecidableEq A] [DecidableEq B] in
theorem triple_fit (x y z : Lane A B) :
    Fits (c.m+1) (c.marks x++c.marks y++c.marks z) := by
  have hx := c.mark_bounds x;have hy := c.mark_bounds y;have hz := c.mark_bounds z
  exact ⟨by rw [List.length_append,List.length_append];omega,
    fun i h => (List.mem_append.mp h).elim ((c.pair_fit x y).2 i) (hz.2 i)⟩

variable {c} {x y z u v w : Lane A B}
theorem project (h : c.dist x=c.dist y) (a : Atom A B) : read a x=read a y := by
  unfold dist scale at h
  have he := (no_carry (c.one_fit x) (c.one_fit y) h).2 (c.id a+1) (by omega)
  simpa only [count] using he

theorem project_sum (h : c.dist x+c.dist y=c.dist z) (a : Atom A B) :
    read a x+read a y=read a z := by
  rw [pair_dist,dist,scale] at h
  have he := (no_carry (c.pair_fit x y) (c.one_fit z) h).2 (c.id a+1) (by omega)
  simpa only [List.count_append,count] using he

theorem project_pair (h : c.dist x+c.dist y=c.dist u+c.dist v) (a : Atom A B) :
    read a x+read a y=read a u+read a v := by
  rw [pair_dist,pair_dist] at h
  have he := (no_carry (c.pair_fit x y) (c.pair_fit u v) h).2 (c.id a+1) (by omega)
  simpa only [List.count_append,count] using he

theorem project_three (h : c.dist x+c.dist y+c.dist z=c.dist u+c.dist v+c.dist w)
    (a : Atom A B) :
    read a x+read a y+read a z=read a u+read a v+read a w := by
  rw [triple_dist,triple_dist] at h
  have he := (no_carry (c.triple_fit x y z) (c.triple_fit u v w) h).2 (c.id a+1) (by omega)
  simpa only [List.count_append,count] using he

end Space
end StopOctal.One17.Geo
