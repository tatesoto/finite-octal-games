import GeomSidon

namespace StopOctal.One17.Geo

/-- Congruence with explicit nonnegative quotients on both sides. -/
def EqM (m a b : Nat) := ∃ i j, a+i*m=b+j*m

namespace EqM
variable {m a b c d k : Nat}

theorem refl (m a : Nat) : EqM m a a := ⟨0,0,rfl⟩

theorem eq (m : Nat) (h : a=b) : EqM m a b := ⟨0,0,by rw [h]⟩

theorem symm (h : EqM m a b) : EqM m b a := by
  obtain ⟨i,j,he⟩ := h;exact ⟨j,i,he.symm⟩

theorem trans (h : EqM m a b) (g : EqM m b c) : EqM m a c := by
  obtain ⟨i,j,he⟩ := h;obtain ⟨p,q,hf⟩ := g
  exact ⟨i+p,j+q,by rw [Nat.add_mul,Nat.add_mul];omega⟩

theorem add (h : EqM m a b) (g : EqM m c d) : EqM m (a+c) (b+d) := by
  obtain ⟨i,j,he⟩ := h;obtain ⟨p,q,hf⟩ := g
  exact ⟨i+p,j+q,by rw [Nat.add_mul,Nat.add_mul];omega⟩

theorem right (h : EqM m a b) (n : Nat) : EqM m (a+n) (b+n) :=
  h.add (refl _ _)

theorem left (h : EqM m a b) (n : Nat) : EqM m (n+a) (n+b) :=
  (refl _ _).add h

theorem cancel (h : EqM m (a+k) (b+k)) : EqM m a b := by
  obtain ⟨i,j,he⟩ := h;exact ⟨i,j,by omega⟩

theorem cross (h : EqM m (k+a) c) (g : EqM m (k+b) d) : EqM m (a+d) (b+c) := by
  obtain ⟨i,j,he⟩ := h;obtain ⟨p,q,hf⟩ := g
  exact ⟨i+q,j+p,by rw [Nat.add_mul,Nat.add_mul];omega⟩

theorem mod (m a : Nat) : EqM m (a%m) a := by
  exact ⟨a/m,0,by rw [Nat.mul_comm (a/m),Nat.mod_add_div,Nat.zero_mul,Nat.add_zero]⟩

theorem same (h : EqM m a b) : a%m=b%m := by
  obtain ⟨i,j,he⟩ := h
  simpa only [Nat.add_mul_mod_self_right] using congrArg (·%m) he

theorem small (h : EqM m a b) (ha : a<m) (hb : b<m) : a=b := by
  simpa only [Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb] using h.same

theorem multiple (h : a=k*m) : EqM m a 0 :=
  ⟨0,k,by rw [h,Nat.zero_mul,Nat.add_zero,Nat.zero_add]⟩

theorem quotient (h : EqM m a 0) : a=a/m*m := by
  have he := h.same
  rw [Nat.zero_mod] at he
  have hh := Nat.mod_add_div a m
  rw [he,Nat.zero_add,Nat.mul_comm] at hh
  exact hh.symm

end EqM

namespace Space
open Atom Lane
variable {A B : Type} [DecidableEq A] (c : Space A B)

def Filler (x : Lane A B) := x=norm c.f ∨ x=norm c.g ∨ x=norm c.h
def At (x : Lane A B) (i k : Nat) := 1≤i ∧ k+c.dist x=i*c.M
def posn (x : Lane A B) (i : Nat) := i*c.M-c.dist x
def Meets (k : Nat) (x : Lane A B) := EqM c.M (k+c.dist x) 0
def Outside (k : Nat) := ∀ x, ¬c.Meets k x
def Free (j : Nat) := ∀ x y, ¬EqM c.M (j+c.dist x) (c.dist y)

variable {c} {x y z : Lane A B} {i j k : Nat}

theorem At.room (h : c.At x i k) : 0<k ∧ c.M≤k+c.dist x := by
  have hh := c.range x
  have hm := Nat.mul_le_mul_right c.M h.1
  rw [Nat.one_mul] at hm
  unfold At at h;omega

theorem At.meets (h : c.At x i k) : c.Meets k x := EqM.multiple h.2

theorem at_pos (c : Space A B) (x : Lane A B) (hi : 1≤i) : c.At x i (c.posn x i) := by
  have hu := c.range x
  have hm := Nat.mul_le_mul_right c.M hi
  rw [Nat.one_mul] at hm
  exact ⟨hi,Nat.sub_add_cancel (by omega)⟩

theorem Meets.index (h : c.Meets k x) : ∃ i, c.At x i k := by
  have he := EqM.quotient h
  have hi : (k+c.dist x)/c.M≠0 := by
    intro e;rw [e,Nat.zero_mul] at he;have := c.range x;omega
  exact ⟨_,Nat.pos_of_ne_zero hi,he⟩

theorem Free.mod (h : c.Free j) : c.Free (j%c.M) :=
  fun x y he => h x y (((EqM.mod c.M j).symm.right (c.dist x)).trans he)

theorem Free.positive (h : c.Free j) : 0<j := by
  have hn : j≠0 := by
    intro he;subst j
    exact h (norm c.f) (norm c.f) (EqM.eq _ (Nat.zero_add _))
  omega

variable [DecidableEq B]

theorem Meets.unique (h : c.Meets k x) (g : c.Meets k y) : x=y := by
  have hh := EqM.cross h g
  rw [Nat.add_zero,Nat.add_zero] at hh
  have := c.range x;have := c.range y
  exact distinct (hh.small (by omega) (by omega))

theorem At.unique (h : c.At x i k) (g : c.At y j k) : x=y ∧ i=j := by
  have he := h.meets.unique g.meets
  subst y
  exact ⟨rfl,Nat.eq_of_mul_eq_mul_right (by have := c.width;omega) (h.2.symm.trans g.2)⟩

end Space
end StopOctal.One17.Geo
