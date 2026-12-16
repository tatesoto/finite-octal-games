import MovingPhysicalFinal

/-!
A concrete coordinate system for the capped word.  Each non-tower
root z has at most three positions at each nonnegative macro-index:
its main, centre, and twin.  A given positive heap identifies at most
one such triple, even before checking whether the pulse is active.
-/
namespace Moving.AddressBook
open Moving.Addr

structure Stone where
  root : Mark
  row : Nat
  shift : Nat

namespace Stone
variable {n x i j s : Nat} {z : Mark} {c d : Stone}

def legal (n : Nat) (c : Stone) :=
  c.root.valid n ∧ c.root≠.N ∧ c.root≠.Q ∧ c.shift≤2

def At (n x : Nat) (c : Stone) :=
  c.legal n ∧ x+c.shift*radix n=loc n c.root+c.row*span n

theorem At.mod_span (e : c.At n x) : (x+c.shift*radix n)%span n=loc n c.root%span n := by
  rw [e.2,Nat.add_mul_mod_self_right]

theorem At.mod_radix (e : c.At n x) : x%radix n=loc n c.root%radix n := project e.mod_span

theorem At.positive (h : 15≤n) (e : c.At n x) : 0<x := by
  have a := address (geometry h) e.1.1
  have b := size n
  have g := wide n
  change 3*span n<loc n c.root ∧ _ at a
  have d := Nat.mul_le_mul_right (radix n) e.1.2.2.2
  have := e.2
  omega

theorem At.not_Q (h : 15≤n) (e : c.At n x) : x%radix n≠crown n%radix n := by
  have g : loc n .Q=crown n := by
    rw [loc,←crown_eq];simp
  rw [e.mod_radix,←g]
  exact fun a => e.1.2.2.1 ((same_column h e.1.1 (show Mark.valid n .Q from trivial)
    e.1.2.1 (by decide)).mp a)

theorem bounded_offset (n j : Nat) (b : j≤2) : j*radix n<span n := by
  have := Nat.mul_le_mul_right (radix n) b
  have := size n; have := wide n
  omega

theorem At.unique (h : 15≤n) (e : c.At n x) (f : d.At n x) : c=d := by
  have hr := (same_column h e.1.1 f.1.1 e.1.2.1 f.1.2.1).mp
    (e.mod_radix.symm.trans f.mod_radix)
  have a := e.2
  have b := f.2
  rw [hr] at a
  have u := bounded_offset n _ e.1.2.2.2
  have v := bounded_offset n _ f.1.2.2.2
  have ord (k l : Nat) (q : k<l) : k*span n+span n≤l*span n := by
    rw [←Nat.succ_mul]
    exact Nat.mul_le_mul_right _ q
  have hi : c.row=d.row := by
    rcases Nat.lt_trichotomy c.row d.row with g|g|g
    · have := ord _ _ g;omega
    · exact g
    · have := ord _ _ g;omega
  rw [hi] at a
  have hj := Nat.mul_right_cancel (by have := wide n;omega : 0<radix n)
    (show c.shift*radix n=d.shift*radix n by omega)
  cases c; cases d; simp only at hr hi hj; congr

theorem complete (hz : z.valid n) (zn : z≠.N) (zq : z≠.Q) (bj : j≤2)
    (hx : loc n z≤x+j*radix n)
    (h : (x+j*radix n)%span n=loc n z%span n) :
    ∃ i, (⟨z,i,j⟩ : Stone).At n x := by
  have d := (shifted (span n) (loc n z) (x+j*radix n-loc n z)).mp
    (by rw [Nat.add_sub_of_le hx,h])
  obtain ⟨i,e⟩ := d
  refine ⟨i,⟨hz,zn,zq,bj⟩,?_⟩
  change x+j*radix n=loc n z+i*span n
  rw [Nat.mul_comm i];omega

theorem At.late (h : 15≤n) (hs : top n<s) (e : c.At n x)
    (hx : 30*s*span n≤x) : 28*s≤c.row := by
  have a := (address (geometry h) e.1.1).2
  change loc n c.root<top n*span n at a
  have v := e.2
  have p : 30*s*span n<(top n+c.row)*span n := by rw [Nat.add_mul];omega
  have := Nat.lt_of_mul_lt_mul_right p
  omega

end Stone

end Moving.AddressBook
