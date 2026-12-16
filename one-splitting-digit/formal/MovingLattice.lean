import MovingWireBoard

/-! At absolute frame 51(16^i+4·16^j), an arbitrary finite local
rule sees the two adjacent predecessor records and the simultaneous
8-bit input. The alphabet can be any type equipped with a finite list
of representatives. No infinite table is inferred from a sampled run. -/
namespace Moving.Lattice
open Moving.Early Moving.Frame Moving.PowFilter

variable {n i j a b : Nat} {α : Type}

abbrev Byte := Fin 8 → Prop
abbrev Rule (α : Type) := Option α → Option α → Byte → α

def site (i j : Nat) := 51*Grid.index i j

def byte (L n : Nat) : Byte := fun u => Reader.value L (.lane u) n

theorem boundary (L : Nat) (ht : 1≤i) (u : Fin 8) :
    byte L (site (2*i) 0) u ↔
    (Input.prefixValue (256*L+1) i % 256).testBit u.val=true := by
  rw [site,Grid.edge]
  exact OneBit.bit_read (by omega : 256*L%2=0) (P:=OneBit.powers)
    (fun _ _ => Iff.rfl) ht u.isLt

theorem at_ge (i j : Nat) : 51≤site i j := by
  have := Nat.pow_pos (n:=i) (show 0<(16:Nat) by decide)
  unfold site Grid.index
  omega

theorem at_inj (h : site i j=site a b) : i=a ∧ j=b :=
  Grid.same (Nat.eq_of_mul_eq_mul_left (show 0<51 by decide) h)

def plane (r : Rule α) (L : Nat) (i j : Nat) : α :=
  r (if _ : i=0 then none else some (plane r L (i-1) j))
    (if _ : j=0 then none else some (plane r L i (j-1))) (byte L (site i j))
termination_by i+j

def left (r : Rule α) (L i j : Nat) : Option α :=
  if i=0 then none else some (plane r L (i-1) j)
def right (r : Rule α) (L i j : Nat) : Option α :=
  if j=0 then none else some (plane r L i (j-1))

theorem recurrence (r : Rule α) (L i j : Nat) :
    plane r L i j=r (left r L i j) (right r L i j) (byte L (site i j)) := by
  rw [plane]
  by_cases hi : i=0 <;> by_cases hj : j=0 <;> simp [left,right,hi,hj]

def mark (r : Rule α) (L : Nat) (P : α → Prop) : Sig :=
  fun n => ∃ i j, n=site i j ∧ P (plane r L i j)

theorem at_mark (r : Rule α) (L : Nat) (P : α → Prop) (i j : Nat) :
    mark r L P (site i j) ↔ P (plane r L i j) := by
  constructor
  · rintro ⟨a,b,e,v⟩
    obtain ⟨rfl,rfl⟩ := at_inj e
    exact v
  · exact fun v => ⟨i,j,rfl,v⟩

theorem grid :
    both (pure 51 0) (pure 51 2) n ↔ ∃ i j, n=site i j := by
  simp only [both,Grid.zero_bucket,Grid.two_bucket]
  constructor
  · rintro ⟨_,_,⟨i,rfl⟩,⟨j,rfl⟩,rfl⟩
    exact ⟨i,j,by unfold site Grid.index;omega⟩
  · rintro ⟨i,j,rfl⟩
    exact ⟨_,_,⟨i,rfl⟩,⟨j,rfl⟩,by unfold site Grid.index;omega⟩

theorem horizontal (r : Rule α) (L : Nat) (v : α) (i j : Nat) :
    both (mark r L (fun t => t=v)) (pure 765 0) (site i j) ↔
      left r L i j=some v := by
  simp only [both,Grid.zero_bucket]
  constructor
  · rintro ⟨_,_,⟨a,b,rfl,hv⟩,⟨k,rfl⟩,e⟩
    unfold site at e
    have e' : Grid.index a b+15*16^k=Grid.index i j := by omega
    obtain ⟨_,rfl,rfl⟩ := Grid.horizontal.mp e'
    simp [left,hv]
  · cases i with
    | zero => simp [left]
    | succ a =>
      simp only [left,Nat.succ_ne_zero,ite_false,Nat.add_sub_cancel,Option.some.injEq]
      intro h
      refine ⟨_,_,⟨a,j,rfl,h⟩,⟨a,rfl⟩,?_⟩
      have e : Grid.index a j+15*16^a=Grid.index (a+1) j := Grid.horizontal.mpr ⟨rfl,rfl,rfl⟩
      unfold site
      omega

theorem vertical (r : Rule α) (L : Nat) (v : α) (i j : Nat) :
    both (mark r L (fun t => t=v)) (pure 765 2) (site i j) ↔
      right r L i j=some v := by
  simp only [both,Grid.two_bucket]
  constructor
  · rintro ⟨_,_,⟨a,b,rfl,hv⟩,⟨k,rfl⟩,e⟩
    unfold site at e
    have e' : Grid.index a b+60*16^k=Grid.index i j := by omega
    obtain ⟨_,rfl,rfl⟩ := Grid.vertical.mp e'
    simp [right,hv]
  · cases j with
    | zero => simp [right]
    | succ b =>
      simp only [right,Nat.succ_ne_zero,ite_false,Nat.add_sub_cancel,Option.some.injEq]
      intro h
      refine ⟨_,_,⟨i,b,rfl,h⟩,⟨b,rfl⟩,?_⟩
      have e : Grid.index i b+60*16^b=Grid.index i (b+1) := Grid.vertical.mpr ⟨rfl,rfl,rfl⟩
      unfold site
      omega

end Moving.Lattice
