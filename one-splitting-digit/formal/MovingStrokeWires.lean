import MovingStamp

/-! A short odd step cannot join two of the proposed high positions.
A long unary contact necessarily has exactly its designed pair of
columns, macro times and displacements. No spurious wire survives. -/
namespace Moving.AddressBook
open Moving.Addr Moving.Catalogue Moving.Early
variable {n i j a b x y v w k δ : Nat} {z t : Mark} {I : Ink}

theorem HighSpot.parity (hn : 15≤n) (p : HighSpot n I x v z i j) :
    (x:Int)%2=z.parity n := by
  have hd : (2:Int)∣R (ell n) := ⟨5000*U (ell n),by unfold R;omega⟩
  rw [←Int.emod_emod_of_dvd x hd,p.column hn,Int.emod_emod_of_dvd _ hd,Mark.par hn _ p.valid]

theorem HighSpot.side (hn : 15≤n) (p : HighSpot n I x v z i j) :
    (x≤crown n ∧ x%2=0) ∨ crown n+2*radix n<x := by
  have hh := p.parity hn
  by_cases hq : z=.Q
  · subst z;have := p.crown_eq rfl
    change (x:Int)%2=0 at hh
    omega
  by_cases hN : z=.N
  · subst z
    have := (p.towerN rfl).1
    have hc : loc n .N=crown n := by change loc n .Q=crown n;rw [loc,←Moving.AddressBook.crown_eq];simp
    have eq := p.coord
    rw [hc,this,Nat.zero_mul] at eq
    change (x:Int)%2=0 at hh
    omega
  have h := Mark.clock_bounds hn z p.valid
  have ht : Mark.Q.time n<z.time n := by
    change 500<z.time n
    have v : z.time n≠500 := fun e => by rcases h.2.2 e with t|t <;> contradiction
    omega
  have u := gap (geometry hn) p.valid (show Mark.valid n .Q from trivial) ht
  rw [←radix_eq,←loc_ok hn p.valid,←Moving.AddressBook.crown_eq] at u
  have := p.coord
  have := Nat.mul_le_mul_right (radix n) (show j≤2 by have := p.normal hN;omega)
  omega

theorem HighSpot.distance (hn : 15≤n) (p : HighSpot n I x v z i j)
    (q : HighSpot n I y w t a b) (e : x=y+k) (ho : k%2=1) : 2*radix n<k := by
  by_cases eq : z=t
  · subst t; have := p.parity hn;have := q.parity hn;omega
  have h₁ := p.side hn
  have h₂ := q.side hn
  by_cases hN : z=.N
  · have := (p.towerN hN).1
    have u := p.coord
    have hc : loc n .N=crown n := by change loc n .Q=crown n;rw [loc,←Moving.AddressBook.crown_eq];simp
    rw [hN,hc,this,Nat.zero_mul] at u
    omega
  by_cases ht : t=.N
  · have := (q.towerN ht).1
    have u := q.coord
    have hc : loc n .N=crown n := by change loc n .Q=crown n;rw [loc,←Moving.AddressBook.crown_eq];simp
    rw [ht,hc,this,Nat.zero_mul] at u
    omega
  have w₁ := Nat.mul_le_mul_right (radix n) (show j≤2 by have := p.normal hN;omega)
  have w₂ := Nat.mul_le_mul_right (radix n) (show b≤2 by have := q.normal ht;omega)
  have g := Mark.distinct hn z t p.valid q.valid hN ht eq ((a:Int)-i)
  rw [Int.sub_mul,←radix_eq,←span_eq,←loc_ok hn p.valid,←loc_ok hn q.valid,
    ←Int.natCast_mul,←Int.natCast_mul] at g
  have := p.coord;have := q.coord
  omega

theorem HighSpot.difference (hn : 15≤n) (p : HighSpot n I x v z i j)
    (q : HighSpot n I y w t a b) (e : x=y+k) :
    (k:Int)%R (ell n)=(z.addr n-t.addr n)%R (ell n) := by
  have he : (k:Int)=x-(y:Int) := by omega
  rw [he,Int.sub_emod,p.column hn,q.column hn,←Int.sub_emod]

variable {ι : Type} {d r t' : ι} {A : Index d r t'} {β : Nat} {N : Switch.Program ι}

theorem HighSpot.link (p : HighSpot A.n I x v z i j)
    (q : HighSpot A.n I y w t a b) (e : x=y+k) (ho : k%2=1)
    (hk : unary A.n (leads A β N) k) : longLink A β N z t k := by
  have u := p.distance A.many q e ho
  rcases hk with h|h|h|h
  · omega
  · omega
  · rw [h,Nat.mul_mod,even] at ho;simp at ho
  · exact restore_link h p.valid q.valid (p.difference A.many q e)

end Moving.AddressBook
