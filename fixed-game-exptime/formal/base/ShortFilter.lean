import ShortSignals
import ShortChunks
import ShortFlip
import ShortValidity

/-! Exact malformed-record filtering, including the empty remainder
    in both the prohibited-position and missing-marker tests. -/
namespace FixedOctal.Synthesis
open Pack

theorem miss_case {c v r y : Nat} (hc : 3≤c)
    (h : (16:Int)*spread r=16*spread y+v) (f : miss c v) (g : Block.validTape c r) : False := by
  rcases f with ⟨j,hj,rfl⟩|⟨k,rfl⟩
  · rw [Int.natCast_mul,Int.natCast_pow,show ((64:Nat):Int)=64 by rfl] at h
    have u := (single_test r j).mp ⟨y,by omega⟩
    rcases hj with hj|rfl|rfl
    · exact hj (g.1 j u)
    · simp [g.2.1] at u
    · simp [g.2.2.1] at u
  · let j := c-1+k*c
    have e : ((16*(64^c-1)*64^j:Nat):Int)=16*(64^(j+c)-64^j) := by
      rw [Int.natCast_mul,Int.natCast_mul,Int.natCast_sub (by exact Nat.pow_pos (by decide)),
          Int.natCast_pow,Int.natCast_pow,show ((64:Nat):Int)=64 by rfl,
          Int.mul_assoc,Int.sub_mul,Int.natCast_one,Int.one_mul,Int.mul_comm ((64:Int)^c),←Int.pow_add]
      rfl
    rw [e] at h
    have u := (swap_test r j (j+c) (by omega)).mp ⟨y,by omega⟩
    have a := g.2.2.2 k u.1
    have b := u.2
    unfold j at b
    simp [a] at b

theorem present_case {c r:Nat} (hc : 3≤c)
    (h : ∀y v : Nat,0<v → miss c v → (16:Int)*spread r=16*spread y+v → False) :
    Block.validTape c r := by
  have veto (j : Nat) (f : forbidden c j) (a : r.testBit j=true) : False := by
    obtain ⟨y,hy⟩ := (single_test r j).mpr a
    refine h y (16*64^j) (Nat.mul_pos (by decide) (Nat.pow_pos (by decide))) (.inl ⟨j,f,rfl⟩) ?_
    rw [Int.natCast_mul,Int.natCast_pow,show ((64:Nat):Int)=64 by rfl]
    omega
  refine ⟨?_,?_,?_,?_⟩
  · intro j a
    exact Classical.byContradiction (fun u=>veto j (Or.inl u) a)
  · cases u:r.testBit 0
    · rfl
    · exact False.elim (veto 0 (.inr (.inl rfl)) u)
  · cases u:r.testBit c
    · rfl
    · exact False.elim (veto c (.inr (.inr rfl)) u)
  · intro k up
    let j := c-1+k*c
    change r.testBit j=true
    cases e:r.testBit j with
    | true => rfl
    | false =>
      exfalso
      obtain ⟨y,hy⟩ := (swap_test r j (j+c) (by omega)).mpr ⟨up,e⟩
      have pos : 1<64^c := by
        have a := Nat.pow_lt_pow_right (by decide : 1<64) (show 0<c by omega)
        rwa [Nat.pow_zero] at a
      refine h y _ (Nat.mul_pos (Nat.mul_pos (by decide : 0<16) (show 0<64^c-1 by omega))
        (Nat.pow_pos (by decide : 0<64) (n:=j))) (.inr ⟨k,rfl⟩) ?_
      rw [Int.natCast_mul,Int.natCast_mul,Int.natCast_sub (by omega),Int.natCast_pow,
          Int.natCast_pow,show ((64:Nat):Int)=64 by rfl,
          Int.mul_assoc,Int.sub_mul,Int.natCast_one,Int.one_mul,Int.mul_comm ((64:Int)^c),
          ←Int.pow_add]
      omega

theorem filt {P : Type} {c:P→Nat} (hc : ∀p,3≤c p) :
    Built (fun p=>Block.threshold (c p))
      (fun p t=>∃r,Block.validTape (c p) r ∧ (t:Int)=16*spread r) := by
  have base := chunks_built (clk c) 16 (by decide)
  apply (base.diff (extra_ready (.inr base) (miss_built hc))).congr
  intro p t ht
  rw [extra_iff _ _ _ ht]
  constructor
  · rintro ⟨⟨r,e⟩,f⟩
    refine ⟨r,present_case (hc p) ?_,e⟩
    intro y v hv g b
    exact f ⟨_,⟨y,rfl⟩,v,hv,g,e.trans b⟩
  · rintro ⟨r,g,e⟩
    refine ⟨⟨r,e⟩,?_⟩
    rintro ⟨_,⟨y,rfl⟩,v,_,f,h⟩
    exact miss_case (y:=y) (hc p) (e.symm.trans h) f g

end FixedOctal.Synthesis
