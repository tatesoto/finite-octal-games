import XCarryGrid

/-! The actual packed-bit and carry-offset languages, before circuit synthesis. -/
namespace FixedOctal.Pack

def Binary (x : Int) : Prop := ∃ j,spread j=x

theorem Binary.empty : Binary 0 := ⟨0,spread_zero⟩

variable {x y : Int}

theorem Binary.nonneg (h : Binary x) : 0≤x := by
  obtain ⟨j,rfl⟩ := h
  exact spread_nonnegative j

theorem spread_tail (j b : Nat) (h : b≤1) : spread (2*j+b)=b+64*spread j := by
  rw [spread_step,bit_first,show (2*j+b)/2=j by omega]
  omega

theorem Binary.push (h : Binary x) (b : Int) (hb : b=0∨b=1) : Binary (b+64*x) := by
  obtain ⟨j,rfl⟩ := h
  refine ⟨2*j+b.toNat,?_⟩
  rw [spread_tail _ _ (by omega),Int.toNat_of_nonneg (by omega)]

theorem Binary.pop (h : Binary x) :
    ∃ b y : Int,(b=0∨b=1)∧Binary y∧x=b+64*y := by
  obtain ⟨j,rfl⟩ := h
  refine ⟨bit j 0,spread (j/2),?_,⟨_,rfl⟩,spread_step j⟩
  have u := bit_bound j 0
  omega

def Hit (d x : Int) : Prop := ∃ y : Int, Binary y ∧ ∃ k : Nat, x=y+d*64^k

theorem Binary.hit_one (h : Binary x) (hp : 0<x) : Hit 1 x := by
  generalize eq : x.toNat=n
  induction n using Nat.strongRecOn generalizing x with
  | ind n ih =>
    obtain ⟨b,y,hb,hy,rfl⟩ := h.pop
    rcases hb with rfl|rfl
    · obtain ⟨z,hz,j,e⟩ := ih y.toNat (by omega) hy (by omega) rfl
      refine ⟨_,hz.push 0 (.inl rfl),j+1,?_⟩
      rw [Int.pow_succ]
      omega
    · exact ⟨_,hy.push 0 (.inl rfl),0,by simp [Int.add_comm]⟩

theorem Binary.not_two (h : Binary x) : ¬Hit 2 x := by
  rintro ⟨y,hy,k,e⟩
  induction k generalizing x y with
  | zero =>
    obtain ⟨b,u,hb,_,rfl⟩ := h.pop
    obtain ⟨c,v,hc,_,rfl⟩ := hy.pop
    rw [Int.pow_zero] at e
    omega
  | succ k ih =>
    obtain ⟨b,u,hb,hu,rfl⟩ := h.pop
    obtain ⟨c,v,hc,hv,rfl⟩ := hy.pop
    rw [Int.pow_succ] at e
    exact ih hu v hv (by omega)

theorem recover_one (h : Hit 1 x) : Binary x ∨ Hit 2 x := by
  obtain ⟨y,hy,k,e⟩ := h
  induction k generalizing x y with
  | zero =>
    obtain ⟨b,u,hb,hu,rfl⟩ := hy.pop
    rw [Int.pow_zero] at e
    rcases hb with rfl|rfl
    · rw [show x=1+64*u by omega]
      exact .inl (hu.push 1 (.inr rfl))
    · exact .inr ⟨_,hu.push 0 (.inl rfl),0,by rw [Int.pow_zero];omega⟩
  | succ k ih =>
    obtain ⟨b,u,hb,hu,rfl⟩ := hy.pop
    rw [Int.pow_succ] at e
    rcases ih (x:=u+1*64^k) u hu rfl with g|⟨z,hz,t,ez⟩
    · rw [show x=b+64*(u+1*64^k) by omega]
      exact .inl (g.push b hb)
    · exact .inr ⟨_,hz.push b hb,t+1,by rw [Int.pow_succ];omega⟩

theorem binary_iff (hp : 0<x) : Binary x ↔ Hit 1 x ∧ ¬Hit 2 x := by
  exact ⟨fun h=>⟨h.hit_one hp,h.not_two⟩,fun h=>(recover_one h.1).resolve_right h.2⟩

theorem binary_ones (k : Nat) : Binary (ones 64 k) := by
  induction k with
  | zero => exact .empty
  | succ k ih => exact ih.push 1 (.inr rfl)

theorem not_gap_ones (k : Nat) : ¬Hit 63 (ones 64 k) := by
  induction k with
  | zero =>
    rintro ⟨z,hz,j,eq⟩
    have a := hz.nonneg
    have b : 0<(64:Int)^j := Int.pow_pos (by decide)
    rw [ones] at eq
    omega
  | succ k ih =>
    rintro ⟨z,hz,j,eq⟩
    obtain ⟨b,u,hb,hu,rfl⟩ := hz.pop
    rw [ones] at eq
    cases j with
    | zero => rw [Int.pow_zero] at eq;omega
    | succ j =>
      rw [Int.pow_succ] at eq
      exact ih ⟨u,hu,j,by omega⟩

theorem ascend_ones (h : Binary x) (h0 : ¬Hit 63 x) : ∃k,x=ones 64 k := by
  generalize eq : x.toNat=n
  induction n using Nat.strongRecOn generalizing x with
  | ind n ih =>
    by_cases hx : x=0
    · exact ⟨0,hx⟩
    obtain ⟨b,y,hb,hy,rfl⟩ := h.pop
    have hpos := hy.nonneg
    have good : ¬Hit 63 y := by
      rintro ⟨z,hz,j,eh⟩
      exact h0 ⟨_,hz.push b hb,j+1,by rw [Int.pow_succ];omega⟩
    obtain ⟨k,rfl⟩ := ih y.toNat (by omega) hy good rfl
    rcases hb with rfl|rfl
    · cases k with
      | zero => rw [ones] at hx;omega
      | succ k =>
        exfalso
        refine h0 ⟨_,((binary_ones k).push 0 (.inl rfl)).push 1 (.inr rfl),0,?_⟩
        rw [show ones 64 (k+1)=1+64*ones 64 k by rfl,Int.pow_zero]
        omega
    · exact ⟨k+1,rfl⟩

theorem delta_ones (k : Nat) : delta 64 k=1+62*ones 64 k := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [delta,ones,ih]
    omega

end FixedOctal.Pack
