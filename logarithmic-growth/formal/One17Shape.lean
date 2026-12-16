import One17Rows

/-! Interface between geometry and a row generator. No statement in this
layer assumes an abstract row is realized by the SG sequence. A candidate
word must place the compulsory high and low sites, and must raise exactly
the additional backgrounds delivered by the split triggers. -/
namespace StopOctal.One17

def Clock (x : Nat) := x=Xf ∨ x%C=X

def Forced (n : Nat) :=
  Clock n ∨ (∃ x i, Clock x ∧ i≤16 ∧ n=x+32780+i*D) ∨
    ∃ i, i≤16 ∧ n=T+i*D

def Fired (f : Nat → Nat) (n : Nat) :=
  ∃ x y a b, 0<x ∧ 0<y ∧ x+y+d=n ∧ High x a ∧ High y b ∧
    f x=512+a ∧ f y=512+b ∧ hit (x%C,a) (y%C,b)=true

def Shift (n z : Nat) :=
  ∃ x i, Clock x ∧ i≤16 ∧ n=x+(i+1)*D ∧ z=30*i

structure Shape (f : Nat → Nat) : Prop where
  stamps : Stamped f
  prefix_eq : ∀ n, n≤32768 → f n=bg n
  shifted_exact : ∀ n, f n<512 ∧ f n≠bg n ↔ Shift n (f n)
  clocks : ∀ x i, Clock x → i≤16 → f (x+(i+1)*D)=30*i
  high : ∀ n, 512≤f n ↔ Forced n ∨ Fired f n

/-- The only extra even moves are fixed. All variable one-heap
removals are odd, regardless of the set circuit being compiled. -/
structure Hardware (G : Rules) : Prop extends Short G where
  repair : allow G 1 65664
  carry : allow G 1 1308800
  endfix : allow G 1 1312648
  kind : ∀ t, allow G 1 t → Base t ∨ t%2=1 ∨ t=65664 ∨ t=1308800 ∨ t=1312648

variable {x i m n z a b : Nat} {f : Nat → Nat} {G : Rules}

theorem Clock.more (h : Clock x) : 32768<x := by
  unfold Clock C X Xf at h;omega

theorem Clock.first_bg (h : Clock x) : bg x=0 := by
  unfold Clock C X Xf at h;unfold One17.bg;omega

theorem Clock.next (h : Clock x) (hi : i≤17) : bg (x+i*D)=30*i := by
  unfold Clock C X Xf at h;unfold One17.bg D;omega

theorem Clock.adjacent (h : Clock x) (hi : i≤16) : bg (x+32780+i*D)=30*i := by
  unfold Clock C X Xf at h;unfold One17.bg D;omega

theorem Clock.either (h : Clock x) : x=Xf ∨ x=X ∨ ∃ y, Clock y ∧ y+C=x := by
  rcases h with rfl|h
  · exact .inl rfl
  by_cases hh : x=X
  · exact .inr (.inl hh)
  · exact .inr (.inr ⟨x-C,.inr (by unfold C X at *;omega),by unfold C X at *;omega⟩)

theorem Shift.lt (h : Shift n z) : z<bg n := by
  obtain ⟨x,i,hx,hi,rfl,rfl⟩ := h
  rw [hx.next (i:=i+1) (by omega)];omega

theorem Shift.form (h : Shift n z) : shifted (n%C) z=true := by
  obtain ⟨x,i,hx,hi,rfl,rfl⟩ := h
  simp only [shifted,change,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq]
  rcases hx with rfl|hx
  · rw [Nat.mod_eq_of_lt (show Xf+(i+1)*D<C by unfold Xf D C;omega)]
    left
    unfold Xf D;omega
  · rw [Nat.add_mod,hx,Nat.mod_eq_of_lt (show (i+1)*D<C by unfold D C;omega),
        Nat.mod_eq_of_lt (show X+(i+1)*D<C by unfold X D C;omega)]
    right
    unfold X D;omega

theorem Shape.low (h : Shape f) (hl : f n<512) : Low n (f n) := by
  rcases h.stamps n with h|⟨_,_,he⟩
  · exact h
  · omega

theorem Shape.heavy (h : Shape f) (hl : 512≤f n) : ∃ z, High n z ∧ f n=512+z := by
  rcases h.stamps n with hh|h
  · have := hh.bound;omega
  · exact h

theorem Shape.lt (h : Shape f) (hl : f n<512) : f n≤bg n := by
  by_cases he : f n=bg n
  · exact Nat.le_of_eq he
  · exact Nat.le_of_lt ((h.shifted_exact n).mp ⟨hl,he⟩).lt

theorem Shape.forced (h : Shape f) (hf : Forced n) : 512≤f n :=
  (h.high n).mpr (.inl hf)

theorem Shape.max (h : Shape f) (n : Nat) : f n≤529 := by
  rcases h.stamps n with hh|⟨z,hz,he⟩
  · have := hh.bound;omega
  · have := hz.bound;omega

/-- No possible triggering pair ends in either clock column. -/
theorem trigger_col {x y a b : Nat} (hh : hit (x%C,a) (y%C,b)=true)
    (he : x+y+d=n) : n%128≠6 ∧ n%128≠8 := by
  simp only [hit,trigger,slot,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,
    Prod.mk.injEq] at hh
  unfold C Rf D T R at hh
  unfold d at he
  omega

theorem Shape.atClock (h : Shape f) (hm : f m≠bg m) (hc : m%128=6 ∨ m%128=8) :
    (∃ x j, Clock x ∧ j≤17 ∧ m=x+j*D) ∨ ∃ j, j≤16 ∧ m=T+j*D := by
  by_cases hl : f m<512
  · obtain ⟨x,i,hx,hi,he,_⟩ := (h.shifted_exact m).mp ⟨hl,hm⟩
    exact .inl ⟨x,i+1,hx,by omega,he⟩
  rcases (h.high m).mp (by omega) with h0|⟨_,_,_,_,_,_,he,_,_,_,_,hh⟩
  · rcases h0 with ht|⟨x,i,hx,_,he⟩|ht
    · exact .inl ⟨m,0,ht,by decide,by simp⟩
    · unfold Clock C X Xf D at *;omega
    · exact .inr ht
  · have := trigger_col hh he;omega

end StopOctal.One17
