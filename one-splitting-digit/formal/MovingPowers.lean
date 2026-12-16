import MovingBit

/-! Causal powers via removal of mixed pairs. If four summands in a
forbidden sum were to produce a pure target, their common phase
forces each summand to be at most a quarter of the target. No radix
expansion or no-carry argument is needed. -/
namespace Moving.PowFilter
open Moving.Early

abbrev Bank := Nat → Sig

def prev (i : Nat) := (i+3)%4
def atom (c k : Nat) := c*2^k

def pure (c : Nat) : Bank := fun i n => ∃ k, k%4=i ∧ n=atom c k
def mixed (c : Nat) : Bank := fun i n =>
  ∃ j k, j<k ∧ (j+1)%4=i ∧ (k+1)%4=i ∧ n=atom c j+atom c k

def T (D : Bank) (i : Nat) := both (D (prev i)) (D (prev i))
def reject (c : Nat) (D B : Bank) (i n : Nat) :=
  both (B (prev i)) (B (prev i)) n ∨ (i=1 ∧ wire c (T D 0) n)

def high (c : Nat) (D B : Bank) (i n : Nat) :=
  (T D i n ∧ ¬reject c D B i n) ∨ (i=0 ∧ n=c)
def low (c : Nat) (D B : Bank) (i n : Nat) :=
  T D i n ∧ reject c D B i n

variable {c i n : Nat}

theorem double (c j : Nat) : atom c (j+1)=atom c j+atom c j := by
  rw [atom,atom,Nat.pow_succ,←Nat.mul_assoc];omega

theorem sum (c n : Nat) (hi : i<4) :
    T (pure c) i n ↔ ∃ j k, (j+1)%4=i ∧ (k+1)%4=i ∧ n=atom c j+atom c k := by
  constructor
  · rintro ⟨_,_,⟨j,hj,rfl⟩,⟨k,hk,rfl⟩,e⟩
    unfold prev at hj hk
    exact ⟨j,k,by omega,by omega,e⟩
  · rintro ⟨j,k,hj,hk,rfl⟩
    exact ⟨_,_,⟨j,by unfold prev;omega,rfl⟩,⟨k,by unfold prev;omega,rfl⟩,rfl⟩

theorem half {j k : Nat} (h : j<k) (hj : (j+1+1)%4=i) (hk : (k+1+1)%4=i) :
    mixed c (prev i) (atom c j+atom c k) :=
  ⟨j,k,h,by unfold prev;omega,by unfold prev;omega,rfl⟩

theorem remove (hm : mixed c i n) : reject c (pure c) (mixed c) i n := by
  obtain ⟨j,k,h,hj,hk,rfl⟩ := hm
  cases k with
  | zero => omega
  | succ k =>
    cases j with
    | zero =>
      refine .inr ⟨by omega,atom c (k+1),?_,?_⟩
      · exact (sum _ _ (show 0<4 by decide)).mpr ⟨k,k,by omega,by omega,double _ _⟩
      · simp [atom,Nat.add_comm]
    | succ j =>
      have e : mixed c (prev i) (atom c j+atom c k) := half (by omega) hj hk
      exact .inl ⟨_,_,e,e,by rw [double c j,double c k];omega⟩

theorem quarter {j r : Nat} (hi : r%4=i) (hj : (j+1)%4=prev i)
    (h : 2^j<2^r) : 4*2^j≤2^r := by
  have hlt := (Nat.pow_lt_pow_iff_right (by decide : 1<(2:Nat))).mp h
  unfold prev at hj
  have hh := Nat.pow_le_pow_of_le (by decide : 1<(2:Nat)) (show j+2≤r by omega)
  rw [Nat.pow_add] at hh
  omega

theorem keep (hc : 0<c) {r : Nat} (hr : r%4=i) :
    ¬reject c (pure c) (mixed c) i (atom c r) := by
  rintro (⟨_,_,⟨j,k,hjk,hj,hk,rfl⟩,⟨a,b,_,ha,hb,rfl⟩,e⟩|⟨hi,_,v,e⟩)
  · unfold atom at e
    rw [←Nat.mul_add,←Nat.mul_add,←Nat.mul_add] at e
    have he := Nat.eq_of_mul_eq_mul_left hc e
    have p := Nat.two_pow_pos j
    have q := Nat.two_pow_pos k
    have x := Nat.two_pow_pos a
    have y := Nat.two_pow_pos b
    have h1 := quarter hr hj (by omega)
    have h2 := quarter hr hk (by omega)
    have h3 := quarter hr ha (by omega)
    have h4 := quarter hr hb (by omega)
    have := Nat.pow_lt_pow_of_lt (by decide : 1<(2:Nat)) hjk
    omega
  · obtain ⟨j,k,hj,hk,rfl⟩ := (sum c _ (show 0<4 by decide)).mp v
    unfold atom at e
    rw [←Nat.mul_add,←Nat.mul_succ] at e
    have he := Nat.eq_of_mul_eq_mul_left hc e
    cases j with
    | zero => omega
    | succ j =>
      cases k with
      | zero => omega
      | succ k =>
        cases r with
        | zero => omega
        | succ r => rw [Nat.pow_succ,Nat.pow_succ,Nat.pow_succ] at he;omega

theorem partition (hc : 0<c) (hi : i<4) (n : Nat) :
    (pure c i n ↔ high c (pure c) (mixed c) i n) ∧
    (mixed c i n ↔ low c (pure c) (mixed c) i n) := by
  have split : T (pure c) i n → pure c i n ∨ mixed c i n := by
    intro h
    obtain ⟨j,k,hj,hk,he⟩ := (sum c n hi).mp h
    rcases Nat.lt_trichotomy j k with lt|rfl|gt
    · exact .inr ⟨j,k,lt,hj,hk,he⟩
    · exact .inl ⟨j+1,hj,he.trans (double c j).symm⟩
    · exact .inr ⟨k,j,gt,hk,hj,he.trans (Nat.add_comm _ _)⟩
  have ok : pure c i n → ¬reject c (pure c) (mixed c) i n := by
    rintro ⟨r,h,rfl⟩
    exact keep hc h
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩
  · rintro ⟨r,h,rfl⟩
    cases r with
    | zero => exact .inr ⟨h.symm,by simp [atom]⟩
    | succ r => exact .inl ⟨(sum c _ hi).mpr ⟨r,r,h,h,double _ _⟩,keep hc h⟩
  · rintro (⟨ht,he⟩|⟨rfl,rfl⟩)
    · exact (split ht).resolve_right fun h => he (remove h)
    · exact ⟨0,rfl,by simp [atom]⟩
  · intro h
    refine ⟨?_,remove h⟩
    obtain ⟨j,k,_,hj,hk,e⟩ := h
    exact (sum c n hi).mpr ⟨j,k,hj,hk,e⟩
  · rintro ⟨ht,he⟩
    exact (split ht).resolve_left fun h => ok h he

end Moving.PowFilter
