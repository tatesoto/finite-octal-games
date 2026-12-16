import Cap132
/-! Five ternary losing atoms suffice for multiplication over N.
We sort inputs of opposite parity using only one atom, and a single
ordered product uses four atoms, including the two-atom upper bound. -/
namespace Linear132.Arithmetic
set_option maxHeartbeats 4000000
set_option maxRecDepth 30000
variable {x y z u v b q : Nat}

def Order (x y u v : Nat) :=
  x≤u ∧ y≤u ∧ u+v=x+y ∧ T u x y (u+u)

theorem read_pair (hu : 0<u) (hx : x≤u) (hy : y≤u) :
    T u x y (u+u) ↔ ((x=u ∧ y<u) ∨ (y=u ∧ x<u)) := by
  have f (a : Nat) (ha : a≤u) : F u a=(if a=u then 2 else 1) := by
    rw [F]
    split
    next e => rw [e,Nat.div_self hu]
    next e => rw [Nat.div_eq_of_lt (by omega : a<u)]
  have t : F u (u+u)=3 := by rw [F,Nat.add_div_right _ hu,Nat.div_self hu]
  rw [read,f x hx,f y hy,t]
  have d : (1 ^^^ 2 : Nat)=3 := by decide
  have d' : (2 ^^^ 1 : Nat)=3 := by decide
  split <;> split <;> first | rw [Nat.xor_self]; omega | omega

theorem order_iff (x y u v : Nat) :
    Order x y u v ↔ (y<x ∧ u=x ∧ v=y) ∨ (x<y ∧ u=y ∧ v=x) := by
  constructor
  · rintro ⟨a,b,c,d⟩
    have := (read_pair d.1 a b).mp d
    omega
  · intro h
    refine ⟨by omega,by omega,by omega,?_⟩
    exact (read_pair (by omega) (by omega) (by omega)).mpr (by omega)

theorem choose_cap (hu : 2≤u) : ∃ b q, Cap b q ∧ b≤u ∧ u≤2*b ∧ q=b*b := by
  let b := 2^u.log2
  obtain ⟨le,lt⟩ := (Nat.log2_eq_iff (by omega : u≠0)).mp rfl
  rw [Nat.pow_succ] at lt
  have hb : 2≤b := by
    have t := (Nat.le_log2 (by omega : u≠0) (k:=1)).mpr (by omega)
    exact Nat.pow_le_pow_right (by decide : 0<2) t
  exact ⟨b,b*b,cap_complete hb ⟨u.log2,rfl⟩,le,by unfold b; omega,rfl⟩

def Ordered (u v z : Nat) :=
  ∃ b q, Cap b q ∧ b≤u ∧ u≤2*b ∧ z≤4*q ∧ Div (4*u) (4*z) ∧
    Div (4*u+1) (4*z+v)

theorem ordered_iff (hu : 2≤u) (hv : 0<v) (vu : v≤u) :
    Ordered u v z ↔ z=u*v := by
  constructor
  · rintro ⟨b,q,h,bu,_,zq,da,db⟩
    have qa := (cap_sound h).2
    have qb := Nat.mul_le_mul bu bu
    have dv := (Nat.mul_dvd_mul_iff_left (by decide : 0<4)).mp ((div_iff _ _).mp da).2.2
    obtain ⟨t,rfl⟩ := dv
    have lt : t≤4*u := by
      apply Nat.le_of_mul_le_mul_left _ (by omega : 0<u)
      rw [Nat.mul_left_comm u 4 u]
      omega
    obtain ⟨r,h0⟩ := ((div_iff _ _).mp db).2.2
    rw [←Nat.mul_assoc] at h0
    have rt : r=t := by
      have e : (4*u+1)*t=4*u*t+t := by rw [Nat.add_mul,Nat.one_mul]
      rcases Nat.lt_trichotomy r t with a|a|a
      · have := Nat.mul_le_mul_left (4*u+1) (show r+1≤t from a)
        rw [Nat.mul_succ] at this
        omega
      · exact a
      · have := Nat.mul_le_mul_left (4*u+1) (show t+1≤r from a)
        rw [Nat.mul_succ] at this
        omega
    rw [rt,Nat.add_mul,Nat.one_mul] at h0
    rw [show t=v by omega]
  · intro h
    obtain ⟨b,q,c,bu,ub,eq⟩ := choose_cap hu
    have vz := Nat.mul_le_mul_left u vu
    have uq := Nat.mul_le_mul ub ub
    have uz : 0<z := h.symm ▸ Nat.mul_pos (by omega) hv
    refine ⟨b,q,c,bu,ub,?_,?_,?_⟩
    · rw [Nat.mul_mul_mul_comm 2 b 2 b] at uq
      omega
    · exact (div_iff _ _).mpr ⟨by omega,by omega,v,by rw [h,Nat.mul_assoc]⟩
    · exact (div_iff _ _).mpr ⟨by omega,by omega,v,by
        rw [Nat.add_mul,Nat.one_mul,Nat.mul_assoc,h]⟩

def Chosen (x y z : Nat) := ∃u v, Order x y u v ∧ Ordered u v z

theorem chosen_iff (hx : 0<x) (hy : 2≤y) (hxy : x≠y) :
    Chosen x y z ↔ z=x*y := by
  constructor
  · rintro ⟨u,v,e,c⟩
    rcases (order_iff _ _ _ _).mp e with ⟨_,rfl,rfl⟩|⟨_,rfl,rfl⟩
    · exact (ordered_iff (by omega) (by omega) (by omega)).mp c
    · rw [Nat.mul_comm]
      exact (ordered_iff (by omega) (by omega) (by omega)).mp c
  · intro h
    by_cases e : y<x
    · exact ⟨x,y,(order_iff _ _ _ _).mpr (.inl ⟨e,rfl,rfl⟩),
        (ordered_iff (by omega) (by omega) (by omega)).mpr h⟩
    · exact ⟨y,x,(order_iff _ _ _ _).mpr (.inr ⟨by omega,rfl,rfl⟩),
        (ordered_iff (by omega) (by omega) (by omega)).mpr (by rw [h,Nat.mul_comm])⟩

def Five (x y z : Nat) := Chosen (2*x+1) (2*y+2) (4*z+4*x+2*y+2)

theorem five_iff (x y z : Nat) : Five x y z ↔ z=x*y := by
  rw [Five,chosen_iff (by omega) (by omega) (by omega)]
  rw [Nat.add_mul,Nat.one_mul,Nat.mul_add,Nat.mul_mul_mul_comm 2 x 2 y]
  omega

end Linear132.Arithmetic
