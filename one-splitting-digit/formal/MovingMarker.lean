import MovingCounts

/-! Recover the full period from just one sampled column.  No other
columns, parity tests or bounds on the number of other marks enter
the argument.  A period of the whole word is a period of the sample,
then division by its stride gives a second period of that sample. -/
namespace Moving.Marker
open StopOctal

def marks (p : Nat → Prop) (c : Nat) :=
  ∃ t, ∀ i, t≤i → (¬p i ↔ c∣i ∨ c∣i+1)

def sample (p : Nat → Prop) (x d : Nat) (i : Nat) := p (x+d*i)

variable {p : Nat → Prop} {c x d h : Nat}

theorem forces (hc : 2<c) (m : marks p c) (e : Per p h) : c∣h := by
  obtain ⟨a,f⟩ := m
  obtain ⟨_,b,q⟩ := e
  let j := c*(a+b+1)
  have hj : a+b+1 ≤ j := Nat.le_mul_of_pos_left _ (by omega)
  have hz : c∣j := ⟨_,rfl⟩
  have step (i : Nat) (ha : a≤i) (hb : b≤i) (z : c∣i ∨ c∣i+1) :
      c∣i+h ∨ c∣i+h+1 := by
    apply (f _ (by omega)).mp
    rw [←q i hb]
    exact (f i ha).mpr z
  have u := step (j-1) (by omega) (by omega) (.inr (by rwa [Nat.sub_add_cancel (by omega)]))
  have v := step j (by omega) (by omega) (.inl hz)
  apply (Nat.dvd_add_iff_right hz).mpr
  rcases v with v|v
  · exact v
  rcases u with u|u
  · have e : c∣2 := by
      rw [show (2 : Nat)=j+h+1-(j-1+h) by omega]
      exact Nat.dvd_sub v u
    have := Nat.le_of_dvd (by decide : 0<2) e
    omega
  · rwa [show j+h=j-1+h+1 by omega]

theorem lift (hd : 0<d) (x : Nat) (e : Per p h) :
    Per (sample p x d) h := by
  obtain ⟨hh,t,f⟩ := e
  refine ⟨hh,t,fun i hi => ?_⟩
  have ht : t≤x+d*i := Nat.le_trans hi (Nat.le_trans (Nat.le_mul_of_pos_left i hd)
    (Nat.le_add_left _ _))
  unfold sample
  rw [Nat.mul_add,←Nat.add_assoc]
  exact period_multiple f _ ht d

theorem shrink (hd : 0<d) (x : Nat) {k : Nat} (e : Per p (d*k)) :
    Per (sample p x d) k := by
  obtain ⟨hh,t,f⟩ := e
  refine ⟨Nat.pos_of_mul_pos_left hh,t,fun i hi => ?_⟩
  have ht : t≤x+d*i := Nat.le_trans hi (Nat.le_trans (Nat.le_mul_of_pos_left i hd)
    (Nat.le_add_left _ _))
  unfold sample
  rw [Nat.mul_add,←Nat.add_assoc]
  exact f _ ht

theorem recover (hd : 0<d) (hc : 2<c) (scale : d∣c)
    (m : marks (sample p x d) c) (e : Per p h) : d*c∣h := by
  have hdv : d∣h := Nat.dvd_trans scale (forces hc m (lift hd x e))
  obtain ⟨k,rfl⟩ := hdv
  exact Nat.mul_dvd_mul_left d (forces hc m (shrink hd x e))

def R (l : Nat) := 2*100^(l+5)
def M (l : Nat) := 100^(l+8)
def C (l : Nat) := 2*M l*R l

theorem constants (l : Nat) : 0<2*R l ∧ 2<M l ∧ 2*R l∣M l := by
  have hu := Nat.pow_pos (n:=l+5) (by decide : 0<(100:Nat))
  have hm : M l=100^(l+5)*1000000 := by
    unfold M
    rw [show l+8=l+5+3 by omega,Nat.pow_add]
  rw [hm,R]
  refine ⟨by omega,by omega,250000,by omega⟩

/-- The powers of 100 used in the address layout. -/
theorem recover_physical (l : Nat) (m : marks (sample p x (2*R l)) (M l))
    (e : Per p h) : C l ∣ h := by
  obtain ⟨hd,hc,s⟩ := constants l
  rw [C,Nat.mul_assoc,Nat.mul_comm (M l),←Nat.mul_assoc]
  exact recover hd hc s m e

theorem least (l : Nat) (m : marks (sample p x (2*R l)) (M l))
    (e : Per p (C l)) : Least p (C l) :=
  ⟨e,fun _ q => Nat.le_of_dvd q.1 (recover_physical l m q)⟩

end Moving.Marker
