import One17Outcome

/-! The observation channel preserves all eventual periods, scaled by
1310720. An anchor using four fixed offsets suffices even if some
output zeros are absent. -/
namespace StopOctal.One17
variable {f : Nat → Nat} {n p k t : Nat}
set_option maxHeartbeats 1500000
set_option maxRecDepth 16384

def anchor (f : Nat → Nat) (n : Nat) :=
  f n=0 ∧ f (n+2)=0 ∧ f (n+4)≠0 ∧ f (n+6)≠0

def safe (m : Nat) :=
  m%P<128 ∧ m%2=0 ∧ m%P≠0 ∧ m%P≠6 ∧ m%P≠18

theorem Shape.columns (h : Shape f) (hn : 3*C≤n) (hz : f n=0) :
    (n%P<128 ∧ n%2=0) ∨ n%P=1926 := by
  rcases (h.loss_tail hn).mp hz with hd|⟨hi,hj,_⟩
  · right
    unfold P C X D at *;omega
  · exact .inl ⟨hi,hj⟩

theorem Shape.safe_zero (h : Shape f) (hn : 3*C≤n) (hs : safe n) :
    f n=0 := by
  apply (h.loss_tail hn).mpr
  refine .inr ⟨hs.1,hs.2.1,?_,?_,?_⟩
  · unfold safe P C X at *;omega
  · unfold safe P C R at *;omega
  · rintro ⟨hh,_⟩;unfold safe P C O at *;omega

theorem Shape.anchor_iff (h : Shape f) (hn : 3*C≤n) :
    anchor f n ↔ n%P=124 := by
  constructor
  · rintro ⟨h0,h2,h4,h6⟩
    have h0' := h.columns hn h0
    have h2' := h.columns (by omega) h2
    have h4' : ¬safe (n+4) := fun hi => h4 (h.safe_zero (by omega) hi)
    have h6' : ¬safe (n+6) := fun hi => h6 (h.safe_zero (by omega) hi)
    unfold safe P at *;omega
  · intro ha
    refine ⟨h.safe_zero hn ?_,h.safe_zero (by omega) ?_,?_,?_⟩
    · unfold safe P at *;omega
    · unfold safe P at *;omega
    · intro hz;have := h.columns (by omega) hz;unfold P at *;omega
    · intro hz;have := h.columns (by omega) hz;unfold P at *;omega

theorem Shape.marker (h : Shape f) (hn : 3*C≤n) (hx : n%P=6) :
    f n≠0 ↔ n%C=X := by
  rw [Ne,h.loss_tail hn]
  unfold tail P C X D R O at *
  constructor
  · intro he
    apply Classical.byContradiction
    intro hh
    exact he (.inr ⟨by omega,by omega,hh,by omega,fun ho => by have := ho.1;omega⟩)
  · rintro he (hm|⟨_,_,hm,_⟩) <;> omega

theorem anchor_shift (hp : PeriodFrom (fun n => f n=0) t p) (hn : t≤n) :
    anchor f n ↔ anchor f (n+p) := by
  unfold anchor Ne
  have hh (u : Nat) : (f (n+u)=0)=(f (n+p+u)=0) := by
    rw [show n+p+u=n+u+p by omega]
    exact hp _ (by omega)
  have h0 : (f n=0)=(f (n+p)=0) := hp n hn
  rw [h0,hh 2,hh 4,hh 6]

theorem Shape.divides (h : Shape f) (hp : PeriodFrom (fun n => f n=0) t p) :
    C∣p := by
  let u := (t+3)*C+124
  have hu : t≤u ∧ 3*C≤u ∧ u%P=124 := by unfold u P C;omega
  have hu' := (h.anchor_iff (n:=u+p) (by omega)).mp
    ((anchor_shift hp hu.1).mp ((h.anchor_iff hu.2.1).mpr hu.2.2))
  have hd : p%P=0 := by unfold P at *;omega
  let v := (t+3)*C+X
  have hv : t≤v ∧ 3*C≤v ∧ v%P=6 ∧ v%C=X := by
    refine ⟨?_,?_,?_,?_⟩
    · unfold v;exact Nat.le_trans (by omega : t ≤ t+3)
        (Nat.le_trans (Nat.le_mul_of_pos_right _ (by decide : 0<C)) (Nat.le_add_right _ _))
    · unfold v;exact Nat.le_trans (Nat.mul_le_mul_right C (by omega : 3≤t+3)) (Nat.le_add_right _ _)
    · unfold v;rw [Nat.add_mod,Nat.mul_mod,show C%P=0 by decide,Nat.mul_zero,Nat.zero_mod,Nat.zero_add];decide
    · unfold v;rw [Nat.add_comm,Nat.add_mul_mod_self_right];decide
  have hm := (h.marker hv.2.1 hv.2.2.1).mpr hv.2.2.2
  have hz : f (v+p)≠0 := fun he => hm ((hp v hv.1).mpr he)
  have hm' := (h.marker (n:=v+p) (by omega) (by rw [Nat.add_mod,hv.2.2.1,hd];decide)).mp hz
  have hu0 : ∀ x, x%C=X → (x+p)%C=X → p%C=0 := by
    intro x hx hxp
    unfold C X at hx hxp;unfold C;omega
  exact Nat.dvd_of_mod_eq_zero (hu0 _ hv.2.2.2 hm')

def HasPeriod (L : Nat → Prop) (p : Nat) := ∃ t, PeriodFrom L t p

theorem Shape.extract (h : Shape f) (hp : PeriodFrom (fun n => f n=0) t (k*C)) :
    PeriodFrom (visible f) t k := by
  intro i hi
  have hz : (f (i*C+O)=0)=(f (i*C+O+k*C)=0) := hp _ (by unfold C O;omega)
  rw [show i*C+O+k*C=(i+k)*C+O by rw [Nat.add_mul];omega] at hz
  have hh : ¬visible f i ↔ ¬visible f (i+k) := by
    rw [←h.output_read,←h.output_read,hz]
  exact propext ⟨fun e => Classical.byContradiction fun q => (hh.mpr q) e,
    fun e => Classical.byContradiction fun q => (hh.mp q) e⟩

theorem Shape.lift (h : Shape f) (hp : PeriodFrom (visible f) t k) :
    PeriodFrom (fun n => f n=0) ((t+3)*C) (k*C) := by
  intro i hi
  have hn : 3*C≤i := Nat.le_trans (Nat.mul_le_mul_right C (by omega : 3≤t+3)) hi
  have ht : t≤i/C := (Nat.le_div_iff_mul_le (by decide : 0<C)).mpr
    (Nat.le_trans (Nat.mul_le_mul_right C (by omega : t≤t+3)) hi)
  apply propext
  change f i=0 ↔ f (i+k*C)=0
  rw [h.loss_tail hn,h.loss_tail (Nat.le_trans hn (Nat.le_add_right i (k*C)))]
  unfold tail
  have hr (m : Nat) (he : C%m=0) : (i+k*C)%m=i%m := by
    rw [Nat.add_mod,Nat.mul_mod,he,Nat.mul_zero,Nat.zero_mod,Nat.add_zero,Nat.mod_mod]
  rw [hr C (by decide),hr P (by decide),hr 2 (by decide),
      Nat.add_mul_div_right _ _ (by decide : 0<C),hp _ ht]

theorem Shape.all_periods (h : Shape f) (p : Nat) :
    HasPeriod (fun n => f n=0) p ↔ ∃ k, p=k*C ∧ HasPeriod (visible f) k := by
  constructor
  · rintro ⟨t,ht⟩
    obtain ⟨k,hk⟩ := h.divides ht
    rw [Nat.mul_comm] at hk
    subst p
    exact ⟨k,rfl,t,h.extract ht⟩
  · rintro ⟨k,rfl,t,ht⟩
    exact ⟨_,h.lift ht⟩

theorem Shape.equivalence (h : Shape f) :
    EventuallyPeriodic (fun n => f n=0) ↔ EventuallyPeriodic (visible f) := by
  constructor
  · rintro ⟨t,p,hp,ht⟩
    obtain ⟨k,hk,u,hu⟩ := (h.all_periods p).mp ⟨t,ht⟩
    exact ⟨u,k,by unfold C at hk;omega,hu⟩
  · rintro ⟨t,k,hk,ht⟩
    exact ⟨_,k*C,Nat.mul_pos hk (by decide),h.lift ht⟩

end StopOctal.One17
