import MovingGridInput

/-! Grid geometry. Moving the subtracted unit of (16-1)·16^k
across the equality keeps all coefficients below 16. There is no
case analysis of the carries that an incorrect offset might make. -/
namespace Moving.Grid
open Moving.Early Moving.PowFilter

def wt (a i t : Nat) := if i=t then a else 0
def tail (a i : Nat) := if i=0 then 0 else a

theorem radix (a i : Nat) : a*16^i=wt a i 0+16*(tail a i*16^(i-1)) := by
  cases i with
  | zero => simp [tail,wt]
  | succ i =>
    simp only [wt,tail,Nat.succ_ne_zero,ite_false,Nat.zero_add,Nat.add_sub_cancel]
    rw [Nat.pow_succ,←Nat.mul_assoc,Nat.mul_comm _ 16]

theorem lower_wt (a i t : Nat) : wt a i t≤a := by unfold wt;split <;> omega

theorem next (a i t : Nat) : wt (tail a i) (i-1) t=wt a i (t+1) := by
  cases i with
  | zero => simp [tail,wt]
  | succ i => simp [tail,wt]

theorem coefficient {a b c : Nat} (h : a+b+c<16) (i j k t : Nat) :
    ((a*16^i+b*16^j+c*16^k)/16^t)%16=wt a i t+wt b j t+wt c k t := by
  induction t generalizing a b c i j k with
  | zero =>
    rw [Nat.pow_zero,Nat.div_one,radix a i,radix b j,radix c k]
    have ha := lower_wt a i 0
    have hb := lower_wt b j 0
    have hc := lower_wt c k 0
    omega
  | succ t ih =>
    have ha := lower_wt a i 0
    have hb := lower_wt b j 0
    have hc := lower_wt c k 0
    have half : (a*16^i+b*16^j+c*16^k)/16=
        tail a i*16^(i-1)+tail b j*16^(j-1)+tail c k*16^(k-1) := by
      rw [radix a i,radix b j,radix c k]
      omega
    have low : tail a i+tail b j+tail c k<16 := by
      unfold tail
      split <;> split <;> split <;> omega
    rw [Nat.pow_succ,Nat.mul_comm (16^t),←Nat.div_div_eq_div_mul,half,ih low,
      next,next,next]

def index (i j : Nat) := 16^i+4*16^j

theorem same {i j a b : Nat} (e : index i j=index a b) : i=a ∧ j=b := by
  have he : 1*16^i+4*16^j+0*16^0=1*16^a+4*16^b+0*16^0 := by
    simpa [index] using e
  have h := congrArg (fun n => n / 16^i % 16) he
  simp only [coefficient (by decide : 1+4+0<16),wt,ite_true,ite_self] at h
  have hi : i=a := by
    apply Classical.byContradiction
    intro hne
    rw [ite_eq_right (Ne.symm hne)] at h
    split at h <;> split at h <;> omega
  subst a
  unfold index at e
  exact ⟨rfl,(Nat.pow_right_inj (by decide : 1<(16:Nat))).mp (by omega)⟩

theorem horizontal {i j a b k : Nat} :
    index i j+15*16^k=index a b ↔ i=k ∧ a=i+1 ∧ b=j := by
  constructor
  · intro e
    unfold index at e
    have he : 1*16^i+4*16^j+1*16^(k+1)=1*16^a+4*16^b+1*16^k := by
      rw [Nat.pow_succ];omega
    have h := congrArg (fun n => n / 16^k % 16) he
    simp only [coefficient (by decide : 1+4+1<16),wt,ite_true,Nat.succ_ne_self,ite_false] at h
    have hi : i=k := by
      apply Classical.byContradiction
      intro hne
      rw [ite_eq_right hne] at h
      split at h <;> split at h <;> split at h <;> omega
    subst k
    have hu : index (i+1) j=index a b := by
      rw [index,index,Nat.pow_succ];omega
    exact ⟨rfl,(same hu).1.symm,(same hu).2.symm⟩
  · rintro ⟨rfl,rfl,rfl⟩
    rw [index,index,Nat.pow_succ];omega

theorem vertical {i j a b k : Nat} :
    index i j+60*16^k=index a b ↔ j=k ∧ a=i ∧ b=j+1 := by
  constructor
  · intro e
    unfold index at e
    have he : 1*16^i+4*16^j+4*16^(k+1)=1*16^a+4*16^b+4*16^k := by
      rw [Nat.pow_succ];omega
    have h := congrArg (fun n => n / 16^k % 16) he
    simp only [coefficient (by decide : 1+4+4<16),wt,ite_true,Nat.succ_ne_self,ite_false] at h
    have hj : j=k := by
      apply Classical.byContradiction
      intro hne
      rw [ite_eq_right hne] at h
      split at h <;> split at h <;> split at h <;> omega
    subst k
    have hu : index i (j+1)=index a b := by
      rw [index,index,Nat.pow_succ];omega
    exact ⟨rfl,(same hu).1.symm,(same hu).2.symm⟩
  · rintro ⟨rfl,rfl,rfl⟩
    rw [index,index,Nat.pow_succ];omega

theorem edge (t : Nat) : 51*index (2*t) 0=OneBit.boundary t := by
  rw [OneBit.boundary_time,index,Nat.pow_mul,Nat.pow_zero]

def bucket (c : Nat) : Sig := fun n => ∃ i, n=c*16^i

theorem zero_bucket (c n : Nat) : pure c 0 n ↔ bucket c n := by
  constructor
  · rintro ⟨j,hj,rfl⟩
    refine ⟨j/4,?_⟩
    rw [atom,show (16:Nat)=2^4 by decide,←Nat.pow_mul,show 4*(j/4)=j by omega]
  · rintro ⟨i,rfl⟩
    exact ⟨4*i,by omega,by rw [atom,Nat.pow_mul]⟩

theorem two_bucket (c n : Nat) : pure c 2 n ↔ bucket (4*c) n := by
  constructor
  · rintro ⟨j,hj,rfl⟩
    refine ⟨j/4,?_⟩
    have e : j=4*(j/4)+2 := by omega
    rw [atom,show (16:Nat)=2^4 by decide,←Nat.pow_mul,
      Nat.mul_comm 4 c,Nat.mul_assoc c,Nat.mul_comm 4]
    exact congrArg (fun t => c*2^t) e |>.trans (by rw [Nat.pow_add])
  · rintro ⟨i,rfl⟩
    refine ⟨4*i+2,by omega,?_⟩
    rw [atom,Nat.pow_add,Nat.pow_mul,Nat.mul_comm 4 c,Nat.mul_assoc c,Nat.mul_comm 4]

theorem grid {n : Nat} : both (bucket 1) (bucket 4) n ↔ ∃ i j, n=index i j := by
  constructor
  · rintro ⟨_,_,⟨i,rfl⟩,⟨j,rfl⟩,rfl⟩
    exact ⟨i,j,by simp [index]⟩
  · rintro ⟨i,j,rfl⟩
    exact ⟨_,_,⟨i,rfl⟩,⟨j,rfl⟩,by simp [index]⟩

def points (S : Nat → Nat → Prop) : Sig := fun n => ∃ i j, S i j ∧ n=index i j

theorem right (S : Nat → Nat → Prop) (a b : Nat) :
    both (points S) (bucket 15) (index a b) ↔ ∃ i, a=i+1 ∧ S i b := by
  constructor
  · rintro ⟨_,_,⟨i,j,hs,rfl⟩,⟨k,rfl⟩,e⟩
    obtain ⟨_,h,rfl⟩ := horizontal.mp e.symm
    exact ⟨i,h,hs⟩
  · rintro ⟨i,rfl,hs⟩
    exact ⟨_,_,⟨i,b,hs,rfl⟩,⟨i,rfl⟩,(horizontal.mpr ⟨rfl,rfl,rfl⟩).symm⟩

theorem up (S : Nat → Nat → Prop) (a b : Nat) :
    both (points S) (bucket 60) (index a b) ↔ ∃ j, b=j+1 ∧ S a j := by
  constructor
  · rintro ⟨_,_,⟨i,j,hs,rfl⟩,⟨k,rfl⟩,e⟩
    obtain ⟨_,rfl,h⟩ := vertical.mp e.symm
    exact ⟨j,h,hs⟩
  · rintro ⟨j,rfl,hs⟩
    exact ⟨_,_,⟨a,j,hs,rfl⟩,⟨j,rfl⟩,(vertical.mpr ⟨rfl,rfl,rfl⟩).symm⟩

end Moving.Grid
