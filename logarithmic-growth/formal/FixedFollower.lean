import PaperStatements

/-! Fixed followers of the variable heap. This extension uses only the
previous physical formulas; it does not assume a disjunctive-sum oracle. -/
open StopOctal StopOctal.NormalPlay
set_option maxHeartbeats 4000000

namespace FixedFollower
def EP (P : Nat → Prop) := ∃ N p : Nat, 0<p ∧ ∀ n≥N, P (n+p) ↔ P n

theorem agrees (R : Rules) (L : List Nat) (n : Nat) :
    losing R (n::L) ↔ game R n=value R L := by
  rw [zero_iff,value]
  constructor
  · intro h
    have t := congrArg (· ^^^ value R L) h
    simpa only [Nat.xor_assoc,Nat.xor_self,Nat.xor_zero,Nat.zero_xor] using t
  intro h
  rw [h,Nat.xor_self]

theorem iter {P : Nat → Prop} {N p n : Nat} (hn : N≤n)
    (h : ∀ i≥N,P (i+p) ↔ P i) (k : Nat) : P (n+k*p) ↔ P n := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul,←Nat.add_assoc]
    exact (h _ (by omega)).trans ih
end FixedFollower

namespace Shift286
open Small286 (U V f B Bcongr Bbd Ubd Vbd low_eq)
open FixedFollower
variable {S z : Nat}

theorem late_band (hr : S%40=0) {n : Nat} (hn : C S (z+1)≤n) :
    game (rules S) n = B (n+107) ∨
      z < game (rules S) n ∧ (B (n+107)=0 ∨ B (n+107)=1) := by
  have c := Cfacts hr (z+1)
  have q := exact_word hr (n+107) (by omega)
  have copy : G S (n+107)=game (rules S) n := by simp [G]
  by_cases h : High S (n+107)
  · obtain ⟨k,v,b⟩ := h
    have e := q.1 k v b
    rw [copy] at e
    rcases b with (⟨_,hu,_⟩|⟨j,t,hj,ht,he,hv⟩)
    · have := Ubd _ hu;omega
    have h1 := Vbd _ ht
    have h2 := Cfacts hr j
    have hi : z<j := by
      apply Classical.byContradiction
      intro h
      have := Cstep (S:=S) (i:=j) (j:=z+1) (by omega)
      omega
    right;refine ⟨by omega,?_⟩
    have h0 : C S j%40=0 := by
      cases j with
      | zero => omega
      | succ i => rw [CS];have := Cfacts hr i;omega
    have hb : ∀ t∈V,B (23+t)=0 ∨ B (23+t)=1 := by decide +kernel
    rw [Bcongr (m:=23+t) (by omega)]
    exact hb _ ht
  left
  rw [←copy,q.2 h,low_eq (by omega)]

theorem finite_level (hr : S%40=0) (hz : 4≤z) :
    ∀ n, C S (z+1)≤n → game (rules S) n≠z := by
  intro n hn
  have := Bbd (n+107)
  rcases late_band hr hn with g|g <;> omega

theorem indicator_tail (hr : S%40=0) (hz : ¬(z=0 ∨ z=1)) :
    ∀ n, C S (z+1)≤n → (game (rules S) n=z ↔ B (n+107)=z) := by
  intro n hn
  rcases late_band hr hn with g|g <;> omega

theorem puncture (hr : S%40=0) {t : Nat} (ht : t∈V) (hz : B (23+t)=z) :
    ¬EP (fun n => game (rules S) n=z) := by
  rintro ⟨N,p,hp,e⟩
  let j := N+40*p+124+1
  have c := Cfacts hr j
  have hj : j=N+40*p+124+1 := rfl
  have h0 : C S j%40=0 := by
    change C S (N+40*p+124+1)%40=0
    rw [CS]
    have := Cfacts hr (N+40*p+124)
    omega
  let n := C S j+t-124
  have hn : N≤n := by unfold n;omega
  have en : n+124=C S j+t := by unfold n;omega
  have high := occurrence hr ht en
  have hb := Bbd (23+t)
  let x := n+40*p+107
  have hx : x+17=C S j+t+40*p := by unfold x;omega
  have b := Vbd _ ht
  have gap := clearGap hr (j:=j) (x:=x) (by omega) (by rw [CS];omega)
  have ev := (exact_word hr x (by omega)).2 gap
  rw [low_eq (by omega),Bcongr (n:=x) (m:=23+t) (by omega),hz] at ev
  unfold G at ev
  rw [show x-107=n+40*p by unfold x;omega] at ev
  have t0 := (iter (P:=fun q => game (rules S) q=z) hn e 40).mp ev
  omega

theorem indicator_nonperiodic (hr : S%40=0) (z : Nat) :
    ¬EP (fun n => game (rules S) n=z) ↔ z=0 ∨ z=1 := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro t
    refine h ⟨C S (z+1),40,by decide,fun n hn => ?_⟩
    dsimp only
    rw [indicator_tail hr t _ (show C S (z+1)≤n+40 by omega),
      indicator_tail hr t _ hn,Bcongr (n:=n+40+107) (m:=n+107) (by omega)]
  rintro (rfl|rfl)
  · exact puncture hr (t:=0) (by decide) (by decide +kernel)
  · exact puncture hr (t:=5) (by decide) (by decide +kernel)

theorem fixed_sum (hr : S%40=0) (L : List Nat) :
    ¬EP (fun n => losing (rules S) (n::L)) ↔
      value (rules S) L=0 ∨ value (rules S) L=1 := by
  simp only [FixedFollower.agrees]
  exact indicator_nonperiodic hr _

#print axioms finite_level
#print axioms indicator_tail
#print axioms indicator_nonperiodic
#print axioms fixed_sum
end Shift286

namespace Shift466
open Small466 (U V f B Bcongr Bbd Ubd Vbd low_eq)
open FixedFollower
variable {S z : Nat}

theorem late_band (hr : S%64=0) {n : Nat} (hn : C S (z+1)≤n) :
    game (rules S) n = B (n+199) ∨
      z < game (rules S) n ∧ (B (n+199)=2 ∨ B (n+199)=3) := by
  have c := Cfacts hr (z+1)
  have q := exact_word hr (n+199) (by omega)
  have copy : G S (n+199)=game (rules S) n := by simp [G]
  by_cases h : High S (n+199)
  · obtain ⟨k,v,b⟩ := h
    have e := q.1 k v b
    rw [copy] at e
    rcases b with (⟨_,hu,_⟩|⟨j,t,hj,ht,he,hv⟩)
    · have := Ubd _ hu;omega
    have h1 := Vbd _ ht
    have h2 := Cfacts hr j
    have hi : z<j := by
      apply Classical.byContradiction
      intro h
      have := Cstep (S:=S) (i:=j) (j:=z+1) (by omega)
      omega
    right;refine ⟨by omega,?_⟩
    have h0 : C S j%64=0 := by
      cases j with
      | zero => omega
      | succ i => rw [CS];have := Cfacts hr i;omega
    have hb : ∀ t∈V,B (51+t)=2 ∨ B (51+t)=3 := by decide +kernel
    rw [Bcongr (m:=51+t) (by omega)]
    exact hb _ ht
  left
  rw [←copy,q.2 h,low_eq (by omega)]

theorem finite_level (hr : S%64=0) (hz : 4≤z) :
    ∀ n, C S (z+1)≤n → game (rules S) n≠z := by
  intro n hn
  have := Bbd (n+199)
  rcases late_band hr hn with g|g <;> omega

theorem indicator_tail (hr : S%64=0) (hz : ¬(z=2 ∨ z=3)) :
    ∀ n, C S (z+1)≤n → (game (rules S) n=z ↔ B (n+199)=z) := by
  intro n hn
  rcases late_band hr hn with g|g <;> omega

theorem puncture (hr : S%64=0) {t : Nat} (ht : t∈V) (hz : B (51+t)=z) :
    ¬EP (fun n => game (rules S) n=z) := by
  rintro ⟨N,p,hp,e⟩
  let j := N+64*p+212+1
  have c := Cfacts hr j
  have hj : j=N+64*p+212+1 := rfl
  have h0 : C S j%64=0 := by
    change C S (N+64*p+212+1)%64=0
    rw [CS]
    have := Cfacts hr (N+64*p+212)
    omega
  let n := C S j+t-212
  have hn : N≤n := by unfold n;omega
  have en : n+212=C S j+t := by unfold n;omega
  have high := occurrence hr ht en
  have hb := Bbd (51+t)
  let x := n+64*p+199
  have hx : x+13=C S j+t+64*p := by unfold x;omega
  have b := Vbd _ ht
  have gap := clearGap hr (j:=j) (x:=x) (by omega) (by rw [CS];omega)
  have ev := (exact_word hr x (by omega)).2 gap
  rw [low_eq (by omega),Bcongr (n:=x) (m:=51+t) (by omega),hz] at ev
  unfold G at ev
  rw [show x-199=n+64*p by unfold x;omega] at ev
  have t0 := (iter (P:=fun q => game (rules S) q=z) hn e 64).mp ev
  omega

theorem indicator_nonperiodic (hr : S%64=0) (z : Nat) :
    ¬EP (fun n => game (rules S) n=z) ↔ z=2 ∨ z=3 := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro t
    refine h ⟨C S (z+1),64,by decide,fun n hn => ?_⟩
    dsimp only
    rw [indicator_tail hr t _ (show C S (z+1)≤n+64 by omega),
      indicator_tail hr t _ hn,Bcongr (n:=n+64+199) (m:=n+199) (by omega)]
  rintro (rfl|rfl)
  · exact puncture hr (t:=0) (by decide) (by decide +kernel)
  · exact puncture hr (t:=1) (by decide) (by decide +kernel)

theorem fixed_sum (hr : S%64=0) (L : List Nat) :
    ¬EP (fun n => losing (rules S) (n::L)) ↔
      value (rules S) L=2 ∨ value (rules S) L=3 := by
  simp only [FixedFollower.agrees]
  exact indicator_nonperiodic hr _

#print axioms finite_level
#print axioms indicator_tail
#print axioms indicator_nonperiodic
#print axioms fixed_sum
end Shift466

