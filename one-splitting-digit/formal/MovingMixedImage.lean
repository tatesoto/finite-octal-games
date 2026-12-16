import MovingMixedRoles
import MovingDonorFeed
import MovingStamp

/-! Advance only when the target admits a physical high/low contact.
All time and parity inequalities are uniform in the gate and delay counts. -/
namespace Moving.Addr.Demand
variable {n : Nat} {x y z : Mark}
open Moving.AddressBook
variable {m p i j l w u v : Nat} {I : Ink}

theorem offset_limit (a : HighSpot n I m u x i j) : j*radix n≤2*span n := by
  have h : j≤2*(depth n+1) := by
    rcases a.index with h|h|h
    · omega
    · omega
    · have := a.towerN h;omega
  unfold span
  rw [←Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ h

theorem room (hn : 15≤n) (a : HighSpot n I m u x i j) :
    span n+(info (role n x)).lead*I.s*span n < m := by
  have hm := a.coord
  have hx : 3*span n<loc n x := (address (geometry hn) a.valid).1
  have := offset_limit a
  have := Nat.mul_le_mul_right (span n) a.time
  omega

theorem early (hn : 15≤n) (hs : top n<I.s) (a : HighSpot n I m u x i j)
    (b : HighSpot n I p v y l w) (ht : p+lag n I.s<m)
    (h : (info (role n x)).early) :
    (info (role n y)).lead<(info (role n x)).lead := by
  apply Nat.lt_of_not_ge
  intro e
  have hm := a.coord
  have hx : loc n x<top n*span n := (address (geometry hn) a.valid).2
  have hp := room hn b
  have hu := Nat.mul_le_mul_right (span n) (Nat.le_of_lt hs)
  have hi := Nat.mul_le_mul_right (span n) (a.first h)
  have hv := Nat.mul_le_mul_right (span n) (Nat.mul_le_mul_right I.s e)
  rw [Nat.succ_mul] at hi
  unfold lag at ht
  omega

theorem can_test (hn : 15≤n) (hs : top n<I.s) (a : HighSpot n I m u x i j)
    (b : HighSpot n I p v y l w) (ht : p+lag n I.s<m)
    (hl : u<16) (h : ¬insured (role n x) (role n y)) :
    permitted false (role n x) (role n y) := by
  have hx := no_end a.label.1 hl

  have hx' : endRole (role n x)=false := by simpa using hx
  have h' : insured (role n x) (role n y)=false := by simpa using h
  by_cases he : (info (role n x)).early
  · have hw := early hn hs a b ht he
    simp [permitted,hx',h',he,hw]
  · have he' : (info (role n x)).early=false := by simpa using he
    simp [permitted,hx',h',he']

theorem at_shift (a : HighSpot n I m u x i j) :
    shift (role n x)=if j%2=0 then 0 else 2 := by
  rw [shift_rule]
  by_cases hx : x=.N
  · have hv := a.towerN hx
    rw [ite_eq_left hx,ite_eq_right (by omega)]
  · rw [ite_eq_right hx,ite_eq_left (by have := a.normal hx;omega)]

theorem at_parity (hn : 15≤n) (ho : n%2=1) (a : HighSpot n I m u x i j) :
    (m:Int)%2=(info (role n x)).base%2 := by
  have h := congrArg (·%2) a.coord
  simp only [Nat.add_mod,Nat.mul_mod,even,span_even,Nat.mul_zero,Nat.mod_mod] at h
  rw [←(reads hn ho a.valid).2.2,←x.ground_parity n,←x.par hn a.valid,
    ←loc_ok hn a.valid]
  omega

theorem low_mod (n : Nat) (x y : Mark) (u v : Nat) :
    low (role n x) (role n y) u v%2=↑((u ^^^ v)%2) := by
  unfold low
  change _ % (↑(2:Nat):Int)=_
  rw [←Int.natCast_emod]
  have e (a b : Nat) : (a ^^^ b)%2=a%2 ^^^ b%2 := Nat.xor_mod_two_pow (n:=1)
  rw [e,e,e,shift_rule,shift_rule]
  split <;> split <;> simp

theorem is_relevant (hn : 15≤n) (ho : n%2=1)
    (a : HighSpot n I m u x i j) (b : HighSpot n I p v y l w)
    (ht : p+lag n I.s<m) (hband : v/4=u/4)
    (hpar : (v ^^^ u)%2=(m-(p+lag n I.s))%2) :
    relevant (role n x) (role n y) u v := by
  have hv : u ^^^ v <4 := (Bands.same_band 2 _ _).mpr hband.symm
  rw [Nat.xor_comm] at hpar
  apply Bool.and_eq_true_iff.mpr
  refine ⟨decide_eq_true (show u ^^^ v≤3 by omega),decide_eq_true ?_⟩

  have h := at_parity hn ho a
  have e := at_parity hn ho b
  have g : lag n I.s%2=1 := appended_odd _ _
  rw [low_mod]
  omega

theorem difference (hn : 15≤n) (a : HighSpot n I m u x i j)
    (b : HighSpot n I p v y l w) (ht : p+lag n I.s<m) :
    (↑(m-(p+lag n I.s)):Int) = x.addr n-y.addr n-split n+
      ((i:Int)-l-I.s)*C (ell n)+((w:Int)-j)*R (ell n) := by
  rw [Int.natCast_sub (Nat.le_of_lt ht),Int.natCast_add,lag,
    Int.natCast_add,Int.natCast_mul,span_eq,split_eq,a.coarse hn,b.coarse hn]
  rw [Int.sub_mul,Int.sub_mul,Int.sub_mul]
  omega

theorem difference_mod (hn : 15≤n) (a : HighSpot n I m u x i j)
    (b : HighSpot n I p v y l w) (ht : p+lag n I.s<m) :
    (↑(m-(p+lag n I.s)):Int)%R (ell n)=(x.addr n-y.addr n-split n)%R (ell n) := by
  rw [difference hn a b ht,Int.add_mul_emod_self_right,(formula (ell n)).2,
    ←Int.mul_assoc,Int.add_mul_emod_self_right]

theorem root_agree (hn : 15≤n) (ho : n%2=1)
    (a : HighSpot n I m u x i j) (b : HighSpot n I p v y l w) (ht : p+lag n I.s<m)
    (hp : permitted false (role n x) (role n y)) (hr : relevant (role n x) (role n y) u v) :
    color n ↑(m-(p+lag n I.s))=↑((v ^^^ u) ^^^ 2) := by
  have he : color n (x.addr n-y.addr n-split n)=low (role n x) (role n y) u v :=
    at_exclusion hn ho a.valid b.valid a.label b.label hp hr
  have hq : (x.addr n-y.addr n-split n)%2 = low (role n x) (role n y) u v%2 := by
    rw [←he]
    unfold color bg
    split <;> omega
  have h : u ^^^ v≤3 := of_decide_eq_true (Bool.and_eq_true_iff.mp hr).1
  have periodic_parity (q r : Int) : (q+r*C (ell n))%2=q%2 := by
    unfold C;rw [show r*(100*T (ell n))=r*T (ell n)*100 by rw [Int.mul_comm (100:Int),Int.mul_assoc]];omega
  unfold color at he ⊢
  rw [difference hn a b ht,translate,periodic,he,periodic_parity,hq,Nat.xor_comm v]
  unfold low
  rw [at_shift a,at_shift b]
  rcases (show u ^^^ v=0 ∨ u ^^^ v=1 ∨ u ^^^ v=2 ∨ u ^^^ v=3 by omega) with h|h|h|h
  all_goals rw [h]
  all_goals split <;> split <;> split <;> first | omega | decide


end Moving.Addr.Demand
