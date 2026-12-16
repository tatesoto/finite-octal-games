import MovingStrokeEnter
import MovingMixedImage

/-! Same-band splits outside the explicitly marked columns cannot
change the background value. This also treats both virtual tower
positions and the X₁ parity exception directly. -/
namespace Moving.AddressBook
open Moving.Addr Moving.Addr.Demand Moving.Catalogue
variable {n x y z i j a b u v s : Nat} {X Y : Mark} {I : Ink}

theorem HighSpot.sum_position (hn : 15≤n) (p : HighSpot n I x u X i j)
    (q : HighSpot n I y v Y a b) (h : x+y+(move n+s*span n)=z) :
    (z:Int)=X.addr n+Y.addr n+Addr.split n+((i:Int)+a+s)*C (ell n)+(-((j:Int)+b))*R (ell n) := by
  rw [←h,Int.natCast_add,Int.natCast_add,Int.natCast_add,Int.natCast_mul,split_eq,span_eq,
    p.coarse hn,q.coarse hn,Int.neg_mul,Int.add_mul,Int.add_mul,Int.add_mul]
  omega

theorem HighSpot.sum_column (hn : 15≤n) (p : HighSpot n I x u X i j)
    (q : HighSpot n I y v Y a b) (h : x+y+(move n+s*span n)=z) :
    (z:Int)%R (ell n)=(X.addr n+Y.addr n+Addr.split n)%R (ell n) := by
  rw [p.sum_position hn q h,Int.add_mul_emod_self_right,(formula (ell n)).2,
    ←Int.mul_assoc,Int.add_mul_emod_self_right]

theorem HighSpot.start_column (hn : 15≤n) (ho : n%2=1) (p : HighSpot n I x u X i j)
    (q : HighSpot n I y v Y a b) (h : x+y+(move n+s*span n)=z)
    (par : (u ^^^ v)%2=z%2) (e : starts (role n X) (role n Y)) :
    marked n (z%radix n) := by
  rcases start_case p.valid q.valid (shapen hn ho p.valid) (shapen hn ho q.valid) e with
    ⟨c,hc,w⟩|⟨rfl,rfl⟩
  · refine ⟨c,hc,?_⟩
    have f := p.sum_column hn q h
    rw [w.eq] at f
    have g : (↑(z%radix n):Int)=↑(loc n c%radix n) := by
      rw [Int.natCast_emod,Int.natCast_emod,loc_ok hn hc,radix_eq,f]
    omega
  · have hx : (x:Int)%2=1 := p.parity hn
    have hy : (y:Int)%2=0 := q.parity hn
    have hd := appended_odd n s
    have hv : u∈[9] := p.label.1
    simp at hv
    rw [hv,q.label.2 rfl] at par
    have ho' : 9 ^^^ (8:Nat)=1 := by decide
    rw [ho'] at par
    omega

theorem HighSpot.sum_exclusion (hn : 15≤n) (ho : n%2=1) (p : HighSpot n I x u X i j)
    (q : HighSpot n I y v Y a b) (h : x+y+(move n+s*span n)=z)
    (free : ¬marked n (z%radix n)) (hb : u/4=v/4) (par : (u ^^^ v)%2=z%2) :
    color n z=↑((u ^^^ v) ^^^ 2) := by
  have hr : relevant (role n X) (role n Y) u v := by
    have hx := at_parity hn ho p;have hy := at_parity hn ho q
    have hd := appended_odd n s
    have hlow : u ^^^ v<4 := (Bands.same_band 2 _ _).mpr hb
    apply Bool.and_eq_true_iff.mpr
    refine ⟨decide_eq_true (by omega),decide_eq_true ?_⟩
    rw [low_mod]
    omega
  have hp : permitted true (role n X) (role n Y) := by
    have g₁ : ¬starts (role n X) (role n Y) := fun e => free (p.start_column hn ho q h par e)
    have g₂ : ¬starts (role n Y) (role n X) := fun e => free (q.start_column (s:=s) hn ho p
      (by rw [Nat.add_comm y];exact h) (by rw [Nat.xor_comm];exact par) e)
    simp [permitted,g₁,g₂]
  have he : color n (X.addr n+Y.addr n+Addr.split n)=low (role n X) (role n Y) u v :=
    at_exclusion hn ho p.valid q.valid p.label q.label hp hr
  have hq : (X.addr n+Y.addr n+Addr.split n)%2 = low (role n X) (role n Y) u v%2 := by
    rw [←he];unfold color bg;split <;> omega
  have k : u ^^^ v≤3 := of_decide_eq_true (Bool.and_eq_true_iff.mp hr).1
  have pp (q r : Int) : (q+r*C (ell n))%2=q%2 := by
    unfold C;rw [show r*(100*T (ell n))=r*T (ell n)*100 by rw [Int.mul_comm (100:Int),Int.mul_assoc]];omega
  unfold color at he ⊢
  rw [p.sum_position hn q h,translate,periodic,he,pp,hq]
  unfold low
  rw [at_shift p,at_shift q]
  rcases (show u ^^^ v=0 ∨ u ^^^ v=1 ∨ u ^^^ v=2 ∨ u ^^^ v=3 by omega) with e|e|e|e
  all_goals rw [e]
  all_goals split <;> split <;> split <;> first | omega | decide

end Moving.AddressBook
