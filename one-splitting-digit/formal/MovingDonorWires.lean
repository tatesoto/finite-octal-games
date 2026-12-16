import MovingDonorFeed
import MovingHighSpot

/-! Every high request 4,…,15 is supplied by the split table except
the top tower at 4 and a gate requesting 8. -/
namespace Moving.Addr.Demand
variable {n : Nat} {x y z : Mark}
open Moving.AddressBook
variable {k s i j m : Nat} {b : Role} {I : Ink}

theorem wire_or_feed (hn : 15≤n) (ho : n%2=1) (hs : top n<I.s)
    (spot : HighSpot n I m (render n (J n) I m) x i j)
    (hk : 4≤k) (h16 : k<16) (hval : k<render n (J n) I m) :
    Bands.Feed (render n (J n) I) (lag n I.s) m k ∨ (m=crown n ∧ k=4) ∨
    ((∃ a, x=.X a ∨ x=.Y a) ∧ render n (J n) I m=11 ∧ k=8) := by
  rcases lower_alt _ spot.label.1 hk h16 hval with h|⟨hq,h⟩|⟨hb,h⟩
  · obtain ⟨b,he⟩ := covers _ h
    have hx : x=.X 1 → k≤7 := fun h => by
      have := spot.label.2 h;omega
    have hj : x≠.N := by
      intro hm
      have := spot.towerN hm
      omega
    refine .inl (fed hn ho hs spot.valid he hx ?_ (spot.normal hj) spot.coord)
    rw [whenNeeded]
    split
    · rename_i h
      obtain ⟨hu,hk⟩ := Bool.and_eq_true_iff.mp h
      obtain ⟨t,ht,hv⟩ := raised spot.label hu (of_decide_eq_true hk) hval
      exact spot.special t ht hv
    · exact spot.time
  · exact .inr (.inl ⟨spot.crown_eq (role_Q hq),h⟩)
  · exact .inr (.inr ⟨xy_of_role hb,h⟩)

open StopOctal

variable {F : Rules} {ι : Type} {d r t : ι} {A : Catalogue.Index d r t}
  {β : Nat} {N : Switch.Program ι}

def Control (F : Rules) (A : Catalogue.Index d r t) (β : Nat) (N : Switch.Program ι) :=
  ∀ k, unary A.n (leads A β N) k → allow F 1 k

theorem wire_from (x : Nat) {f : Nat → Nat} (hx : 0<x)
    (hm : x≤m) (hf : f x=k) (hw : allow F 1 (m-x)) : Bands.Wire F f m k :=
  ⟨m-x,hw,by omega,by rw [Nat.sub_sub_self hm];exact hf⟩

theorem from_Q (e : Control F A β N) (I : Ink) :
    Bands.Wire F (render A.n (J A.n) I) (crown A.n) 4 := by
  have h := height A.n
  have q := post A.n
  have v := slope A.n
  have g : (depth A.n)%2=1 := by
    unfold depth at *
    omega
  have lt : depth A.n*radix A.n<crown A.n := by
    have := Nat.mul_le_mul_right (radix A.n) (show depth A.n≤head A.n by omega)
    unfold crown
    omega
  refine ⟨depth A.n*radix A.n,e _ (.inr (.inr (.inl rfl))),lt,?_⟩
  have q := along_tower (i:=depth A.n) (J A.n) I (Nat.sub_pos_of_lt lt)
    (Nat.sub_add_cancel (Nat.le_of_lt lt))
  unfold Bands.Tower at q
  omega

theorem from_fixed (e : Control F A β N) {x y : Mark}
    (p : FixedLink A.n x y j)
    (hm : m+j*radix A.n=loc A.n x+i*span A.n)
    (hv : render A.n (J A.n) I (loc A.n y+i*span A.n)=k) :
    Bands.Wire F (render A.n (J A.n) I) m k := by
  obtain ⟨hx,hy,hj,ht,_⟩ := fixed_ok A.many p
  have u := gap (geometry A.many) hx hy ht
  rw [←loc_ok A.many hx,←loc_ok A.many hy,←radix_eq] at u
  have l : 3*span A.n<loc A.n y := (address (geometry A.many) hy).1
  have hjr := Nat.mul_le_mul_right (radix A.n) hj
  have v : loc A.n y+i*span A.n≤m := by omega
  apply wire_from _ (by omega) v hv
  apply e
  refine .inr (.inr (.inr (.inl ⟨x,y,j,p,?_⟩)))
  rw [Int.natCast_sub v,Int.natCast_add,←loc_ok A.many hx,←loc_ok A.many hy,←radix_eq,
    ←Int.natCast_mul]
  omega


theorem from_X (e : Control F A β N) {a : Nat}
    (spot : HighSpot A.n I m 11 (.X a) i j) :
    Bands.Wire F (render A.n (J A.n) I) m 8 := by
  have ha : a<A.n := spot.valid
  have hv := spot.special a rfl rfl
  obtain ⟨l,hl,he⟩ := spot.data (by simp) (by simp)
  change 11=I.pairInk (.X a) 2 8 i j l at he
  rcases spot.normal (by simp) with rfl|rfl
  · rw [Ink.pairInk,ite_eq_left rfl,ite_eq_left (show 2*I.s≤i by omega)] at he
    change 11=dropInk (a≠1 ∧ I.bit a (i+18*I.s)) 8 11 at he
    have hb : a≠1 ∧ I.bit a (i+18*I.s) := by
      apply Classical.byContradiction
      intro h
      rw [dropInk.false_at h] at he
      contradiction
    apply from_fixed e (.gate _ ha hb.1) spot.coord
    rw [(book A.many A.odd).main A.many (show Mark.valid A.n (.U a) from ⟨ha,hb.1⟩)
      (by simp) (by simp)]
    exact dropInk.true_at hb.2 _ _
  · simp [Ink.pairInk] at he
    split at he <;> omega

theorem master_8 (h : 2*I.s≤i) :
    render A.n (J A.n) I (loc A.n (.X 1)+i*span A.n)=8 := by
  have v : Mark.valid A.n (.X 1) := by
    have := A.many
    change 1<A.n
    omega
  rw [(book A.many A.odd).main A.many v (by simp) (by simp)]
  change I.pairInk (.X 1) 2 8 i 0 0=8
  rw [Ink.pairInk,ite_eq_left rfl,ite_eq_left h]
  exact dropInk.false_at (fun t => t.1 rfl) _ _

theorem Y_form {a : Nat} (spot : HighSpot A.n I m 11 (.Y a) i j) :
    5*I.s≤i ∧ (j=2 ∨ (j=0 ∧ ¬I.bit a (i+22*I.s))) := by
  obtain ⟨l,hl,he⟩ := spot.data (by simp) (by simp)
  change 11=I.pairInk (.Y a) 5 11 i j l at he
  rcases spot.normal (by simp) with rfl|rfl
  · rw [Ink.pairInk,ite_eq_left rfl] at he
    by_cases hw : 5*I.s≤i
    · refine ⟨hw,.inr ⟨rfl,?_⟩⟩
      rw [ite_eq_left hw] at he
      change 11=dropInk (I.bit a (i+22*I.s)) 11 8 at he
      intro hv
      rw [dropInk.true_at hv] at he
      contradiction
    · rw [ite_eq_right hw] at he;omega
  · refine ⟨?_,.inl rfl⟩
    simp [Ink.pairInk] at he
    omega

theorem from_twin (e : Control F A β N) {a : Nat}
    (spot : HighSpot A.n I m 11 (.Y a) i 2) :
    Bands.Wire F (render A.n (J A.n) I) m 8 := by
  have hv : a<A.n ∧ a≠1 := spot.valid
  exact from_fixed e (.master a hv.1 hv.2) spot.coord
    (master_8 (A:=A) (by have := (Y_form (A:=A) spot).1;omega))


end Moving.Addr.Demand
