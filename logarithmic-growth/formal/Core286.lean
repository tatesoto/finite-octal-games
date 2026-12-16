import Tables286

/-! Shifted coordinates, block notation and the induction predicate. -/
namespace Small286
open StopOctal
set_option maxHeartbeats 4000000
set_option maxRecDepth 30000

def C (j : Nat) : Nat := 400 * 2^j
theorem C0 : C 0 = 400 := rfl
theorem CS (j : Nat) : C (j+1) = 2*C j := by
  unfold C; rw [Nat.pow_succ,←Nat.mul_assoc,Nat.mul_comm _ 2]
theorem Cfacts (j : Nat) : 400 ≤ C j ∧ C j%40=0 ∧ j<C j := by
  induction j with
  | zero => decide
  | succ j ih => rw [CS]; omega
theorem Cstep {i j : Nat} (h : i < j) : 2*C i ≤ C j := by
  induction j with
  | zero => omega
  | succ j ih =>
    rw [CS]
    by_cases e : i=j
    · rw [e]; omega
    have := ih (by omega)
    omega

def Band (m k v : Nat) : Prop :=
  (k=1 ∧ m ∈ U ∧ v=u m) ∨
  ∃ j t, k=j+2 ∧ t ∈ V ∧ m+17=C j+t ∧ v=f t
def High (m : Nat) : Prop := ∃ k v, Band m k v
def G (m : Nat) := game rules (m-107)
def Pred (m : Nat) : Prop :=
  (∀ k v, Band m k v → G m = 4*k+v) ∧ (¬High m → G m=low m)
def Before (m : Nat) := ∀ x, 108 ≤ x → x < m → Pred x

theorem highU {x : Nat} (h : x ∈ U) : High x := ⟨1,u x,.inl ⟨rfl,h,rfl⟩⟩
theorem highV {x j t : Nat} (ht : t ∈ V) (h : x+17=C j+t) : High x :=
  ⟨j+2,f t,.inr ⟨j,t,rfl,ht,h,rfl⟩⟩

theorem band_bd {m k v : Nat} (h : Band m k v) : 0 < k ∧ v < 4 := by
  rcases h with (⟨rfl,hu,rfl⟩|⟨j,t,rfl,ht,_,rfl⟩)
  · exact ⟨by omega,(Ubd _ hu).2.2⟩
  · exact ⟨by omega,(Vbd _ ht).2⟩

theorem pref {m : Nat} (hm : 108 ≤ m) (hb : m ≤ 239) : Pred m := by
  have e : G m = if m ∈ U then 4+u m else low m := by
    unfold G
    rw [verified _ (by omega)]
    simp only [initial,ite_eq_right (show m-107 ≠ 0 by omega),show m-107+107=m by omega]
  constructor
  · rintro k v (⟨rfl,hu,rfl⟩|⟨j,t,_,_,eq,_⟩)
    · rw [e,ite_eq_left hu]
    · have := Cfacts j; omega
  · intro hn; rw [e,ite_eq_right (show m ∉ U from fun h => hn (highU h))]

theorem decomp {x : Nat} (p : Pred x) (h : 4 ≤ G x) :
    ∃ k v, Band x k v ∧ G x=4*k+v := by
  by_cases e : High x
  · obtain ⟨k,v,hb⟩ := e; exact ⟨k,v,hb,p.1 _ _ hb⟩
  · have := p.2 e; have := lowbd x; omega

theorem low_value {x : Nat} (p : Pred x) (h : G x < 4) : G x=low x := by
  apply p.2
  rintro ⟨k,v,hb⟩
  have := band_bd hb; have := p.1 _ _ hb; omega

def Move (m z : Nat) : Prop :=
  (m-107 ∈ allOut ∧ z=0) ∨
  (∃ h ∈ one, z=G (m-h)) ∨
  (∃ d ∈ shift, ∃ x y, 108 ≤ x ∧ 108 ≤ y ∧ x+y+d=m ∧ z=(G x ^^^ G y))

theorem move_iff {m : Nat} (hm : 240 ≤ m) (z : Nat) :
    MoveValue rules (game rules) (m-107) z ↔ Move m z := by
  simp only [MoveValue,bit0,bit1,bit2,two,List.mem_map,Move,G]
  constructor
  · rintro (h | ⟨d,hd,_,e⟩ | ⟨d,x,y,⟨k,hk,rfl⟩,hx,hy,eq,e⟩)
    · exact .inl h
    · exact .inr (.inl ⟨d,hd,by rw [show m-d-107=m-107-d by omega]; exact e⟩)
    · exact .inr (.inr ⟨k,hk,x+107,y+107,by omega,by omega, by omega, by simpa using e⟩)
  · rintro (h | ⟨l,hl,e⟩ | ⟨k,hk,x,y,hx,hy,eq,e⟩)
    · exact .inl h
    · have := Obd _ hl
      exact .inr (.inl ⟨l,hl,by omega,by rw [show m-107-l=m-l-107 by omega]; exact e⟩)
    · exact .inr (.inr ⟨k+107,x-107,y-107,⟨k,hk,rfl⟩,by omega,by omega,by omega,e⟩)

theorem mexG {m : Nat} (hm : 240 ≤ m) : IsMex (Move m) (G m) :=
  (game_spec rules (m-107)).convert (move_iff hm)

theorem xhi (x y : Nat) : (x ^^^ y)/4 = x/4 ^^^ y/4 := by
  rw [show 4=2*2 by rfl,←Nat.div_div_eq_div_mul,←Nat.div_div_eq_div_mul,
      ←Nat.div_div_eq_div_mul,Nat.xor_div_two,Nat.xor_div_two]
theorem xlo (x y : Nat) : (x ^^^ y)%4 = x%4 ^^^ y%4 := Nat.xor_mod_two_pow (n:=2)
theorem xpar (x y : Nat) : (x ^^^ y)%2 = x%2 ^^^ y%2 := Nat.xor_mod_two_pow (n:=1)
theorem xzero {x y : Nat} (h : x ^^^ y = 0) : x=y := by
  have := congrArg (fun n => n ^^^ y) h
  simpa only [Nat.xor_assoc,Nat.xor_self,Nat.zero_xor,Nat.xor_zero] using this
theorem xeq {x y k i j : Nat} (hx : x=4*k+i) (hy : y=4*k+j) (hi : i<4) (hj : j<4) :
    x ^^^ y = i ^^^ j := by
  have t := xhi x y
  have u := xlo x y
  rw [show x/4=k by omega,show y/4=k by omega,Nat.xor_self] at t
  rw [show x%4=i by omega,show y%4=j by omega] at u
  omega

theorem xmix {x y k i : Nat} (hx : x=4*k+i) (hi : i<4) (hy : y<4) :
    x ^^^ y = 4*k+(i ^^^ y) := by
  have t := xhi x y
  have u := xlo x y
  rw [show x/4=k by omega,show y/4=0 by omega,Nat.xor_zero] at t
  rw [show x%4=i by omega,show y%4=y by omega] at u
  omega

end Small286


/-! Low options: all three other labels, and the exact support of the fourth. -/
namespace Small286
open StopOctal
set_option maxHeartbeats 4000000
set_option maxRecDepth 30000

theorem one_ne {m h : Nat} (hm : 240 ≤ m) (ih : Before m) (hh : h ∈ one) :
    G (m-h) ≠ B m := by
  have := Obd _ hh
  intro e
  have p := ih (m-h) (by omega) (by omega)
  have hg := Bbd m
  have e' := low_value p (by omega)
  rw [low_eq (by omega)] at e'
  have r := avoidTable (m%40) (List.mem_range.mpr (by omega)) h hh
  rw [← Bmod m, Bcongr (n:=m%40+120-h) (m:=m-h) (by omega)] at r
  exact r (e'.symm.trans e)

theorem not_both {m h l : Nat} (hm : 240 ≤ m) (hh : h ∈ pairA) (hl : l ∈ pairB)
    (ha : High (m-h)) (hb : High (m-l)) : False := by
  have hs := CAbd h hh
  have ls := CBbd l hl
  rcases ha with ⟨_,_,(⟨_,ha,_⟩|⟨i,t,_,ha,ea,_⟩)⟩ <;>
    rcases hb with ⟨_,_,(⟨_,hb,_⟩|⟨j,w,_,hb,eb,_⟩)⟩
  · have := gapU h hh l hl _ ha _ hb (by omega); omega
  · have := Ubd _ ha; have := Cfacts j; omega
  · have := Ubd _ hb; have := Cfacts i; omega
  · have := Vbd t ha; have := Vbd w hb
    have := Cfacts i; have := Cfacts j
    rcases Nat.lt_trichotomy i j with he|he|he
    · have := Cstep he; omega
    · subst j; exact gapV h hh l hl t ha w hb (by omega)
    · have := Cstep he; omega

theorem backup {m z : Nat} (hm : 240 ≤ m) (ih : Before m) (hz : z<4) (he : z≠B m) :
    Move m z := by
  obtain ⟨⟨h,hh,eh⟩,⟨l,hl,el⟩⟩ :=
    backupTable (m%40) (List.mem_range.mpr (by omega)) z (List.mem_range.mpr hz)
                (by rw [← Bmod m]; exact he)
  have useDonor (a : Nat) (ha : 0<a ∧ a ≤ 119) (hn : ¬High (m-a))
      (e : donor (m%40) z a) : Move m z := by
    have p := ih (m-a) (by omega) (by omega)
    have ev := p.2 hn
    rw [low_eq (by omega), Bcongr (n:=m-a) (m:=m%40+120-a) (by omega)] at ev
    rcases e with (⟨ho,eo⟩ | ⟨d,hd,lo,hi,ed⟩)
    · exact .inr (.inl ⟨a,ho,(ev.trans eo).symm⟩)
    · have small : ¬High (a-d) := by
        rintro ⟨_,_,(⟨_,hu,_⟩ | ⟨j,t,_,_,ec,_⟩)⟩
        · have := Ubd _ hu; omega
        · have := Cfacts j; omega
      have ef := (ih (a-d) lo (by omega)).2 small
      refine .inr (.inr ⟨d,hd,m-a,a-d,by omega,lo,by omega,?_⟩)
      rw [ev,ef,ed]
  by_cases e : High (m-h)
  · exact useDonor l (CBbd l hl) (not_both hm hh hl e) el
  · exact useDonor h (CAbd h hh) e eh

theorem xor_parity {m x y d : Nat} (h : x+y+d=m) (hd : d ∈ shift)
    (px : Pred x) (py : Pred y) (hx : G x < 4) (hy : G y < 4) :
    B m ≠ G x ^^^ G y := by
  have := Dbd _ hd
  have := Bbd m
  have := lowbd x; have := lowbd y
  intro e
  have g := congrArg (· % 2) e
  rw [xpar,low_value px hx,low_value py hy] at g
  rcases (show low x%2=0 ∨ low x%2=1 by omega) with h1|h1 <;>
    rcases (show low y%2=0 ∨ low y%2=1 by omega) with h2|h2 <;>
    rw [h1,h2] at g <;> simp at g <;> omega

theorem forced {m : Nat} (hm : 240 ≤ m) (ih : Before m) (hit : Move m (B m)) : High m := by
  rcases hit with (⟨hn,_⟩|⟨h,hh,e⟩|⟨d,hd,x,y,hx,hy,eq,e⟩)
  · obtain ⟨t,ht,et⟩ := wholeOnly _ hn (by omega)
    exact highV (j:=0) ht (by rw [C0]; omega)
  · exact False.elim (one_ne hm ih hh e.symm)
  · have px := ih x hx (by omega)
    have py := ih y hy (by omega)
    have hb := Bbd m
    have eg : G x/4=G y/4 := xzero (by rw [←xhi,←e]; omega)
    by_cases hsmall : G x<4
    · exact False.elim (xor_parity eq hd px py hsmall (by omega) e)
    obtain ⟨k,i,hxi,ex⟩ := decomp px (by omega)
    obtain ⟨l,j,hyj,ey⟩ := decomp py (by omega)
    have hi := band_bd hxi; have hj := band_bd hyj
    have ekl : k=l := by omega
    subst l
    rw [xeq ex ey hi.2 hj.2] at e
    rcases hxi with (⟨hk,hu,rfl⟩|⟨a,t,hk,ht,et,rfl⟩) <;>
      rcases hyj with (⟨hl,hv,rfl⟩|⟨b,w,hl,hw,ew,rfl⟩)
    · obtain ⟨t,ht,et⟩ := earlyOnly _ hu _ hv _ hd (by rw [eq]; exact e.symm)
      exact highV (j:=0) ht (by rw [C0]; omega)
    · omega
    · omega
    · have ab : b=a := by omega
      subst b
      have ca := Cfacts a
      obtain ⟨r,hr,er⟩ := nextOnly _ ht _ hw _ hd
        (e.symm.trans (Bcongr (by omega)))
      exact highV (j:=a+1) hr (by rw [CS]; omega)

theorem hit_group {m j t : Nat} (hm : 240 ≤ m) (ih : Before m) (ht : t∈V) (eq : m+17=C j+t) :
    Move m (B m) := by
  cases j with
  | zero =>
    rw [C0] at eq
    rcases earlyHit t ht with (⟨h,e⟩|⟨i,hi,l,hl,d,hd,ee,e⟩)
    · rw [show 400+t-124=m-107 by omega] at h
      rw [show 400+t-17=m by omega] at e
      exact .inl ⟨h,e⟩
    · have bi := Ubd i hi; have bl := Ubd l hl
      have pi := ih i (by omega) (by omega)
      have pl := ih l (by omega) (by omega)
      have ei := pi.1 1 (u i) (.inl ⟨rfl,hi,rfl⟩)
      have el := pl.1 1 (u l) (.inl ⟨rfl,hl,rfl⟩)
      refine .inr (.inr ⟨d,hd,i,l,by omega,by omega,by omega,?_⟩)
      rw [xeq ei el bi.2.2 bl.2.2,e,show i+l+d=m by omega]
  | succ j =>
    rw [CS] at eq
    have c := Cfacts j
    obtain ⟨i,hi,l,hl,d,hd,ee,e⟩ := nextHit t ht
    have bi := Vbd _ hi; have bl := Vbd _ hl
    let x := C j+i-17
    let y := C j+l-17
    have px := ih x (by unfold x; omega) (by unfold x; omega)
    have py := ih y (by unfold y; omega) (by unfold y; omega)
    have ex := px.1 (j+2) (f i) (.inr ⟨j,i,rfl,hi,by unfold x; omega,rfl⟩)
    have ey := py.1 (j+2) (f l) (.inr ⟨j,l,rfl,hl,by unfold y; omega,rfl⟩)
    refine .inr (.inr ⟨d,hd,x,y,by unfold x; omega,by unfold y; omega,by unfold x y; omega,?_⟩)
    rw [xeq ex ey bi.2 bl.2,e]
    exact Bcongr (by omega)

end Small286
