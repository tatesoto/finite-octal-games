import ShiftRules466
/-! Fixed coordinate m=n+199. Compared with a coordinate n+199+S,
    this subtracts S from every center and adds S in the split equation. -/
namespace Shift466
open StopOctal
open Small466 (U V f u B Bbd low lowbd low_eq initial Obd Dbd Ubd Vbd shift one Bmod Bcongr avoidTable earlyOnly earlyHit nextOnly nextHit localTable coverU coverV pairA pairB CAbd CBbd gapU xhi xlo xpar xzero xeq xmix encode gapV donor)
set_option maxHeartbeats 4000000
set_option maxRecDepth 30000
variable {S : Nat}

theorem validDigits (S n : Nat) : (rules S).digit n<8 := by
  have h : ∀ x y z, encode x y z<8 := by decide +kernel
  apply h

theorem bit0 (S n : Nat) : allow (rules S) 0 n ↔ n∈allOut S := by
  have e : ∀ x y z, (encode x y z).testBit 0=x := by decide +kernel
  simp only [allow,rules,variant,e,decide_eq_true_eq]
  exact ⟨fun h => h.2.2,fun h => ⟨by simp [allOut] at h;omega,by simp [allOut] at h;omega,h⟩⟩

theorem bit1 (S n : Nat) : allow (rules S) 1 n ↔ n∈one := by
  have e : ∀ x y z, (encode x y z).testBit 1=y := by decide +kernel
  simp only [allow,rules,variant,e,decide_eq_true_eq]
  constructor
  · exact fun h => h.2.2
  · intro h;have := Obd n h;exact ⟨by omega,by omega,h⟩

theorem bit2 (S n : Nat) : allow (rules S) 2 n ↔ n∈two S := by
  have e : ∀ x y z, (encode x y z).testBit 2=z := by decide +kernel
  simp only [allow,rules,variant,e,decide_eq_true_eq]
  constructor
  · exact fun h => h.2.2
  · intro h
    obtain ⟨k,hk,he⟩ := List.mem_map.mp h
    have := Dbd k hk
    exact ⟨by omega,by omega,h⟩

theorem early_all {n : Nat} (hn : n≤225) : n∈allOut S ↔ n∈Small466.allOut := by
  simp only [allOut,Small466.allOut,List.mem_cons,List.not_mem_nil,or_false]; omega

theorem late_all {n : Nat} (hn : 225<n) (h : n∈allOut S) :
    225<n-S ∧ n-S∈Small466.allOut ∧ S≤n := by
  simp only [allOut,List.mem_cons,List.not_mem_nil,or_false] at h
  simp only [Small466.allOut,List.mem_cons,List.not_mem_nil,or_false];omega

theorem move_all {n : Nat} (hn : 225<n) (h : n∈Small466.allOut) : n+S∈allOut S := by
  simp only [Small466.allOut,List.mem_cons,List.not_mem_nil,or_false] at h
  simp only [allOut,List.mem_cons,List.not_mem_nil,or_false];omega

def shortOptions (n : Nat) :=
  oneIf (n ∈ Small466.allOut) (fun _ => 0) ++
  (one.flatMap fun h => oneIf (h<n) (fun _ => initial (n-h)))

theorem short_eq (S n : Nat) (hs : 64≤S) (hn : n≤225) (z : Nat) :
    z∈shortOptions n ↔ MoveValue (rules S) initial n z := by
  simp only [shortOptions,List.mem_append,mem_oneIf,List.mem_flatMap,
    MoveValue,bit0,bit1,bit2,early_all hn]
  constructor
  · rintro (a|a)
    · exact .inl a
    · exact .inr (.inl a)
  · rintro (a|a|⟨h,x,y,hh,hx,hy,eq,_⟩)
    · exact .inl a
    · exact .inr a
    · obtain ⟨i,_,hi⟩ := List.mem_map.mp hh
      omega

theorem short_tab : ∀ n∈List.range 226, mex (shortOptions n)=initial n := by decide +kernel

theorem verified (hr : S%64=0) (n : Nat) (hn : n≤225) : game (rules S) n=initial n := by
  by_cases hs : S=0
  · subst S;rw [base_rules];exact Small466.verified n hn
  induction n using Nat.strongRecOn with
  | ind n ih =>
    have H := (mex_correct (shortOptions n)).convert (short_eq S n (by omega) hn)
    rw [short_tab n (List.mem_range.mpr (by omega))] at H
    exact (game_spec (rules S) n).unique
      (H.convert (move_congr (rules S) initial (game (rules S)) n
        (by intro j hj;exact (ih j hj (by omega)).symm)))

def C (S : Nat) : Nat → Nat
  | 0 => 672+S
  | j+1 => 2*C S j+S
theorem C0 : C S 0=672+S := by rw [C]
theorem CS (j : Nat) : C S (j+1)=2*C S j+S := by rw [C]
theorem center (S j : Nat) : C S j + S = (672+2*S)*2^j := by
  induction j with
  | zero => rw [C0,Nat.pow_zero,Nat.mul_one];omega
  | succ j ih => rw [CS,Nat.pow_succ,←Nat.mul_assoc,←ih];omega

theorem displacement (S j : Nat) : C S j = Small466.C j + (2^(j+1)-1)*S := by
  have h := center S j
  rw [Nat.add_mul,Nat.mul_assoc] at h
  have p : (2^(j+1)-1)*S+S=2*(S*2^j) := by
    rw [←Nat.succ_mul,Nat.succ_eq_add_one,Nat.sub_add_cancel (Nat.two_pow_pos _),Nat.pow_succ,Nat.mul_comm _ S,
        ←Nat.mul_assoc,Nat.mul_comm _ 2]
  unfold Small466.C;omega

theorem Cfacts (hr : S%64=0) (j : Nat) :
    672+S≤C S j ∧ (C S j%64=0 ∨ C S j%64=32) ∧ j<C S j := by
  induction j with
  | zero => rw [C0];omega
  | succ j ih => rw [CS];omega

theorem Cstep {i j : Nat} (h : i<j) : 2*C S i+S ≤ C S j := by
  induction j with
  | zero => omega
  | succ j ih =>
    rw [CS]
    by_cases e : i=j
    · rw [e];omega
    have := ih (by omega)
    omega

def Band (S m k v : Nat) : Prop :=
  (k=1 ∧ m ∈ U ∧ v=u m) ∨
  ∃ j t, k=j+2 ∧ t ∈ V ∧ m+13=C S j+t ∧ v=f t
def High (S m : Nat) : Prop := ∃ k v, Band S m k v
def G (S m : Nat) := game (rules S) (m-199)
def Pred (S m : Nat) : Prop :=
  (∀ k v, Band S m k v → G S m = 4*k+v) ∧ (¬High S m → G S m=low m)
def Before (S m : Nat) := ∀ x, 200 ≤ x → x < m → Pred S x

theorem highU {x : Nat} (h : x ∈ U) : High S x := ⟨1,u x,.inl ⟨rfl,h,rfl⟩⟩
theorem highV {x j t : Nat} (ht : t ∈ V) (h : x+13=C S j+t) : High S x :=
  ⟨j+2,f t,.inr ⟨j,t,rfl,ht,h,rfl⟩⟩

theorem band_bd {m k v : Nat} (h : Band S m k v) : 0 < k ∧ v < 4 := by
  rcases h with (⟨rfl,hu,rfl⟩|⟨j,t,rfl,ht,_,rfl⟩)
  · exact ⟨by omega,(Ubd _ hu).2.2⟩
  · exact ⟨by omega,(Vbd _ ht).2⟩

theorem pref (hr : S%64=0) {m : Nat} (hm : 200 ≤ m) (hb : m ≤ 424) : Pred S m := by
  have e : G S m = if m ∈ U then 4+u m else low m := by
    unfold G
    rw [verified hr _ (by omega)]
    simp only [initial,ite_eq_right (show m-199 ≠ 0 by omega),show m-199+199=m by omega]
  constructor
  · rintro k v (⟨rfl,hu,rfl⟩|⟨j,t,_,_,eq,_⟩)
    · rw [e,ite_eq_left hu]
    · have := Cfacts hr j; omega
  · intro hn; rw [e,ite_eq_right (show m ∉ U from fun h => hn (highU h))]

theorem decomp {x : Nat} (p : Pred S x) (h : 4 ≤ G S x) :
    ∃ k v, Band S x k v ∧ G S x=4*k+v := by
  by_cases e : High S x
  · obtain ⟨k,v,hb⟩ := e; exact ⟨k,v,hb,p.1 _ _ hb⟩
  · have := p.2 e; have := lowbd x; omega

theorem low_value {x : Nat} (p : Pred S x) (h : G S x < 4) : G S x=low x := by
  apply p.2
  rintro ⟨k,v,hb⟩
  have := band_bd hb; have := p.1 _ _ hb; omega

def Move (S m z : Nat) : Prop :=
  (m-199 ∈ allOut S ∧ z=0) ∨
  (∃ h ∈ one, z=G S (m-h)) ∨
  (∃ d ∈ shift, ∃ x y, 200 ≤ x ∧ 200 ≤ y ∧ x+y+d+S=m ∧ z=(G S x ^^^ G S y))

theorem move_iff {m : Nat} (hm : 425 ≤ m) (z : Nat) :
    MoveValue (rules S) (game (rules S)) (m-199) z ↔ Move S m z := by
  simp only [MoveValue,bit0,bit1,bit2,two,List.mem_map,Move,G]
  constructor
  · rintro (h | ⟨d,hd,_,e⟩ | ⟨d,x,y,⟨k,hk,rfl⟩,hx,hy,eq,e⟩)
    · exact .inl h
    · exact .inr (.inl ⟨d,hd,by rw [show m-d-199=m-199-d by omega]; exact e⟩)
    · exact .inr (.inr ⟨k,hk,x+199,y+199,by omega,by omega, by omega, by simpa using e⟩)
  · rintro (h | ⟨l,hl,e⟩ | ⟨k,hk,x,y,hx,hy,eq,e⟩)
    · exact .inl h
    · have := Obd _ hl
      exact .inr (.inl ⟨l,hl,by omega,by rw [show m-199-l=m-l-199 by omega]; exact e⟩)
    · exact .inr (.inr ⟨k+199+S,x-199,y-199,⟨k,hk,rfl⟩,by omega,by omega,by omega,e⟩)

theorem mexG {m : Nat} (hm : 425 ≤ m) : IsMex (Move S m) (G S m) :=
  (game_spec (rules S) (m-199)).convert (move_iff hm)


end Shift466
