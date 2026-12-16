import MovingRibbon

namespace Moving.AddressBook
open Moving.Addr Moving.Early
variable {n x i j k l a b : Nat} {p q : Int} {z : Mark} {I : Ink} {G : Int → Prop}
variable {J : Int → Prop}

theorem propagated_at {m : Int} (h : 5≤m) (q : m%2=1) (k : Int) (hk : k%2=0)
    (s₀ : J k) (s₁ : J (k+(m-1))) (scope : ∀ t,J t → Bands.ends m (t-k)) :
    Bands.Pattern m (fun p => Bands.ends m (p-k)) (fun p => Bands.center m (p-k)) J := by
  have e := Bands.propagated (J:=fun i => J (k+i)) h q (by simpa) s₁ (fun i t => by
    have p := scope _ t
    rw [show k+i-k=i by omega] at p
    exact p)
  refine ⟨q,?_,?_⟩
  · intro p hp
    have a := e.top (p-k) (by omega)
    rw [show k+(p-k)=p by omega,show p-k-1=p-1-k by omega,show p-k-m=p-m-k by omega] at a
    exact a
  · intro p hp
    have a := e.bottom (p-k) (by omega)
    rw [show k+(p-k)=p by omega,show p-k-1=p-1-k by omega,show p-k-m=p-m-k by omega] at a
    exact a

theorem designed (u : ∀ t,needed n I z t → J t) (l : ∀ t,J t → validHit n I z t) :
    Bands.Pattern (depth n) (tops n I z) (mids n I z) J := by
  have hm := slope n
  have hq := odd n
  cases e : paired z with
  | none =>
    obtain ⟨hc,h⟩ := non_pair (n:=n) (I:=I) e
    have eq : J=validHit n I z := funext fun p => propext ⟨l _,fun r => u _ (by rw [h];exact r)⟩
    rw [eq,hc]
    by_cases g : ∃ k,z=.pX k
    · obtain ⟨k,rfl⟩ := g
      obtain ⟨a,b⟩ := pX_patterns n k I
      rw [a,b];exact Bands.repaired (by omega) (by omega)
    · obtain ⟨a,b⟩ := single_patterns (n:=n) (I:=I) e (fun k v => g ⟨k,v⟩)
      rw [a];exact Bands.isolated (by omega) (by omega) b
  | some pair =>
    obtain ⟨a,b⟩ := pair
    obtain ⟨t,m,v⟩ := pair_patterns n I e
    rw [t,m]
    apply propagated_at (by omega) (by omega) _ (by simpa using bar_parity n (a*I.s) 0)
    · exact u _ ⟨a*I.s,0,rfl,by simp only [must,e];exact .inl ⟨rfl,rfl⟩⟩
    · refine u _ ⟨a*I.s+1,2,?_,by simp only [must,e];exact .inr ⟨rfl,rfl⟩⟩
      have hh := bar_sum n 1 2 (a*I.s)
      have he : bar n 1 2=(depth n:Int)-1 := by simp [bar,pitch];omega
      omega
    · intro p h
      have hh := l p h;rw [v,t] at hh;exact hh

theorem Page.cell (hn : 15≤n) (g : Book n G) (I : Ink)
    (hz : z.valid n) (zn : z≠.N) (zq : z≠.Q) (e : Page n z x p) (hx : 0<x) :
    Bands.Cell (tops n I z) (mids n I z) z.ground.toNat
      (2+2*(z.ground%2)-z.ground).toNat (render n G I x) p := by
  have h : tops n I z p → p%2=0 := by
    rintro ⟨i,j,rfl,t⟩
    rw [bar_parity];rcases t.index with rfl|rfl <;> rfl
  have v : mids n I z p → p%2=1 := by
    rintro ⟨i,j,rfl,_,_,_,_,rfl⟩
    rw [bar_parity];rfl
  constructor
  · intro hp
    refine ⟨fun a => (e.raised hn hz zn zq hx).mpr a,?_⟩
    intro a
    have d : ¬mids n I z p := fun t => by have := v t;omega
    rw [e.background hn hz zn zq hx a d,e.under g hz,ite_eq_left hp]
  · intro hp
    refine ⟨fun t => e.center hn hz zn zq t,?_⟩
    intro d
    have a : ¬tops n I z p := fun t => by have := h t;omega
    rw [e.background hn hz zn zq hx a d,e.under g hz,ite_eq_right (by omega)]

theorem base_low (hn : 15≤n) (hz : z.valid n) (e : Page n z x p) :
    Bands.PairLow z.ground.toNat (2+2*(z.ground%2)-z.ground).toNat x := by
  have hd : (2:Int)∣R (ell n) := ⟨5000*U (ell n),by unfold R;omega⟩
  have h : (x:Int)%2=z.ground%2 := by
    rw [←Int.emod_emod_of_dvd x hd,e.column,Int.emod_emod_of_dvd _ hd,
      Mark.par hn _ hz,Mark.ground_parity]
  have := z.ground_range
  constructor <;> omega

theorem mid_small (h : mids n I z p) :
    z.ground.toNat < (2+2*(z.ground%2)-z.ground).toNat := by
  obtain ⟨_,_,_,_,_,a,_⟩ := h
  cases z <;> simp [paired] at a
  all_goals first | exact of_decide_eq_true rfl | (rename_i k; cases k <;> exact of_decide_eq_true rfl)

end Moving.AddressBook
