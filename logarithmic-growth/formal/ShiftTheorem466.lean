import ShiftCoverage466
namespace Shift466
open StopOctal
open Small466 (U V f u B Bbd low lowbd low_eq initial Obd Dbd Ubd Vbd shift one Bmod Bcongr avoidTable earlyOnly earlyHit nextOnly nextHit localTable coverU coverV pairA pairB CAbd CBbd gapU xhi xlo xpar xzero xeq xmix encode gapV donor)
set_option maxHeartbeats 4000000
set_option maxRecDepth 30000
variable {S : Nat}

theorem group (hr : S%64=0) {m k t : Nat} (hm : 425 ≤ m) (ih : Before S m) (ht : t∈V)
    (eq : m+13=C S k+t) : G S m = 4*(k+2)+f t := by
  have ht' := Vbd _ ht
  have hc := Cfacts hr k
  apply (mexG (S:=S) hm).unique
  constructor
  · rintro (⟨_,e⟩|⟨h,hh,e⟩|⟨d,hd,x,y,hx,hy,ep,e⟩)
    · omega
    · have := Obd h hh
      have p := ih (m-h) (by omega) (by omega)
      obtain ⟨r,v,hb,ee⟩ := decomp p (by omega)
      have := band_bd hb
      rcases hb with (⟨_,_,_⟩ | ⟨j,i,ej,hi,ex,rfl⟩)
      · omega
      have jk : j=k := by omega
      subst j
      have := (localTable _ ht).1 h hh i hi (by omega)
      omega
    · have := noSplit hr ih ht eq hd hx hy ep; omega
  · intro z hz
    by_cases h0 : z<4
    · by_cases e : z=B m
      · rw [e]; exact hit_group hr hm ih ht eq
      · exact backup hr hm ih h0 e
    by_cases h1 : z<8
    · have := supportU hr ih ht eq (show z-4<4 by omega)
      rwa [show 4+(z-4)=z by omega] at this
    by_cases h2 : z<4*(k+2)
    · have := supportV hr ih ht eq (show z/4-2<k by omega) (show z%4<4 by omega)
      rwa [show 4*(z/4-2+2)+z%4=z by omega] at this
    obtain ⟨h,hh,i,hi,ei,ez⟩ := (localTable _ ht).2 (z-4*(k+2)) (List.mem_range.mpr (by omega))
    have := Obd h hh
    have p := ih (m-h) (by omega) (by omega)
    have ev := p.1 (k+2) (f i) (.inr ⟨k,i,rfl,hi,by omega,rfl⟩)
    exact .inr (.inl ⟨h,hh,by omega⟩)

/-- Complete formula. Band membership gives the high label, and every
    remaining positive heap has the stated low value. -/
theorem exact_word (hr : S%64=0) (m : Nat) (hm : 200 ≤ m) : Pred S m := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases small : m ≤ 424
    · exact pref hr hm small
    have h : 425 ≤ m := by omega
    have prev : Before S m := fun x a b => ih x b a
    constructor
    · rintro k v (⟨_,hu,_⟩ | ⟨j,t,rfl,ht,e,rfl⟩)
      · have := Ubd _ hu; omega
      · exact group hr h prev ht e
    · intro notHigh
      rw [low_eq (by omega)]
      apply (mexG (S:=S) h).unique
      exact ⟨fun hit => notHigh (forced hr h prev hit),
             fun z hz => backup hr h prev (by have := Bbd m; omega) (by omega)⟩

/-- Original physical coordinates, first heap of each group. -/
theorem first (hr : S%64=0) (j : Nat) : game (rules S) (C S j-212) = 4*(j+2) := by
  have := Cfacts hr j
  have e := (exact_word hr (C S j-13) (by omega)).1 (j+2) (f 0)
    (.inr ⟨j,0,rfl,by decide,by omega,rfl⟩)
  unfold G at e
  rw [show C S j-13-199=C S j-212 by omega,show f 0=0 by decide] at e
  exact e

theorem unbounded (hr : S%64=0) : ∀ b : Nat, ∃ n, 0 < n ∧ b < game (rules S) n := by
  intro b
  have := Cfacts hr b
  exact ⟨C S b-212, by omega, by rw [first hr]; omega⟩

#print axioms exact_word
#print axioms unbounded
end Shift466
