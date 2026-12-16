import ShiftCoverage286
namespace Shift286
open StopOctal
open Small286 (U V f u B Bbd low lowbd low_eq initial Obd Dbd Ubd Vbd shift one Bmod Bcongr avoidTable earlyOnly earlyHit nextOnly nextHit localTable coverU coverV pairA pairB CAbd CBbd gapU xhi xlo xpar xzero xeq xmix encode gapV donor backupTable)
set_option maxHeartbeats 4000000
set_option maxRecDepth 30000
variable {S : Nat}

theorem group (hr : S%40=0) {m k t : Nat} (hm : 240 ≤ m) (ih : Before S m) (ht : t∈V)
    (eq : m+17=C S k+t) : G S m = 4*(k+2)+f t := by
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
theorem exact_word (hr : S%40=0) (m : Nat) (hm : 108 ≤ m) : Pred S m := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases small : m ≤ 239
    · exact pref hr hm small
    have h : 240 ≤ m := by omega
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
theorem first (hr : S%40=0) (j : Nat) : game (rules S) (C S j-124) = 4*(j+2) := by
  have := Cfacts hr j
  have e := (exact_word hr (C S j-17) (by omega)).1 (j+2) (f 0)
    (.inr ⟨j,0,rfl,by decide,by omega,rfl⟩)
  unfold G at e
  rw [show C S j-17-107=C S j-124 by omega,show f 0=0 by decide] at e
  exact e

theorem unbounded (hr : S%40=0) : ∀ b : Nat, ∃ n, 0 < n ∧ b < game (rules S) n := by
  intro b
  have := Cfacts hr b
  exact ⟨C S b-124, by omega, by rw [first hr]; omega⟩

/-- A period of the loss indicator is impossible. From the first high
    site of a large group, move forward by 40 putative periods:
    one reaches the same background phase in a gap. -/
theorem not_periodic (hr : S%40=0) : ¬∃ N p : Nat, p>0 ∧ ∀ n ≥ N,
    (game (rules S) (n+p)=0 ↔ game (rules S) n=0) := by
  rintro ⟨N,p,hp,he⟩
  let j := N+40*p+130
  have hc := Cfacts hr j
  have hj : j=N+40*p+130 := rfl
  let n := C S j-124
  have hn : n≥N := by unfold n; omega
  have run (r : Nat) : game (rules S) (n+r*p)=0 ↔ game (rules S) n=0 := by
    induction r with
    | zero => simp
    | succ r ih =>
      rw [Nat.succ_mul,←Nat.add_assoc]
      exact (he _ (by omega)).trans ih
  let x := n+40*p+107
  have ex : x+17=C S j+40*p := by unfold x n; omega
  have hx : 119 < x := by omega
  have gap := clearGap hr (j:=j) (x:=x) (by omega) (by rw [CS]; omega)
  have ev := (exact_word hr x (by omega)).2 gap
  rw [low_eq hx,Bcongr (n:=x) (m:=23) (by omega),show B 23=0 by decide] at ev
  unfold G at ev
  rw [show x-107=n+40*p by unfold x; omega] at ev
  have e := (run 40).mp ev
  unfold n at e
  rw [first hr] at e
  omega

/-- Normal-play formulation, with losses defined recursively from legal moves
    on arbitrary lists of heaps rather than by assuming the XOR theorem. -/
theorem nonperiodic_outcomes (hr : S%40=0) : ¬∃ N p : Nat, p>0 ∧ ∀ n ≥ N,
    (NormalPlay.losing (rules S) [n+p] ↔ NormalPlay.losing (rules S) [n]) := by
  simpa only [NormalPlay.single] using not_periodic hr

#print axioms exact_word
#print axioms unbounded
#print axioms nonperiodic_outcomes
end Shift286
