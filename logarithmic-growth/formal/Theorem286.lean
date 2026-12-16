import Coverage286
import NormalPlay

/-! Full standard-start 286-place game.  No bound on heap size. -/
namespace Small286
open StopOctal
set_option maxHeartbeats 4000000
set_option maxRecDepth 30000

theorem group {m k t : Nat} (hm : 240 ≤ m) (ih : Before m) (ht : t∈V)
    (eq : m+17=C k+t) : G m = 4*(k+2)+f t := by
  have ht' := Vbd _ ht
  have hc := Cfacts k
  apply (mexG hm).unique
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
    · have := noSplit ih ht eq hd hx hy ep; omega
  · intro z hz
    by_cases h0 : z<4
    · by_cases e : z=B m
      · rw [e]; exact hit_group hm ih ht eq
      · exact backup hm ih h0 e
    by_cases h1 : z<8
    · have := supportU ih ht eq (show z-4<4 by omega)
      rwa [show 4+(z-4)=z by omega] at this
    by_cases h2 : z<4*(k+2)
    · have := supportV ih ht eq (show z/4-2<k by omega) (show z%4<4 by omega)
      rwa [show 4*(z/4-2+2)+z%4=z by omega] at this
    obtain ⟨h,hh,i,hi,ei,ez⟩ := (localTable _ ht).2 (z-4*(k+2)) (List.mem_range.mpr (by omega))
    have := Obd h hh
    have p := ih (m-h) (by omega) (by omega)
    have ev := p.1 (k+2) (f i) (.inr ⟨k,i,rfl,hi,by omega,rfl⟩)
    exact .inr (.inl ⟨h,hh,by omega⟩)

/-- Complete formula. Band membership gives the high label, and every
    remaining positive heap has the stated low value. -/
theorem exact_word (m : Nat) (hm : 108 ≤ m) : Pred m := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases small : m ≤ 239
    · exact pref hm small
    have h : 240 ≤ m := by omega
    have prev : Before m := fun x a b => ih x b a
    constructor
    · rintro k v (⟨_,hu,_⟩ | ⟨j,t,rfl,ht,e,rfl⟩)
      · have := Ubd _ hu; omega
      · exact group h prev ht e
    · intro notHigh
      rw [low_eq (by omega)]
      apply (mexG h).unique
      exact ⟨fun hit => notHigh (forced h prev hit),
             fun z hz => backup h prev (by have := Bbd m; omega) (by omega)⟩

/-- Original physical coordinates, first heap of each group. -/
theorem first (j : Nat) : game rules (C j-124) = 4*(j+2) := by
  have := Cfacts j
  have e := (exact_word (C j-17) (by omega)).1 (j+2) (f 0)
    (.inr ⟨j,0,rfl,by decide,by omega,rfl⟩)
  unfold G at e
  rw [show C j-17-107=C j-124 by omega,show f 0=0 by decide] at e
  exact e

theorem unbounded : ∀ b : Nat, ∃ n, 0 < n ∧ b < game rules n := by
  intro b
  have := Cfacts b
  exact ⟨C b-124, by omega, by rw [first]; omega⟩

/-- A period of the loss indicator is impossible. From the first high
    site of a large group, move forward by 40 putative periods:
    one reaches the same background phase in a gap. -/
theorem not_periodic : ¬∃ N p : Nat, p>0 ∧ ∀ n ≥ N,
    (game rules (n+p)=0 ↔ game rules n=0) := by
  rintro ⟨N,p,hp,he⟩
  let j := N+40*p+130
  have hc := Cfacts j
  have hj : j=N+40*p+130 := rfl
  let n := C j-124
  have hn : n≥N := by unfold n; omega
  have run (r : Nat) : game rules (n+r*p)=0 ↔ game rules n=0 := by
    induction r with
    | zero => simp
    | succ r ih =>
      rw [Nat.succ_mul,←Nat.add_assoc]
      exact (he _ (by omega)).trans ih
  let x := n+40*p+107
  have ex : x+17=C j+40*p := by unfold x n; omega
  have hx : 119 < x := by omega
  have gap := clearGap (j:=j) (x:=x) (by omega) (by rw [CS]; omega)
  have ev := (exact_word x (by omega)).2 gap
  rw [low_eq hx,Bcongr (n:=x) (m:=23) (by omega),show B 23=0 by decide] at ev
  unfold G at ev
  rw [show x-107=n+40*p by unfold x; omega] at ev
  have e := (run 40).mp ev
  unfold n at e
  rw [first] at e
  omega

/-- Normal-play formulation, with losses defined recursively from legal moves
    on arbitrary lists of heaps rather than by assuming the XOR theorem. -/
theorem nonperiodic_outcomes : ¬∃ N p : Nat, p>0 ∧ ∀ n ≥ N,
    (NormalPlay.losing rules [n+p] ↔ NormalPlay.losing rules [n]) := by
  simpa only [NormalPlay.single] using not_periodic

#print axioms validDigits
#print axioms code_size
#print axioms finite_initial
#print axioms exact_word
#print axioms unbounded
#print axioms not_periodic
#print axioms nonperiodic_outcomes

end Small286
