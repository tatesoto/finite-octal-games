import ShiftData466
namespace Shift466
open StopOctal
open Small466 (U V f u B Bbd low lowbd low_eq initial Obd Dbd Ubd Vbd shift one Bmod Bcongr avoidTable earlyOnly earlyHit nextOnly nextHit localTable coverU coverV pairA pairB CAbd CBbd gapU xhi xlo xpar xzero xeq xmix encode gapV donor)
set_option maxHeartbeats 4000000
set_option maxRecDepth 30000
variable {S : Nat}

theorem one_ne {m h : Nat} (hm : 425 ≤ m) (ih : Before S m) (hh : h ∈ one) :
    G S (m-h) ≠ B m := by
  have := Obd _ hh
  intro e
  have p := ih (m-h) (by omega) (by omega)
  have hg := Bbd m
  have e' := low_value p (by omega)
  rw [low_eq (by omega)] at e'
  have r := avoidTable (m%64) (List.mem_range.mpr (by omega)) h hh
  rw [← Bmod m, Bcongr (n:=m%64+256-h) (m:=m-h) (by omega)] at r
  exact r (e'.symm.trans e)

theorem not_both (hr : S%64=0) {m h l : Nat} (hm : 425 ≤ m) (hh : h ∈ pairA) (hl : l ∈ pairB)
    (ha : High S (m-h)) (hb : High S (m-l)) : False := by
  have hs := CAbd h hh
  have ls := CBbd l hl
  rcases ha with ⟨_,_,(⟨_,ha,_⟩|⟨i,t,_,ha,ea,_⟩)⟩ <;>
    rcases hb with ⟨_,_,(⟨_,hb,_⟩|⟨j,w,_,hb,eb,_⟩)⟩
  · have := gapU h hh l hl _ ha _ hb (by omega); omega
  · have := Ubd _ ha; have := Cfacts hr j; omega
  · have := Ubd _ hb; have := Cfacts hr i; omega
  · have := Vbd t ha; have := Vbd w hb
    have := Cfacts hr i; have := Cfacts hr j
    rcases Nat.lt_trichotomy i j with he|he|he
    · have := Cstep (S:=S) he; omega
    · subst j; exact gapV h hh l hl t ha w hb (by omega)
    · have := Cstep (S:=S) he; omega

/-- Only a short initial interval of unary options can encounter group one. -/
theorem nearTable : ∀ m∈List.range 498, 425≤m → ∀z∈List.range 4, z≠B m →
    ∃h∈one, m-h∉U ∧ B (m-h)=z := by decide +kernel
theorem farTable : ∀r∈List.range 64, ∀z∈List.range 4, z≠B r →
    ∃h∈one, B (r+256-h)=z := by decide +kernel
theorem paired : ∀r∈List.range 64, ∀z∈List.range 4, z≠B r →
    (donor r z 32 ∧ donor r z 96) ∨
    (donor r z 215 ∧ donor r z 225) := by set_option synthInstance.maxSize 4096 in decide +kernel

theorem donorShift {m a p : Nat} (hr : S%64=0) (ha : 0<a ∧ a≤225)
    (hp : 435≤p) (hc : (p=m ∧ a≤96) ∨ (p+S=m ∧ 215≤a)) :
    B (p-a)=B (m%64+256-a) := by
  apply Bcongr
  rcases hc with h|h <;> omega

theorem backup (hr : S%64=0) {m z : Nat} (hm : 425 ≤ m) (ih : Before S m)
    (hz : z<4) (he : z≠B m) : Move S m z := by
  by_cases early : m<435+S
  · have supply : ∃h∈one, m-h∉U ∧ B (m-h)=z := by
      by_cases h : m<498
      · exact nearTable m (List.mem_range.mpr h) hm z (List.mem_range.mpr hz) he
      obtain ⟨a,ha,ea⟩ := farTable (m%64) (List.mem_range.mpr (by omega)) z
        (List.mem_range.mpr hz) (by rw [←Bmod m];exact he)
      have := Obd _ ha
      refine ⟨a,ha,?_,(Bcongr (by omega)).trans ea⟩
      intro hu; have := Ubd _ hu;omega
    obtain ⟨a,ha,na,ea⟩ := supply
    have := Obd _ ha
    have nh : ¬High S (m-a) := by
      rintro ⟨_,_,(⟨_,hu,_⟩|⟨j,t,_,_,eq,_⟩)⟩
      · exact na hu
      · have := Cfacts hr j; omega
    have ev := (ih (m-a) (by omega) (by omega)).2 nh
    rw [low_eq (by omega),ea] at ev
    exact .inr (.inl ⟨a,ha,ev.symm⟩)
  have useDonor (a p : Nat) (ha : 0<a ∧ a ≤ 225) (hp : 435≤p)
      (hc : (p=m ∧ a≤96) ∨ (p+S=m ∧ 215≤a))
      (hn : ¬High S (p-a)) (e : donor (m%64) z a) : Move S m z := by
    have ev := (ih (p-a) (by omega) (by omega)).2 hn
    rw [low_eq (by omega), donorShift hr ha hp hc] at ev
    rcases e with (⟨ho,eo⟩ | ⟨d,hd,lo,hi,ed⟩)
    · have := Obd _ ho
      rw [show p=m by omega] at ev
      exact .inr (.inl ⟨a,ho,(ev.trans eo).symm⟩)
    · have small : ¬High S (a-d) := by
        rintro ⟨_,_,(⟨_,hu,_⟩ | ⟨j,t,_,_,ec,_⟩)⟩
        · have := Ubd _ hu; omega
        · have := Cfacts hr j; omega
      have ef := (ih (a-d) lo (by omega)).2 small
      refine .inr (.inr ⟨d,hd,p-a,a-d,by omega,lo,by omega,?_⟩)
      rw [ev,ef,ed]
  have large : 435≤m := by omega
  rcases paired (m%64) (List.mem_range.mpr (by omega)) z (List.mem_range.mpr hz)
      (by rw [← Bmod m];exact he) with ⟨eh,el⟩|⟨eh,el⟩
  · by_cases e : High S (m-32)
    · exact useDonor 96 m (by omega) large (by omega)
        (not_both hr hm (h:=32) (l:=96) (by decide) (by decide) e) el
    · exact useDonor 32 m (by omega) large (by omega) e eh
  · by_cases e : High S (m-S-215)
    · exact useDonor 225 (m-S) (by omega) (by omega) (by omega)
        (not_both hr (m:=m-S) (by omega) (h:=215) (l:=225) (by decide) (by decide) e) el
    · exact useDonor 215 (m-S) (by omega) (by omega) (by omega) e eh


theorem xor_parity (hr : S%64=0) {m x y d : Nat} (h : x+y+d+S=m) (hd : d ∈ shift)
    (px : Pred S x) (py : Pred S y) (hx : G S x < 4) (hy : G S y < 4) :
    B m ≠ G S x ^^^ G S y := by
  have := Dbd _ hd
  have := Bbd m
  have := lowbd x; have := lowbd y
  intro e
  have g := congrArg (· % 2) e
  rw [xpar,low_value px hx,low_value py hy] at g
  rcases (show low x%2=0 ∨ low x%2=1 by omega) with h1|h1 <;>
    rcases (show low y%2=0 ∨ low y%2=1 by omega) with h2|h2 <;>
    rw [h1,h2] at g <;> simp at g <;> omega

theorem forced (hr : S%64=0) {m : Nat} (hm : 425 ≤ m) (ih : Before S m) (hit : Move S m (B m)) : High S m := by
  rcases hit with (⟨hn,_⟩|⟨h,hh,e⟩|⟨d,hd,x,y,hx,hy,eq,e⟩)
  · obtain ⟨hn',tmp,le⟩ := late_all (by omega) hn
    obtain ⟨t,ht,et⟩ := Small466.wholeOnly _ tmp hn'
    exact highV (j:=0) ht (by rw [C0]; omega)
  · exact False.elim (one_ne hm ih hh e.symm)
  · have px := ih x hx (by omega)
    have py := ih y hy (by omega)
    have hb := Bbd m
    have eg : G S x/4=G S y/4 := xzero (by rw [←xhi,←e]; omega)
    by_cases hsmall : G S x<4
    · exact False.elim (xor_parity hr eq hd px py hsmall (by omega) e)
    obtain ⟨k,i,hxi,ex⟩ := decomp px (by omega)
    obtain ⟨l,j,hyj,ey⟩ := decomp py (by omega)
    have hi := band_bd hxi; have hj := band_bd hyj
    have ekl : k=l := by omega
    subst l
    rw [xeq ex ey hi.2 hj.2] at e
    rcases hxi with (⟨hk,hu,rfl⟩|⟨a,t,hk,ht,et,rfl⟩) <;>
      rcases hyj with (⟨hl,hv,rfl⟩|⟨b,w,hl,hw,ew,rfl⟩)
    · obtain ⟨t,ht,et⟩ := earlyOnly _ hu _ hv _ hd (e.symm.trans (Bcongr (by omega)))
      exact highV (j:=0) ht (by rw [C0]; omega)
    · omega
    · omega
    · have ab : b=a := by omega
      subst b
      have ca := Cfacts hr a
      obtain ⟨r,hrr,er⟩ := nextOnly _ ht _ hw _ hd
        (e.symm.trans (Bcongr (by omega)))
      exact highV (j:=a+1) hrr (by rw [CS]; omega)

theorem hit_group (hr : S%64=0) {m j t : Nat} (hm : 425 ≤ m) (ih : Before S m) (ht : t∈V) (eq : m+13=C S j+t) :
    Move S m (B m) := by
  cases j with
  | zero =>
    rw [C0] at eq
    rcases earlyHit t ht with (⟨h,e⟩|⟨i,hi,l,hl,d,hd,ee,e⟩)
    · have ho := move_all (S:=S) (by omega) h
      rw [show 672+t-212+S=m-199 by omega] at ho
      exact .inl ⟨ho,(Bcongr (by omega)).trans e⟩
    · have bi := Ubd i hi; have bl := Ubd l hl
      have pi := ih i (by omega) (by omega)
      have pl := ih l (by omega) (by omega)
      have ei := pi.1 1 (u i) (.inl ⟨rfl,hi,rfl⟩)
      have el := pl.1 1 (u l) (.inl ⟨rfl,hl,rfl⟩)
      refine .inr (.inr ⟨d,hd,i,l,by omega,by omega,by omega,?_⟩)
      rw [xeq ei el bi.2.2 bl.2.2,e]
      exact Bcongr (by omega)
  | succ j =>
    rw [CS] at eq
    have c := Cfacts hr j
    obtain ⟨i,hi,l,hl,d,hd,ee,e⟩ := nextHit t ht
    have bi := Vbd _ hi; have bl := Vbd _ hl
    let x := C S j+i-13
    let y := C S j+l-13
    have px := ih x (by unfold x; omega) (by unfold x; omega)
    have py := ih y (by unfold y; omega) (by unfold y; omega)
    have ex := px.1 (j+2) (f i) (.inr ⟨j,i,rfl,hi,by unfold x; omega,rfl⟩)
    have ey := py.1 (j+2) (f l) (.inr ⟨j,l,rfl,hl,by unfold y; omega,rfl⟩)
    refine .inr (.inr ⟨d,hd,x,y,by unfold x; omega,by unfold y; omega,by unfold x y; omega,?_⟩)
    rw [xeq ex ey bi.2 bl.2,e]
    exact Bcongr (by omega)

end Shift466
