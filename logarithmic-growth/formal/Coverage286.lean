import Core286
namespace Small286
open StopOctal
set_option maxHeartbeats 4000000
set_option maxRecDepth 30000

theorem clearGap {x j : Nat} (lo : C j < x+4) (hi : x+17 < C (j+1)) : ¬High x := by
  have := Cfacts j
  rw [CS] at hi
  rintro ⟨k,v,(⟨_,hu,_⟩|⟨l,t,_,ht,eq,_⟩)⟩
  · have := Ubd _ hu; omega
  · have := Vbd _ ht
    rcases Nat.lt_trichotomy l j with h|h|h
    · have := Cstep h; omega
    · subst l; omega
    · have := Cstep h; omega

theorem clearNear {x j : Nat} (lo : C j ≤ x+21) (hi : x ≤ C j+13)
    (hn : ∀ t ∈ V, x+17 ≠ C j+t) : ¬High x := by
  have := Cfacts j
  rintro ⟨k,v,(⟨_,hu,_⟩|⟨l,t,_,ht,eq,_⟩)⟩
  · have := Ubd _ hu; omega
  · have := Vbd _ ht
    rcases Nat.lt_trichotomy l j with h|h|h
    · have := Cstep h; omega
    · subst l; exact hn t ht eq
    · have := Cstep h; omega

theorem supportU {m k t z : Nat} (ih : Before m) (ht : t∈V) (eq : m+17=C k+t)
    (hz : z<4) : Move m (4+z) := by
  obtain ⟨i,hi,d,hd,hu,e⟩ := coverU t ht z (List.mem_range.mpr hz)
  have ht' := Vbd _ ht; have hi' := Ubd _ hi
  have hd' := Dbd _ hd; have hc := Cfacts k
  let y := m-i-d
  have ey : i+y+d=m := by unfold y; omega
  have hy : 136 ≤ y := by omega
  have ny : ¬High y := by
    cases k with
    | zero =>
      rw [C0] at eq
      rw [show 400+t-17-i-d=y by omega] at hu
      rintro ⟨_,_,(⟨_,h,_⟩|⟨j,w,_,_,ew,_⟩)⟩
      · exact hu h
      · have := Cfacts j; omega
    | succ k =>
      have := Cfacts k
      rw [CS] at eq
      exact clearGap (j:=k) (by omega) (by rw [CS]; omega)
  have ex := (ih i (by omega) (by omega)).1 1 (u i) (.inl ⟨rfl,hi,rfl⟩)
  have ev := (ih y (by omega) (by omega)).2 ny
  rw [low_eq (by omega)] at ev
  refine .inr (.inr ⟨d,hd,i,y,by omega,by omega,ey,?_⟩)
  rw [xmix ex hi'.2.2 (by have := Bbd y; omega), ev,
      Bcongr (n:=y) (m:=400+t-17-i-d) (by omega),e]

theorem supportV {m k t j z : Nat} (ih : Before m) (ht : t∈V) (eq : m+17=C k+t)
    (hj : j<k) (hz : z<4) : Move m (4*(j+2)+z) := by
  obtain ⟨i,hi,d,hd,hn,e⟩ := coverV t ht z (List.mem_range.mpr hz)
  have ht' := Vbd _ ht; have hi' := Vbd _ hi; have hd' := Dbd _ hd
  have hc := Cfacts k; have cj := Cfacts j; have cs := Cstep hj
  let x := C j+i-17
  let y := m-x-d
  have ex : x+17=C j+i := by unfold x; omega
  have ey : x+y+d=m := by unfold y; omega
  have ny : ¬High y := by
    cases k with
    | zero => omega
    | succ k =>
      rw [CS] at eq
      by_cases e' : j=k
      · subst k
        exact clearNear (j:=j) (by omega) (by omega) (by intro l hl; have := hn l hl; omega)
      · have := Cstep (show j<k by omega)
        exact clearGap (j:=k) (by omega) (by rw [CS]; omega)
  have px := (ih x (by omega) (by omega)).1 (j+2) (f i) (.inr ⟨j,i,rfl,hi,ex,rfl⟩)
  have py := (ih y (by omega) (by omega)).2 ny
  rw [low_eq (by omega)] at py
  refine .inr (.inr ⟨d,hd,x,y,by omega,by omega,ey,?_⟩)
  rw [xmix px hi'.2 (by have := Bbd y; omega),py,
      Bcongr (n:=y) (m:=t+40-i-d) (by omega),e]

theorem bandEarlier {m k t x r v : Nat} (ht : t∈V) (eq : m+17=C k+t)
    (hb : Band x r v) (hx : x+108≤m) : r<k+2 := by
  rcases hb with (⟨e,_,_⟩|⟨i,w,e,_,ex,_⟩)
  · omega
  · have := Vbd _ ht
    rcases Nat.lt_trichotomy i k with h|h|h
    · omega
    · subst i; omega
    · have := Cstep h; omega

theorem orderedTooSmall {m k t x y d r s v w : Nat} (ht : t∈V) (eq : m+17=C k+t)
    (hx : Band x r v) (hy : Band y s w) (h : r<s) (hp : s<k+2)
    (hd : d∈shift) : x+y+d<m := by
  have := Vbd _ ht; have := Dbd _ hd; have := band_bd hx
  rcases hy with (⟨hs,_,_⟩ | ⟨j,tj,hs,hj,ej,_⟩)
  · omega
  have := Cfacts j; have := Vbd _ hj
  have := Cstep (show j<k by omega)
  rcases hx with (⟨_,hu,_⟩ | ⟨i,ti,hr,hi,ei,_⟩)
  · have := Ubd _ hu; omega
  · have := Vbd _ hi
    have := Cstep (show i<j by omega)
    omega

theorem noSplit {m k t x y d : Nat} (ih : Before m) (ht : t∈V) (eq : m+17=C k+t)
    (hd : d∈shift) (hx : 108≤x) (hy : 108≤y) (exy : x+y+d=m) :
    (G x ^^^ G y)/4 < k+2 := by
  have px := ih x hx (by omega)
  have py := ih y hy (by omega)
  have bd : ∀ a, 108 ≤ a → a+108 ≤ m → G a/4 < k+2 := by
    intro a ha h
    by_cases e : G a<4
    · omega
    obtain ⟨r,v,hb,ee⟩ := decomp (ih a ha (by omega)) (by omega)
    have := bandEarlier ht eq hb h; have := band_bd hb; omega
  rw [xhi]
  by_cases lx : G x<4
  · rw [show G x/4=0 by omega,Nat.zero_xor]; exact bd y hy (by omega)
  by_cases ly : G y<4
  · rw [show G y/4=0 by omega,Nat.xor_zero]; exact bd x hx (by omega)
  obtain ⟨r,v,hb,ee⟩ := decomp px (by omega)
  obtain ⟨s,w,hc,ef⟩ := decomp py (by omega)
  rcases Nat.lt_trichotomy r s with h|h|h
  · have := orderedTooSmall ht eq hb hc h (bandEarlier ht eq hc (by omega)) hd
    omega
  · have := band_bd hb; have := band_bd hc
    rw [show G x/4=G y/4 by omega,Nat.xor_self]; omega
  · have := orderedTooSmall ht eq hc hb h (bandEarlier ht eq hb (by omega)) hd
    omega

end Small286
