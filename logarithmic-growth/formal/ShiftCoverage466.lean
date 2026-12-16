import ShiftLow466
namespace Shift466
open StopOctal
open Small466 (U V f u B Bbd low lowbd low_eq initial Obd Dbd Ubd Vbd shift one Bmod Bcongr avoidTable earlyOnly earlyHit nextOnly nextHit localTable coverU coverV pairA pairB CAbd CBbd gapU xhi xlo xpar xzero xeq xmix encode gapV donor)
set_option maxHeartbeats 4000000
set_option maxRecDepth 30000
variable {S : Nat}

theorem clearGap (hr : S%64=0) {x j : Nat} (lo : C S j < x) (hi : x+13 < C S (j+1)) : ¬High S x := by
  have := Cfacts hr j
  rw [CS] at hi
  rintro ⟨k,v,(⟨_,hu,_⟩|⟨l,t,_,ht,eq,_⟩)⟩
  · have := Ubd _ hu; omega
  · have := Vbd _ ht
    rcases Nat.lt_trichotomy l j with h|h|h
    · have := Cstep (S:=S) h; omega
    · subst l; omega
    · have := Cstep (S:=S) h; omega

theorem clearNear (hr : S%64=0) {x j : Nat} (lo : C S j ≤ x+21) (hi : x ≤ C S j+13)
    (hn : ∀ t ∈ V, x+13 ≠ C S j+t) : ¬High S x := by
  have := Cfacts hr j
  rintro ⟨k,v,(⟨_,hu,_⟩|⟨l,t,_,ht,eq,_⟩)⟩
  · have := Ubd _ hu; omega
  · have := Vbd _ ht
    rcases Nat.lt_trichotomy l j with h|h|h
    · have := Cstep (S:=S) h; omega
    · subst l; exact hn t ht eq
    · have := Cstep (S:=S) h; omega

theorem supportU (hr : S%64=0) {m k t z : Nat} (ih : Before S m) (ht : t∈V) (eq : m+13=C S k+t)
    (hz : z<4) : Move S m (4+z) := by
  have hc0 := Cfacts hr k
  have hph : C S k%64 ∈ [0,32] := by simp; omega
  obtain ⟨i,hi,d,hd,hu,e⟩ := coverU _ hph t ht z (List.mem_range.mpr hz)
  have ht' := Vbd _ ht; have hi' := Ubd _ hi
  have hd' := Dbd _ hd; have hc := Cfacts hr k
  let y := m-i-d-S
  have ey : i+y+d+S=m := by unfold y; omega
  have hy : 254 ≤ y := by omega
  have ny : ¬High S y := by
    cases k with
    | zero =>
      rw [C0] at eq
      rw [show 672+t-13-i-d=y by omega] at hu
      rintro ⟨_,_,(⟨_,h,_⟩|⟨j,w,_,_,ew,_⟩)⟩
      · exact hu h
      · have := Cfacts hr j; omega
    | succ k =>
      have := Cfacts hr k
      rw [CS] at eq
      exact clearGap hr (j:=k) (by omega) (by rw [CS]; omega)
  have ex := (ih i (by omega) (by omega)).1 1 (u i) (.inl ⟨rfl,hi,rfl⟩)
  have ev := (ih y (by omega) (by omega)).2 ny
  rw [low_eq (by omega)] at ev
  refine .inr (.inr ⟨d,hd,i,y,by omega,by omega,ey,?_⟩)
  rw [xmix ex hi'.2.2 (by have := Bbd y; omega), ev,
      Bcongr (n:=y) (m:=704+C S k%64+t-13-i-d) (by omega),e]

theorem supportV (hr : S%64=0) {m k t j z : Nat} (ih : Before S m) (ht : t∈V) (eq : m+13=C S k+t)
    (hj : j<k) (hz : z<4) : Move S m (4*(j+2)+z) := by
  have cs0 := Cstep (S:=S) hj; have hk0 := Cfacts hr k; have hj0 := Cfacts hr j
  have hph : (C S k-C S j)%64 ∈ [0,32] := by simp; omega
  obtain ⟨i,hi,d,hd,hn,e⟩ := coverV _ hph t ht z (List.mem_range.mpr hz)
  have ht' := Vbd _ ht; have hi' := Vbd _ hi; have hd' := Dbd _ hd
  have hc := Cfacts hr k; have cj := Cfacts hr j; have cs := Cstep (S:=S) hj
  let x := C S j+i-13
  let y := m-x-d-S
  have ex : x+13=C S j+i := by unfold x; omega
  have ey : x+y+d+S=m := by unfold y; omega
  have ny : ¬High S y := by
    cases k with
    | zero => omega
    | succ k =>
      rw [CS] at eq
      by_cases e' : j=k
      · subst k
        exact clearNear hr (j:=j) (by omega) (by omega) (by intro l hl; have := hn l hl; omega)
      · have := Cstep (S:=S) (show j<k by omega)
        exact clearGap hr (j:=k) (by omega) (by rw [CS]; omega)
  have px := (ih x (by omega) (by omega)).1 (j+2) (f i) (.inr ⟨j,i,rfl,hi,ex,rfl⟩)
  have py := (ih y (by omega) (by omega)).2 ny
  rw [low_eq (by omega)] at py
  refine .inr (.inr ⟨d,hd,x,y,by omega,by omega,ey,?_⟩)
  rw [xmix px hi'.2 (by have := Bbd y; omega),py,
      Bcongr (n:=y) (m:=t+64+(C S k-C S j)%64-i-d) (by omega),e]

theorem bandEarlier {m k t x r v : Nat} (ht : t∈V) (eq : m+13=C S k+t)
    (hb : Band S x r v) (hx : x+200≤m) : r<k+2 := by
  rcases hb with (⟨e,_,_⟩|⟨i,w,e,_,ex,_⟩)
  · omega
  · have := Vbd _ ht
    rcases Nat.lt_trichotomy i k with h|h|h
    · omega
    · subst i; omega
    · have := Cstep (S:=S) h; omega

theorem orderedTooSmall (hr : S%64=0) {m k t x y d r s v w : Nat} (ht : t∈V) (eq : m+13=C S k+t)
    (hx : Band S x r v) (hy : Band S y s w) (h : r<s) (hp : s<k+2)
    (hd : d∈shift) : x+y+d+S<m := by
  have := Vbd _ ht; have := Dbd _ hd; have := band_bd hx
  rcases hy with (⟨hs,_,_⟩ | ⟨j,tj,hs,hj,ej,_⟩)
  · omega
  have := Cfacts hr j; have := Vbd _ hj
  have := Cstep (S:=S) (show j<k by omega)
  rcases hx with (⟨_,hu,_⟩ | ⟨i,ti,hrr,hi,ei,_⟩)
  · have := Ubd _ hu; omega
  · have := Vbd _ hi
    have := Cstep (S:=S) (show i<j by omega)
    omega

theorem noSplit (hr : S%64=0) {m k t x y d : Nat} (ih : Before S m) (ht : t∈V) (eq : m+13=C S k+t)
    (hd : d∈shift) (hx : 200≤x) (hy : 200≤y) (exy : x+y+d+S=m) :
    (G S x ^^^ G S y)/4 < k+2 := by
  have px := ih x hx (by omega)
  have py := ih y hy (by omega)
  have bd : ∀ a, 200 ≤ a → a+200 ≤ m → G S a/4 < k+2 := by
    intro a ha h
    by_cases e : G S a<4
    · omega
    obtain ⟨r,v,hb,ee⟩ := decomp (ih a ha (by omega)) (by omega)
    have := bandEarlier ht eq hb h; have := band_bd hb; omega
  rw [xhi]
  by_cases lx : G S x<4
  · rw [show G S x/4=0 by omega,Nat.zero_xor]; exact bd y hy (by omega)
  by_cases ly : G S y<4
  · rw [show G S y/4=0 by omega,Nat.xor_zero]; exact bd x hx (by omega)
  obtain ⟨r,v,hb,ee⟩ := decomp px (by omega)
  obtain ⟨s,w,hc,ef⟩ := decomp py (by omega)
  rcases Nat.lt_trichotomy r s with h|h|h
  · have := orderedTooSmall hr ht eq hb hc h (bandEarlier ht eq hc (by omega)) hd
    omega
  · have := band_bd hb; have := band_bd hc
    rw [show G S x/4=G S y/4 by omega,Nat.xor_self]; omega
  · have := orderedTooSmall hr ht eq hc hb h (bandEarlier ht eq hb (by omega)) hd
    omega

end Shift466
