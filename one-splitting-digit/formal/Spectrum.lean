import StartupGame
import Guard

/-! Combining the verified short-move and XOR results. Remaining long-range
obligations refer only to pairs of highs, high-low contacts and explicit
witnesses for lower high labels. -/
namespace StopOctal.Short

theorem mixed_high {x y : Nat} (hx : S≤x) (hy : y<S) : S ≤ (x ^^^ y) := by
  apply Nat.le_of_not_gt
  intro h
  have ht : (x ^^^ y ^^^ y) < S := Nat.xor_lt_two_pow (n:=25) h hy
  rw [Nat.xor_assoc,Nat.xor_self,Nat.xor_zero] at ht
  omega

theorem bit25 {x : Nat} (hx : S≤x) (hu : x<2*S) : x.testBit 25 = true := by
  rw [Nat.testBit_eq_decide_div_mod_eq]
  apply decide_eq_true
  change x / 33554432 % 2 = 1
  unfold S at *
  omega

theorem both_high {x y : Nat} (hx : S≤x) (hx' : x<2*S)
    (hy : S≤y) (hy' : y<2*S) : (x ^^^ y)<S := by
  have hb : (x ^^^ y) < 2*S := Nat.xor_lt_two_pow (n:=26) hx' hy'
  apply Nat.lt_of_not_ge
  intro h
  have := bit25 h hb
  rw [Nat.testBit_xor,bit25 hx hx',bit25 hy hy'] at this
  contradiction

theorem low_split {g : Nat → Nat} (w : LowForm g) {n x y d : Nat}
    (he : x+y+d=n) (hd : d%2=1)
    (hx : g x<S) (hy : g y<S) (hn : g n<S) :
    (g x ^^^ g y) ≠ g n := by
  intro e
  have h := congrArg (fun u : Nat => u.testBit 0) e
  change (g x ^^^ g y).testBit 0 = (g n).testBit 0 at h
  rw [Nat.testBit_xor] at h
  simp only [Nat.testBit_zero,low_parity w hx,low_parity w hy,
             low_parity w hn] at h
  by_cases h1 : x%2=1 <;> by_cases h2 : y%2=1 <;> simp [h1,h2] at h <;> omega

structure Skeleton (R : Rules) : Prop where
  base : InitialDigits R (3*P)
  absent : ∀ n, 3*P≤n → ¬allow R 0 n
  unary : ∀ d, allow R 1 d → Shift d ∨ d%2=1 ∨ Safe d
  odd : ∀ d, allow R 2 d → d%2=1

def Split (R : Rules) (n x y : Nat) : Prop :=
  ∃ d, allow R 2 d ∧ 0<x ∧ 0<y ∧ x+y+d=n

theorem split_comm {R : Rules} {n x y : Nat} (h : Split R n x y) :
    Split R n y x := by
  obtain ⟨d,hd,hx,hy,he⟩ := h
  exact ⟨d,hd,hy,hx,by omega⟩

theorem short_legal {R : Rules} (sk : Skeleton R) {g : Nat → Nat}
    {n z : Nat} (hv : Value g n z) : MoveValue R g n z := by
  obtain ⟨m,hm,hlt,hs,he⟩ := hv
  have hb := shift_bounds hs
  have hd := (sk.base.one (n-m) (by omega)).mpr hs
  exact .inr (.inl ⟨n-m,hd,by omega,by rw [show n-(n-m)=m by omega, he]⟩)

/-- These are the obligations on the finite palette and marked layout.
Unlike a full mex hypothesis, they mention no low-low split, low unary
contact, or coverage of low values except the one intended activation. -/
structure Spectrum (R : Rules) (g : Nat → Nat) : Prop where
  bound : ∀ n, g n < 2*S
  start : LowForm g
  hh : ∀ n x y, 3*P≤n → g n<S → Split R n x y → S≤g x → S≤g y →
       (g x ^^^ g y) ≠ g n
  activate : ∀ n, 3*P≤n → S≤g n →
       Inserted g n (background n) ∨
       ∃ x y, Split R n x y ∧ S≤g x ∧ S≤g y ∧ (g x ^^^ g y) = background n
  single : ∀ n m d, 3*P≤n → S≤g n → S≤g m → 0<m → allow R 1 d →
           m+d=n → g m ≠ g n
  mixed : ∀ n x y, 3*P≤n → S≤g n → Split R n x y → S≤g x → g y<S →
          (g x ^^^ g y) ≠ g n
  supply : ∀ n z, 3*P≤n → S≤z → z<g n →
        (∃ m d, 0<m ∧ allow R 1 d ∧ m+d=n ∧ g m=z) ∨
        (∃ x y, Split R n x y ∧ S≤g x ∧ g y<S ∧ (g x ^^^ g y)=z)

namespace Spectrum
variable {R : Rules} {g : Nat → Nat}

theorem miss_low (sk : Skeleton R) (w : Spectrum R g) {n : Nat}
    (hn : 3*P≤n) (hl : g n<S) : ¬MoveValue R g n (g n) := by
  rintro (⟨ha,_⟩ | ⟨d,hd,hdn,he⟩ | ⟨d,x,y,hd,hx,hy,hxy,he⟩)
  · exact sk.absent n hn ha
  · rcases sk.unary d hd with hs | hs
    · have hd0 := hd.1
      apply low_miss w.start.toPulseLayout hn hl
      exact ⟨n-d,by omega,by omega,by rw [show n-(n-d)=d by omega]; exact hs,he.symm⟩
    · exact long_safe w.start hn hl (by omega : n = (n-d)+d) hs he.symm
  · have hs : Split R n x y := ⟨d,hd,hx,hy,hxy⟩
    by_cases hx' : S≤g x <;> by_cases hy' : S≤g y
    · exact w.hh n x y hn hl hs hx' hy' he.symm
    · have h := mixed_high hx' (Nat.lt_of_not_ge hy')
      rw [←he] at h; omega
    · have h := mixed_high hy' (Nat.lt_of_not_ge hx')
      rw [Nat.xor_comm,←he] at h; omega
    · exact low_split w.start hxy (sk.odd d hd)
        (Nat.lt_of_not_ge hx') (Nat.lt_of_not_ge hy') hl he.symm

theorem miss_high (sk : Skeleton R) (w : Spectrum R g) {n : Nat}
    (hn : 3*P≤n) (hl : S≤g n) : ¬MoveValue R g n (g n) := by
  rintro (⟨ha,_⟩ | ⟨d,hd,hdn,he⟩ | ⟨d,x,y,hd,hx,hy,hxy,he⟩)
  · exact sk.absent n hn ha
  · exact w.single n (n-d) d hn hl (by omega) (by omega) hd (by omega) he.symm
  · have hs : Split R n x y := ⟨d,hd,hx,hy,hxy⟩
    by_cases hx' : S≤g x <;> by_cases hy' : S≤g y
    · have h := both_high hx' (w.bound x) hy' (w.bound y)
      rw [←he] at h; omega
    · exact w.mixed n x y hn hl hs hx' (Nat.lt_of_not_ge hy') he.symm
    · rw [Nat.xor_comm] at he
      exact w.mixed n y x hn hl (split_comm hs) hy' (Nat.lt_of_not_ge hx') he.symm
    · have h : (g x ^^^ g y)<S :=
        Nat.xor_lt_two_pow (n:=25) (Nat.lt_of_not_ge hx') (Nat.lt_of_not_ge hy')
      rw [←he] at h; omega

theorem below_mex (sk : Skeleton R) (w : Spectrum R g)
    {n z : Nat} (hn : 3*P≤n) (hz : z < g n) : MoveValue R g n z := by
  by_cases hlow : z<S
  · by_cases he : z=background n
    · have hh : S≤g n := by
        apply Nat.le_of_not_gt
        intro hl
        have := low_le_bg w.start.toPulseLayout hn hl
        omega
      subst z
      rcases w.activate n hn hh with h|⟨x,y,⟨d,hd,hx,hy,hxy⟩,_,_,he⟩
      · exact short_legal sk ((short_low_iff (changes w.start.toPulseLayout) hn hlow).mpr
          (.inr h))
      · exact .inr (.inr ⟨d,x,y,hd,hx,hy,hxy,he.symm⟩)
    · exact short_legal sk (lower_present w.start.toPulseLayout hn hlow hz he)
  · rcases w.supply n z hn (Nat.le_of_not_gt hlow) hz with
      ⟨m,d,hm,hd,he,hg⟩|⟨x,y,⟨d,hd,hx,hy,he⟩,_,_,hg⟩
    · exact .inr (.inl ⟨d,hd,by omega,by rw [show n-d=m by omega,hg]⟩)
    · exact .inr (.inr ⟨d,x,y,hd,hx,hy,he,hg.symm⟩)

theorem realizes (sk : Skeleton R) (w : Spectrum R g) (n : Nat) :
    IsMex (MoveValue R g n) (g n) := by
  by_cases hn : n<3*P
  · have he := move_congr R startup g n
       (fun m hm => (w.start.initial m (by omega)).symm)
    rw [w.start.initial n hn]
    exact (short_mex sk.base n hn).convert he
  · have hn' : 3*P≤n := by omega
    refine ⟨?_,fun z hz => below_mex sk w hn' hz⟩
    by_cases hh : g n<S
    · exact miss_low sk w hn' hh
    · exact miss_high sk w hn' (by omega)

theorem actual (sk : Skeleton R) (w : Spectrum R g) : game R = g :=
  funext fun n => (game_unique R g (realizes sk w) n).symm

theorem sink_deleted (w : Spectrum R g)
    (even : ∀ n, 3*P≤n → g n ≠ background n → n%2=0 → n%P=828279980) :
    OutcomeLayout g where
  initial := w.start.initial
  later n hn := by
    by_cases he : g n=background n
    · exact .inl he
    have hp : n%2=1 ∨ n%P=828279980 := by
      by_cases h : n%2=0
      · exact .inr (even n hn he h)
      · exact .inl (by omega)
    refine .inr ⟨hp,?_⟩
    by_cases hs : g n<S
    · have hc := w.start.low n (by omega) he hs
      have := low_parity w.start hs
      omega
    · unfold S at hs; omega

end Spectrum
end StopOctal.Short
