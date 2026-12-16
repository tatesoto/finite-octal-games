import Octal
/-! Lower four options for a candidate board, including both first pages.
A split amount of zero denotes the board with splitting disabled. The
proof reduces every later low mex check to two even steps, a whole move
and equal-band high pairs. No infinite game equation is assumed. -/
namespace Moving.Bands
open StopOctal
variable {R : Rules} {f : Nat → Nat} {r M d n z x y i m : Nat}

structure Grid (R : Rules) (f : Nat → Nat) (r M d : Nat) : Prop where
  wide : 6≤r
  far : 2*r<M
  even : r%2=0
  far_even : M%2=0
  odd : d=0 ∨ d%2=1
  split : ∀k, allow R 2 k ↔ 0<d ∧ k=d
  short : ∀k, k<2*r → k%2=1 → allow R 1 k
  leaps : ∀k, allow R 1 k → k%2=0 → k=r ∨ k=M
  step1 : allow R 1 r
  step2 : allow R 1 M
  parity : ∀n, f n<4 → f n%2=n%2
  p1 : ∀j, f (1+j*r)=1+2*(j%2)
  p2 : ∀j, f (2+j*r)=2*(j%2)

structure Start (R : Rules) (f : Nat → Nat) (r : Nat) : Prop where
  origin : f 0=0
  odd : ∀n, 0<n → n≤r → n%2=1 → allow R 0 n ∧ f n=1
  even : ∀n, 0<n → n≤r → n%2=0 →
    (allow R 0 n ∧ f n=2) ∨ (¬allow R 0 n ∧ f n=0)
  four : f 4=2
  next : ∀n, r<n → n≤2*r → ¬allow R 0 n ∧ f n+f (n-r)=2+2*(n%2)

def Double (f : Nat → Nat) (d n z : Nat) :=
  ∃ x y, 0<x ∧ 0<y ∧ 0<d ∧ x+y+d=n ∧ 4≤f x ∧ 4≤f y ∧
    f x/4=f y/4 ∧ z=(f x ^^^ f y)
def Hook (R : Rules) (f : Nat → Nat) (d n z : Nat) :=
  (allow R 0 n ∧ z=0) ∨ Double f d n z
def Low (R : Rules) (f : Nat → Nat) (r M d n z : Nat) :=
  Hook R f d n z ∨ (r<n ∧ z=f (n-r)) ∨ (M<n ∧ z=f (n-M))
def Floor (R : Rules) (f : Nat → Nat) (r M d n : Nat) :=
  (f n<4 → ¬Low R f r M d n (f n)) ∧
  ∀z, z<4 → z<f n → z%2=n%2 → Low R f r M d n z

structure Bottom (R : Rules) (f : Nat → Nat) (n : Nat) : Prop where
  missing : f n<4 → ¬ MoveValue R f n (f n)
  below : ∀z, z<4 → z<f n → MoveValue R f n z

theorem xor_zero : (x ^^^ y)=0 ↔ x=y := by
  constructor
  · intro h
    have := congrArg (· ^^^ y) h
    simpa only [Nat.xor_assoc,Nat.xor_self,Nat.xor_zero,Nat.zero_xor] using this
  · rintro rfl; exact Nat.xor_self _

theorem same_band (k x y : Nat) :
    (x ^^^ y)<2^k ↔ x/2^k=y/2^k := by
  rw [←xor_zero,←Nat.xor_div_two_pow,Nat.div_eq_zero_iff,or_iff_right (Nat.ne_of_gt (Nat.two_pow_pos k))]

theorem parity (x y : Nat) : (x ^^^ y)%2=(x+y)%2 := by
  have h := Nat.xor_mod_two_pow (a:=x) (b:=y) (n:=1)
  change (x ^^^ y)%2=(x%2 ^^^ y%2) at h
  rw [h,Nat.add_mod]
  rcases (show x%2=0 ∨ x%2=1 by omega) with hx|hx <;>
    rcases (show y%2=0 ∨ y%2=1 by omega) with hy|hy <;> rw [hx,hy] <;> decide

theorem same (g : Grid R f r M d) (hz : z<4) (he : z%2=n%2) :
    MoveValue R f n z ↔ Low R f r M d n z := by
  constructor
  · rintro (h|⟨k,hk,hn,rfl⟩|⟨k,x,y,hk,hx,hy,hn,rfl⟩)
    · exact Or.inl (.inl h)
    · have hp := g.parity _ hz
      rcases g.leaps k hk (by omega) with rfl|rfl
      · exact .inr (.inl ⟨hn,rfl⟩)
      · exact .inr (.inr ⟨hn,rfl⟩)
    · have eq := (same_band 2 _ _).mp hz
      change f x/4=f y/4 at eq
      have hd := (g.split k).mp hk
      have hi : 4≤f x := by
        apply Nat.le_of_not_lt
        intro hc
        have := g.parity x hc
        have := g.parity y (by omega)
        have := g.odd
        rw [parity] at he
        omega
      exact .inl (.inr ⟨x,y,hx,hy,hd.1,by omega,hi,by omega,eq,rfl⟩)
  · rintro ((h|⟨x,y,hx,hy,hd,hn,_,_,_,rfl⟩)|⟨h,rfl⟩|⟨h,rfl⟩)
    · exact .inl h
    · exact .inr (.inr ⟨d,x,y,(g.split d).mpr ⟨hd,rfl⟩,hx,hy,hn,rfl⟩)
    · exact .inr (.inl ⟨r,g.step1,h,rfl⟩)
    · exact .inr (.inl ⟨M,g.step2,h,rfl⟩)

theorem reach (g : Grid R f r M d) (hx : 0<x) (h : x<n) (near : n≤x+2*r)
    (odd : x%2≠n%2) : MoveValue R f n (f x) :=
  .inr (.inl ⟨n-x,g.short _ (by omega) (by omega),by omega,
    by rw [Nat.sub_sub_self (by omega)]⟩)

theorem neighbors (hr : 6≤r) (hx : 1≤x) (hu : x≤2) (hn : 2*r<n) :
    ∃ j, x+j*r+r<n ∧ n≤x+j*r+2*r := by
  let k := (n-x-1)/r
  have hv : r*k+(n-x-1)%r=n-x-1 := Nat.div_add_mod _ _
  have hm := Nat.mod_lt (n-x-1) (show 0<r by omega)
  have hk : 0<k := Nat.div_pos (by omega) (by omega)
  refine ⟨k-1,?_⟩
  have he : (k-1)*r+r=r*k := by
    rw [Nat.mul_comm (k-1),Nat.mul_sub,Nat.mul_one,Nat.sub_add_cancel
      (Nat.le_mul_of_pos_right _ hk)]
  omega

theorem opposite (g : Grid R f r M d) (hz : z<4) (he : z%2≠n%2) (hn : 2*r<n) :
    MoveValue R f n z := by
  let x := 2-z%2
  obtain ⟨j,hl,hu⟩ := neighbors (x:=x) g.wide (by unfold x;omega)
    (by unfold x;omega) hn
  have vals (k : Nat) : f (x+k*r)=z%2+2*(k%2) := by
    unfold x
    rcases (show z%2=0 ∨ z%2=1 by omega) with hz0|hz0
    · rw [hz0,Nat.sub_zero,Nat.zero_add];exact g.p2 _
    · rw [hz0];exact g.p1 _
  have a := vals j
  have b := vals (j+1)
  rw [Nat.succ_mul,←Nat.add_assoc] at b
  have ea := g.parity (x+j*r) (by omega)
  have eb := g.parity (x+j*r+r) (by omega)
  have hx : 1≤x := by unfold x;omega
  rcases (show z=f (x+j*r) ∨ z=f (x+j*r+r) by omega) with h|h
  · exact h.symm ▸ reach g (x:=x+j*r) (by omega) (by omega) hu (by omega)
  · exact h.symm ▸ reach g (x:=x+j*r+r) (by omega) hl (by omega) (by omega)

theorem Floor.finish (h : Floor R f r M d n) (g : Grid R f r M d)
    (hn : 2*r<n) : Bottom R f n := by
  constructor
  · exact fun ht e => h.1 ht ((same g ht (g.parity n ht)).mp e)
  · intro v hv ht
    by_cases he : v%2=n%2
    · exact (same g hv he).mpr (h.2 v hv ht he)
    · exact opposite g hv he hn

theorem Start.sizes (p : Start R f r) (hn : n≤r) :
    f n≤2 ∧ (n%2=1 → f n=1) ∧ (n%2=0 → f n=0 ∨ f n=2) := by
  by_cases h : n=0
  · rw [h,p.origin];decide
  rcases (show n%2=1 ∨ n%2=0 by omega) with h'|h'
  · have := (p.odd _ (by omega) hn h').2
    omega
  · rcases p.even _ (by omega) hn h' with ⟨_,hv⟩|⟨_,hv⟩ <;> omega

theorem Start.small (p : Start R f r) (g : Grid R f r M d) (hn : n≤2*r) : f n<4 := by
  by_cases h : n≤r
  · have := (p.sizes h).1
    omega
  have q := (p.next _ (by omega) hn).2
  have t := p.sizes (n:=n-r) (by omega)
  rcases (show n%2=0 ∨ n%2=1 by omega) with hh|hh
  · omega
  · have := g.even
    have := t.2.1 (by omega)
    omega

theorem Start.exact (p : Start R f r) (g : Grid R f r M d) (hn : n≤2*r)
    (hz : z<4) (he : z%2=n%2) :
    MoveValue R f n z ↔ (allow R 0 n ∧ z=0) ∨ (r<n ∧ z=f (n-r)) := by
  rw [same g hz he]
  have h := g.far
  constructor
  · rintro ((e|⟨x,y,_,_,_,eq,hx,_⟩)|e|⟨q,_⟩)
    · exact .inl e
    · have := p.small g (n:=x) (by omega)
      omega
    · exact .inr e
    · omega
  · exact fun h => h.elim (fun e => .inl (.inl e)) (fun e => .inr (.inl e))

theorem Start.initial (p : Start R f r) (g : Grid R f r M d)
    (hn : n≤r) : Bottom R f n := by
  have hm : n≤2*r := by omega
  constructor
  · intro h
    rw [p.exact g hm h (g.parity n h)]
    rintro (⟨hw,hf⟩|⟨h',_⟩)
    · have hp := hw.1
      have hh := g.parity n h
      rcases p.even n hp hn (by omega) with ⟨_,e⟩|⟨e,_⟩
      · omega
      · exact e hw
    · omega
  · intro z _ hz
    have h : 0<n := by
      by_cases ht : n=0
      · rw [ht,p.origin] at hz;omega
      · omega
    rcases (show n%2=1 ∨ n%2=0 by omega) with h'|h'
    · obtain ⟨ha,hb⟩ := p.odd n h hn h'
      exact .inl ⟨ha,by omega⟩
    · rcases p.even n h hn h' with ⟨ha,hb⟩|⟨_,hb⟩
      · by_cases he : z=0
        · exact .inl ⟨ha,he⟩
        have hi := (p.odd 1 (by decide) (by omega) (by decide)).2
        have : z=f 1 := by omega
        exact this.symm ▸ reach g (x:=1) (by decide) (by omega) (by omega) (by omega)
      · omega

theorem Start.following (p : Start R f r) (g : Grid R f r M d)
    (h : r<n) (hn : n≤2*r) : Bottom R f n := by
  obtain ⟨ha,hf⟩ := p.next n h hn
  have hw := g.wide
  have he := g.even
  have hu := p.sizes (n:=n-r) (by omega)
  have hodd : n%2=1 → f (n-r)=1 := fun _ => hu.2.1 (by omega)
  have hev : n%2=0 → f (n-r)=0 ∨ f (n-r)=2 := fun _ => hu.2.2 (by omega)
  have hone : MoveValue R f n (f (n-r)) :=
    .inr (.inl ⟨r,g.step1,h,rfl⟩)
  constructor
  · intro hh
    rw [p.exact g hn hh (g.parity _ hh)]
    rintro (⟨ht,_⟩|⟨_,ht⟩)
    · exact ha ht
    · omega
  · intro z _ hz
    by_cases sameAs : z=f (n-r)
    · exact sameAs.symm ▸ hone
    rcases (show z=f 1 ∧ n%2=0 ∨ z=f 2 ∧ n%2=1 ∨ z=f 4 ∧ n%2=1 by
      have := (p.odd 1 (by decide) (by omega) (by decide)).2
      have : f 2=0 := by simpa only [Nat.zero_mul,Nat.add_zero] using g.p2 0
      have := p.four
      omega) with ⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩
    · exact reach g (by decide) (by omega) (by omega) (by omega)
    · exact reach g (by decide) (by omega) (by omega) (by omega)
    · exact reach g (by decide) (by omega) (by omega) (by omega)

theorem bottom (p : Start R f r) (g : Grid R f r M d)
    (k : ∀ n, 2*r<n → Floor R f r M d n) (n : Nat) :
    Bottom R f n := by
  by_cases h : n≤r
  · exact p.initial g h
  by_cases hn : n≤2*r
  · exact p.following g (by omega) hn
  · exact (k n (by omega)).finish g (by omega)


end Moving.Bands
