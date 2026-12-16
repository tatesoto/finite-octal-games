import MovingPaint
/-! The local alternating low-label check, independent of exact high
values. A trigger may be supplied by a whole move or by any nonterminal
high-high witness. Pairs, isolated changes, repaired pads and the tower
are treated for all integer offsets, including before their first high. -/
namespace Moving.Bands
open StopOctal
variable {R : Rules} {f : Nat → Nat} {r M d n a b x y z : Nat}
variable {m i : Int} {A D J : Int → Prop} {P E H I : Prop}

def Check (R : Rules) (f : Nat → Nat) (r M d n : Nat) :=
  (f n<4 → ¬Low R f r M d n (f n)) ∧
    ∀ z, z<4 → z<f n → z%2=n%2 → Cheap R f n z

structure PairLow (a b n : Nat) : Prop where
  first : a<4
  second : b<4
  parity : a%2=n%2
  other : b%2=n%2
  apart : a≠b

structure Trigger (R : Rules) (f : Nat → Nat) (d n a b : Nat) (P : Prop) : Prop where
  sound : Hook R f d n a → P
  not_other : ¬Hook R f d n b
  complete : P → Cheap R f n a

def Raised (a x : Nat) (E : Prop) := (E → 4≤x) ∧ (¬E → x=a)
def Centered (a b x : Nat) (D : Prop) := (D → x=a) ∧ (¬D → x=b)

def Cell (A D : Int → Prop) (a b x : Nat) (i : Int) :=
  (i%2=0 → Raised a x (A i)) ∧ (i%2=1 → Centered a b x (D i))

theorem PairLow.which (h : PairLow a b n) (hz : z<4) (hp : z%2=n%2) :
    z=a ∨ z=b := by
  rcases h with ⟨_,_,_,_,_⟩;omega

theorem ordinary (g : Grid R f r M d) (hn : 2*r<n)
    (p : PairLow (f n) (f (n-r)) n) (extra : M<n → f (n-M)=f (n-r))
    (ban : ¬Hook R f d n (f n)) : Check R f r M d n := by
  constructor
  · rintro _ (h|⟨_,he⟩|⟨hm,he⟩)
    · exact ban h
    · exact p.apart he
    · exact p.apart (he.trans (extra hm))
  · intro z hz h hp
    rcases p.which hz hp with he|he
    · omega
    · exact .inr (.inl ⟨r,g.step1,by omega,he⟩)

theorem upper (g : Grid R f r M d) (hn : M<n)
    (p : PairLow a b n) (v : Trigger R f d n a b P)
    (w : Raised a (f n) E) (l : Centered a b (f (n-r)) H)
    (t : Centered a b (f (n-M)) I) (hits : E ↔ P ∨ H ∨ I)
    (separate : ¬(H ∧ I)) : Check R f r M d n := by
  have hr : r<n := by have := g.far;omega
  constructor
  · intro hc
    have h : ¬E := fun he => Nat.not_lt_of_ge (w.1 he) hc
    have hx : ¬P := fun hp => h (hits.mpr (.inl hp))
    have hu : ¬H := fun hp => h (hits.mpr (.inr (.inl hp)))
    have hv : ¬I := fun hp => h (hits.mpr (.inr (.inr hp)))
    rw [w.2 h]
    rintro (he|⟨_,he⟩|⟨_,he⟩)
    · exact hx (v.sound he)
    · exact p.apart (he.trans (l.2 hu))
    · exact p.apart (he.trans (t.2 hv))
  · intro z hz hu hp
    rcases p.which hz hp with rfl|rfl
    · have h : E := Classical.byContradiction fun h => by have := w.2 h;omega
      rcases hits.mp h with q|q|q
      · exact v.complete q
      · exact .inr (.inl ⟨r,g.step1,hr,(l.1 q).symm⟩)
      · exact .inr (.inl ⟨M,g.step2,hn,(t.1 q).symm⟩)
    · by_cases q : H
      · exact .inr (.inl ⟨M,g.step2,hn,(t.2 (fun k => separate ⟨q,k⟩)).symm⟩)
      · exact .inr (.inl ⟨r,g.step1,hr,(l.2 q).symm⟩)

theorem lower (g : Grid R f r M d) (hn : M<n)
    (p : PairLow a b n) (v : Trigger R f d n a b P)
    (w : Centered a b (f n) E) (l : Raised a (f (n-r)) H)
    (t : Raised a (f (n-M)) I) (hits : E ↔ H ∧ I ∧ ¬P)
    (small : E → a<b) : Check R f r M d n := by
  have hr : r<n := by have := g.far;omega
  constructor
  · intro hc
    by_cases he : E
    · obtain ⟨hh,hi,hp⟩ := hits.mp he
      rw [w.1 he] at *
      rintro (h|⟨_,h⟩|⟨_,h⟩)
      · exact hp (v.sound h)
      · have := l.1 hh;omega
      · have := t.1 hi;omega
    · rw [w.2 he] at *
      rintro (h|⟨_,h⟩|⟨_,h⟩)
      · exact v.not_other h
      · by_cases hh : H
        · have := l.1 hh;omega
        · exact p.apart (h.trans (l.2 hh)).symm
      · by_cases hi : I
        · have := t.1 hi;omega
        · exact p.apart (h.trans (t.2 hi)).symm
  · intro z hz hu hp
    have hv := p.which hz hp
    have he : ¬E := fun he => by have := small he;have := w.1 he;omega
    have hw := w.2 he
    rw [show z=a by omega]
    by_cases hh : H
    · by_cases hi : I
      · exact v.complete (Classical.byContradiction fun h => he (hits.mpr ⟨hh,hi,h⟩))
      · exact .inr (.inl ⟨M,g.step2,hn,(t.2 hi).symm⟩)
    · exact .inr (.inl ⟨r,g.step1,hr,(l.2 hh).symm⟩)

structure Pattern (m : Int) (A D J : Int → Prop) : Prop where
  stride : m%2=1
  top : ∀ i, i%2=0 → (A i ↔ J i ∨ D (i-1) ∨ D (i-m)) ∧ ¬(D (i-1) ∧ D (i-m))
  bottom : ∀ i, i%2=1 → (D i ↔ A (i-1) ∧ A (i-m) ∧ ¬J i)

theorem Pattern.check (pat : Pattern m A D J) (g : Grid R f r M d) (hn : M<n)
    (p : PairLow a b n) (v : Trigger R f d n a b (J i))
    (w : Cell A D a b (f n) i) (l : Cell A D a b (f (n-r)) (i-1))
    (t : Cell A D a b (f (n-M)) (i-m)) (sm : D i → a<b) : Check R f r M d n := by
  have hm := pat.stride
  rcases (show i%2=0 ∨ i%2=1 by omega) with he|he
  · exact upper g hn p v (w.1 he) (l.2 (by omega)) (t.2 (by omega))
      (pat.top i he).1 (pat.top i he).2
  · exact lower g hn p v (w.2 he) (l.1 (by omega)) (t.1 (by omega)) (pat.bottom i he) sm


def NoneAt (_ : Int) : Prop := False

theorem gap {p x y : Int} (h : x<y) (k : y-x<p) (hx : p ∣ x) (hy : p ∣ y) : False := by
  have := Int.le_of_dvd (by omega : 0<y-x) (Int.dvd_sub hy hx)
  omega

theorem isolated (h : 5≤m) (q : m%2=1) (v : ∀ i, A i → m+1 ∣ i) :
    Pattern m A NoneAt A := by
  refine ⟨q,?_,?_⟩
  · intro i _;simp [NoneAt]
  · intro i _
    refine ⟨fun h => False.elim h,?_⟩
    rintro ⟨h₁,h₂,_⟩
    exact gap (by omega) (by omega) (v _ h₂) (v _ h₁)

def pad (m i : Int) := i=0 ∨ i=m-1
def repair (m i : Int) := pad m i ∨ i=m

theorem repaired (h : 5≤m) (q : m%2=1) :
    Pattern m (pad m) NoneAt (repair m) := by
  refine ⟨q,?_,?_⟩
  · intro i he
    have hi : i≠m := by omega
    simp [NoneAt,repair,hi]
  · intro i he
    refine ⟨fun h => False.elim h,?_⟩
    rintro ⟨h₁,h₂,h₃⟩
    unfold repair pad at *
    omega

def ends (m i : Int) := 0≤i ∧ (m+1 ∣ i ∨ m+1 ∣ i+2)
def center (m i : Int) := 0≤i ∧ m+1 ∣ i+1

theorem plus_stride {x : Int} : (m+1 ∣ x ↔ m+1 ∣ x+(m+1)) := by
  exact ⟨fun h => Int.dvd_add h (Int.dvd_refl _),fun h => by
    have t := Int.dvd_sub h (Int.dvd_refl _)
    rwa [show x+(m+1)-(m+1)=x by omega] at t⟩

theorem center_left : center m (i-1) ↔ 1≤i ∧ m+1 ∣ i := by
  unfold center
  rw [show i-1+1=i by omega]
  exact and_congr (by omega) Iff.rfl

theorem center_right : center m (i-m) ↔ m≤i ∧ m+1 ∣ i+2 := by
  unfold center
  rw [plus_stride,show i-m+1+(m+1)=i+2 by omega]
  exact and_congr (by omega) Iff.rfl

theorem end_left : ends m (i-1) ↔ 1≤i ∧ (m+1 ∣ i-1 ∨ m+1 ∣ i+1) := by
  unfold ends
  rw [show i-1+2=i+1 by omega]
  exact and_congr (by omega) Iff.rfl

theorem end_right : ends m (i-m) ↔ m≤i ∧ (m+1 ∣ i+1 ∨ m+1 ∣ i+3) := by
  unfold ends
  rw [plus_stride,plus_stride (x:=i-m+2),
    show i-m+(m+1)=i+1 by omega,show i-m+2+(m+1)=i+3 by omega]
  exact and_congr (by omega) Iff.rfl

theorem propagated (h : 5≤m) (q : m%2=1)
    (start : J 0) (twin : J (m-1)) (scope : ∀ i, J i → ends m i) :
    Pattern m (ends m) (center m) J := by
  refine ⟨q,?_,?_⟩
  · intro i _
    rw [center_left,center_right]
    refine ⟨⟨?_,?_⟩,?_⟩
    · rintro ⟨hi,hx|hx⟩
      · by_cases f : i=0
        · exact .inl (f.symm ▸ start)
        · exact .inr (.inl ⟨by omega,hx⟩)
      · have := Int.le_of_dvd (by omega : 0<i+2) hx
        by_cases f : i=m-1
        · exact .inl (f.symm ▸ twin)
        · exact .inr (.inr ⟨by omega,hx⟩)
    · rintro (hj|⟨hi,hx⟩|⟨hi,hx⟩)
      · exact scope i hj
      · exact ⟨by omega,.inl hx⟩
      · exact ⟨by omega,.inr hx⟩
    · rintro ⟨⟨_,h₁⟩,⟨_,h₂⟩⟩
      exact gap (by omega) (by omega) h₁ h₂
  · intro i _
    rw [end_left,end_right]
    constructor
    · rintro ⟨hi,hx⟩
      have := Int.le_of_dvd (by omega : 0<i+1) hx
      refine ⟨⟨by omega,.inr hx⟩,⟨by omega,.inl hx⟩,fun e => ?_⟩
      rcases (scope i e).2 with hy|hy
      · exact gap (by omega) (by omega) hy hx
      · exact gap (by omega) (by omega) hx hy
    · rintro ⟨⟨h₀,h₁⟩,⟨_,h₂⟩,_⟩
      refine ⟨by omega,?_⟩
      rcases h₁ with h'|h'
      · rcases h₂ with h''|h''
        · exact h''
        · exact (gap (by omega) (by omega) h' h'').elim
      · exact h'


/-- At Q-iR, only the tower prefix extends beyond alternating labels. -/
def Tower (m i : Int) (x : Nat) :=
  (x=0 ∧ ((i%2=0 ∧ i≠0 ∧ i≤m+1) ∨ (i%2=1 ∧ 2*m+1<i))) ∨
  (x=2 ∧ ((i%2=1 ∧ i≤1) ∨ (i%2=0 ∧ m+2≤i))) ∨
  (x=4 ∧ i%2=1 ∧ 3≤i ∧ i≤2*m+1) ∨ (x=5 ∧ i=0)

def Cup (m i : Int) := i=0 ∨ i%2=1 ∧ m+2≤i ∧ i≤2*m+1

theorem tower_rows (h : 5≤m) (q : m%2=1) (t : Tower m i x)
    (u : Tower m (i+1) y) (v : Tower m (i+m) z) :
    (x<4 → (x=0 ∧ ¬Cup m i ∨ x=2) ∧ x≠y ∧ x≠z) ∧
    (0<x → Cup m i ∨ y=0 ∨ z=0) ∧
    (2<x → y=2 ∨ z=2) := by
  unfold Tower Cup at *
  omega

theorem tower (g : Grid R f r M d) (hn : M<n) (he : n%2=0)
    (h : 5≤m) (q : m%2=1) (v : Trigger R f d n 0 2 (Cup m i))
    (t : Tower m i (f n)) (u : Tower m (i+1) (f (n-r))) (w : Tower m (i+m) (f (n-M))) :
    Check R f r M d n := by
  obtain ⟨hl,h₀,h₂⟩ := tower_rows h q t u w
  have hr : r<n := by have := g.far;omega
  constructor
  · intro hc
    obtain ⟨hx,hy,hz⟩ := hl hc
    rintro (hh|⟨_,hd⟩|⟨_,hd⟩)
    · rcases hx with ⟨hx,hu⟩|hx
      · exact hu (v.sound (hx ▸ hh))
      · exact v.not_other (hx ▸ hh)
    · exact hy hd
    · exact hz hd
  · intro z hz hu hp
    rcases (show z=0 ∨ z=2 by omega) with rfl|rfl
    · rcases h₀ hu with hx|hx|hx
      · exact v.complete hx
      · exact .inr (.inl ⟨r,g.step1,hr,hx.symm⟩)
      · exact .inr (.inl ⟨M,g.step2,hn,hx.symm⟩)
    · rcases h₂ hu with hx|hx
      · exact .inr (.inl ⟨r,g.step1,hr,hx.symm⟩)
      · exact .inr (.inl ⟨M,g.step2,hn,hx.symm⟩)


/-- Only the cell and its two same-column predecessors are inspected.
A negative relative index denotes a point before the root. -/
inductive Window (R : Rules) (f : Nat → Nat) (r M d n : Nat) : Prop where
  | plain (p : PairLow (f n) (f (n-r)) n) (extra : M<n → f (n-M)=f (n-r))
      (ban : ¬Hook R f d n (f n))
  | column {i m : Int} {A D J : Int → Prop} {a b : Nat}
      (pat : Pattern m A D J) (hn : M<n) (p : PairLow a b n)
      (v : Trigger R f d n a b (J i)) (w : Cell A D a b (f n) i)
      (l : Cell A D a b (f (n-r)) (i-1)) (t : Cell A D a b (f (n-M)) (i-m))
      (sm : D i → a<b)
  | ladder {i m : Int} (hn : M<n) (he : n%2=0) (h : 5≤m) (q : m%2=1)
      (v : Trigger R f d n 0 2 (Cup m i)) (t : Tower m i (f n))
      (u : Tower m (i+1) (f (n-r))) (w : Tower m (i+m) (f (n-M)))

theorem Window.check (g : Grid R f r M d) (hn : 2*r<n) (w : Window R f r M d n) :
    Check R f r M d n := by
  cases w with
  | plain p extra ban => exact ordinary g hn p extra ban
  | column pat hn p v w l t sm => exact pat.check g hn p v w l t sm
  | ladder hn he h q v t u w => exact tower g hn he h q v t u w

theorem odd_low (p : PairLow a b n) (h : i%2=1) (w : Cell A D a b x i) : x<4 := by
  by_cases hi : D i
  · rw [(w.2 h).1 hi];exact p.first
  · rw [(w.2 h).2 hi];exact p.second

theorem tower_apart (h : 5≤m) (q : m%2=1) (hx : 4≤x)
    (t : Tower m i x) (u : Tower m (i+1) y) (v : Tower m (i+m) z) :
    x≠y ∧ x≠z := by
  unfold Tower at *
  omega

theorem Window.apart (w : Window R f r M d n) (hx : 4≤f n) :
    f n≠f (n-r) ∧ f n≠f (n-M) := by
  cases w with
  | plain p _ _ => have := p.first;omega
  | @column i m A D J a b pat _ p _ w l t _ =>
    have hi : i%2=0 := by
      by_cases ho : i%2=1
      · have := odd_low p ho w;omega
      · omega
    have hm := pat.stride
    have hl := odd_low p (by omega) l
    have ht := odd_low p (by omega) t
    omega
  | ladder _ _ h q _ t u w => exact tower_apart h q hx t u w


end Moving.Bands
