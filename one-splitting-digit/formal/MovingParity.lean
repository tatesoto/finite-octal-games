import MovingShell

/-!
Without splitting, two even unary moves suffice to cap all labels at 5.
There is no restriction on the long odd unary moves. Whole moves are
free except on the first odd page, at 4, and in the protected column 2.
-/
namespace Moving.Plain
open StopOctal

structure Deck (R : Rules) (r m : Nat) : Prop where
  wide : 6≤r
  even : r%2=0
  slope : 5≤m
  odd : m%2=1
  none : ∀ k, ¬allow R 2 k
  short : ∀ k, k<2*r → k%2=1 → allow R 1 k
  steps : ∀ k, k%2=0 → (allow R 1 k ↔ k=r ∨ k=m*r)
  opening : ∀ n, n≤r → n%2=1 → allow R 0 n
  closed : ∀ j, ¬allow R 0 (2+j*r)
  four : allow R 0 4

abbrev O (R : Rules) (n z : Nat) := MoveValue R (game R) n z
def page (r n : Nat) := (n-1)/r
def flip (r n : Nat) := 1+2*(page r n%2)
def track (j : Nat) := 2*(j%2)

structure Laws (R : Rules) (r n : Nat) : Prop where
  light : n%2=1 → game R n=flip r n
  heavy : n%2=0 → game R n≠1 ∧ game R n≠3 ∧ game R n≤5
  stripe : ∀ j, n=2+j*r → game R n=track j
  four : n=4 → game R n=2

def Earlier (R : Rules) (r n : Nat) := ∀ t, t<n → Laws R r t
def Axis (R : Rules) (r m n z : Nat) :=
  (allow R 0 n ∧ z=0) ∨ (r<n ∧ z=game R (n-r)) ∨ (m*r<n ∧ z=game R (n-m*r))

variable {R : Rules} {r m n z j : Nat} (g : Deck R r m)

theorem Deck.mul (g : Deck R r m) (j : Nat) : j*r%2=0 := by
  rw [Nat.mul_mod,g.even];simp

theorem Deck.positive (g : Deck R r m) : 0<r := by have := g.wide;omega
theorem Deck.long (g : Deck R r m) : 2*r<m*r :=
  Nat.mul_lt_mul_of_pos_right (by have := g.slope;omega) g.positive

include g

theorem take (hx : 0<j) (hj : j<n) (u : n≤j+2*r) (a : j%2≠n%2) :
    O R n (game R j) :=
  .inr (.inl ⟨n-j,g.short _ (by omega) (by omega),by omega,
    by rw [Nat.sub_sub_self (by omega)]⟩)

theorem axis (h : ∀ k, k<n → k%2≠n%2 → game R k≠z) :
    O R n z ↔ Axis R r m n z := by
  constructor
  · rintro (w|⟨k,hk,lt,eq⟩|⟨k,_,_,hk,_⟩)
    · exact .inl w
    · have a : k%2=0 := by
        apply Classical.byContradiction;intro ne
        exact h (n-k) (by have := hk.1;omega) (by omega) eq.symm
      rcases (g.steps k a).mp hk with rfl|rfl
      · exact .inr (.inl ⟨lt,eq⟩)
      · exact .inr (.inr ⟨lt,eq⟩)
    · exact False.elim (g.none k hk)
  · rintro (w|⟨u,e⟩|⟨u,e⟩)
    · exact .inl w
    · exact .inr (.inl ⟨r,(g.steps _ g.even).mpr (.inl rfl),u,e⟩)
    · exact .inr (.inl ⟨m*r,(g.steps _ (g.mul m)).mpr (.inr rfl),u,e⟩)

theorem even_axis (ih : Earlier R r n) (he : n%2=0) (l : z≠1) (q : z≠3) :
    O R n z ↔ Axis R r m n z := by
  apply axis g
  intro k hk a
  rw [(ih k hk).light (by omega),flip]
  omega

theorem first_page (h : n≤r) : flip r n=1 := by
  have := g.positive
  rw [flip,page,Nat.div_eq_of_lt (by omega)]

theorem opposite (u : j%2=1) (h : j*r<n) :
    flip r (n-j*r)+flip r n=4 := by
  have e : page r n=page r (n-j*r)+j := by
    unfold page
    conv => lhs; rw [show n-1=(n-j*r-1)+j*r by omega,Nat.add_mul_div_right _ _ g.positive]
  rw [flip,flip,e]
  omega

theorem adjacent (h : r<n) : flip r (n-r)+flip r n=4 := by
  simpa using opposite g (j:=1) (n:=n) (by decide) (by simpa using h)

end Moving.Plain
