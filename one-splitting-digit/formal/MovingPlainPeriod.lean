import MovingStripe
import GuySmith

/-!
Once whole removals have ceased, every value can only decrease on
translation by (m+1)r. Zeroes therefore persist; a 2 needs only a zero
to persist. One extra longest even step suffices for all values.
The bound is independent of the longest *odd* unary step.
-/
namespace Moving.Plain
open StopOctal

variable {R : Rules} {r m n a k z : Nat} (g : Deck R r m)

def cycle (r m : Nat) := r+m*r
def Past (R : Rules) (a : Nat) := ∀ n, a<n → ¬allow R 0 n

theorem finished (R : Rules) : Past R R.width :=
  fun _ h p => Nat.not_lt_of_ge p.2.1 h

include g

theorem period_even : cycle r m%2=0 := by
  have := g.even
  have := g.mul m
  unfold cycle
  omega

theorem different (b : k%2≠n%2) : game R k≠game R n := by
  by_cases e : k%2=0
  · have h := (all g k).heavy e
    rw [(all g n).light (by omega),flip];omega
  · have h := (all g n).heavy (by omega)
    rw [(all g k).light (by omega),flip];omega

omit g in
theorem step_ne (hu : allow R 1 k) (p : 0<n) : game R (n+k)≠game R n := by
  intro h
  exact (game_spec R (n+k)).1 (.inr (.inl ⟨k,hu,by omega,by rw [Nat.add_sub_cancel,h]⟩))

theorem fall (p : 0<n) (h : ¬allow R 0 (n+cycle r m)) :
    game R (n+cycle r m)≤game R n := by
  apply Nat.le_of_not_gt
  intro e
  have b := period_even g
  have o : O R (n+cycle r m) (game R n) := (game_spec R _).2 _ e
  rw [axis g (fun _ _ hv => different g (by omega))] at o
  rcases o with ⟨u,_⟩|⟨_,u⟩|⟨_,u⟩
  · exact h u
  · rw [show n+cycle r m-r=n+m*r by unfold cycle;omega] at u
    exact step_ne ((g.steps _ (g.mul m)).mpr (.inr rfl)) p u.symm
  · rw [show n+cycle r m-m*r=n+r by unfold cycle;omega] at u
    exact step_ne ((g.steps _ g.even).mpr (.inl rfl)) p u.symm

theorem predecessor (he : n%2=0) (hh : ¬allow R 0 n) (nz : z≠1) (q : z≠3)
    (h : z<game R n) :
    ∃ x, 0<x ∧ x<n ∧ n≤x+m*r ∧ game R x=z ∧ allow R 1 (n-x) := by
  have p := g.positive
  have u := g.long
  have a := (options g he nz q).mp ((game_spec _ _).2 _ h)
  rcases a with ⟨e,_⟩|⟨t,e⟩|⟨t,e⟩
  · exact False.elim (hh e)
  · exact ⟨n-r,by omega,by omega,by omega,e.symm,
      by rw [Nat.sub_sub_self (by omega)];exact (g.steps _ g.even).mpr (.inl rfl)⟩
  · exact ⟨n-m*r,by omega,by omega,by omega,e.symm,
      by rw [Nat.sub_sub_self (by omega)];exact (g.steps _ (g.mul m)).mpr (.inr rfl)⟩

theorem keep (e : Past R a) (h : a<n) (lo : game R n≤2) :
    game R (n+cycle r m)=game R n := by
  have cyc := period_even g
  have big : n<n+cycle r m := by unfold cycle;have := g.wide;omega
  have low := fall g (by omega : 0<n) (e _ (by omega))
  by_cases p : n%2=1
  · have u := (all g n).light p
    have v := (all g (n+cycle r m)).light (by omega)
    unfold flip at u v;omega
  have l := (all g n).heavy (by omega)
  have u := (all g (n+cycle r m)).heavy (by omega)
  by_cases y : game R n=0
  · omega
  obtain ⟨x,hx,xb,xn,gx,hk⟩ :=
    predecessor g (by omega : n%2=0) (e _ h) (z:=0) (by decide) (by decide) (by omega)
  have hs := g.positive
  have xh : a<x+cycle r m := by unfold cycle;omega
  have x0 := fall g hx (e _ xh)
  have ne := step_ne hk (by omega : 0<x+cycle r m)
  rw [show x+cycle r m+(n-x)=n+cycle r m by omega] at ne
  omega

theorem drop_five (e : Past R a) (h : a<n) (he : n%2=0) : game R n≤4 := by
  apply Nat.le_of_not_gt
  intro b
  have u (z : Nat) (v : z≤4) (nz : z≠1) (q : z≠3) :
      z=game R (n-r) ∨ z=game R (n-m*r) := by
    have t := (options g he nz q).mp ((game_spec _ _).2 _ (by omega))
    rcases t with ⟨p,_⟩|⟨_,p⟩|⟨_,p⟩
    · exact False.elim (e n h p)
    · exact .inl p
    · exact .inr p
  have := u 0 (by decide) (by decide) (by decide)
  have := u 2 (by decide) (by decide) (by decide)
  have := u 4 (by decide) (by decide) (by decide)
  omega

theorem period (e : Past R a) :
    PeriodFrom (game R) (a+m*r+1) (cycle r m) := by
  intro n hn
  have big : n<n+cycle r m := by unfold cycle;have := g.wide;omega
  by_cases p : n%2=1
  · have t := period_even g
    rw [(all g n).light p,(all g (n+cycle r m)).light (by omega)]
    have q := opposite g g.odd (n:=n+cycle r m) (by unfold cycle;omega)
    have s := adjacent g (n:=n+r) (by omega)
    rw [show n+cycle r m-m*r=n+r by unfold cycle;omega] at q
    rw [Nat.add_sub_cancel] at s
    omega
  have u := drop_five g e (by omega : a<n) (by omega)
  have c := period_even g
  have v := (all g (n+cycle r m)).heavy (by omega)
  have low := fall g (by omega : 0<n) (e _ (by omega))
  apply Nat.le_antisymm _ low
  apply Nat.le_of_not_gt
  intro b
  obtain ⟨x,hx,xb,xn,gx,hk⟩ :=
    predecessor g (by omega : n%2=0) (e _ (by omega)) v.1 v.2.1 b
  have persist := keep g e (by omega : a<x) (by omega)
  have ne := step_ne hk (by omega : 0<x+cycle r m)
  rw [show x+cycle r m+(n-x)=n+cycle r m by omega] at ne
  exact ne (persist.trans gx).symm

end Moving.Plain
