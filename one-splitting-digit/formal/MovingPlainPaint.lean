import MovingPlainPeriod
import MovingPlainTower

/-! The unsplit half of the board checklist is a consequence of
the digit masks, rather than a separate infinite paint requirement. -/
namespace Moving.Plain
open StopOctal Moving.Bands
variable {R : Rules} {r m n z : Nat} (g : Deck R r m)

def Blank (R : Rules) (r : Nat) := ∀ n, r<n → n≤2*r → ¬allow R 0 n

include g

theorem grid : Grid R (game R) r (m*r) 0 where
  wide := g.wide
  far := g.long
  even := g.even
  far_even := g.mul m
  odd := .inl rfl
  split := fun k => iff_of_false (g.none k) (by omega)
  short := g.short
  leaps := fun k hk he => (g.steps k he).mp hk
  step1 := (g.steps r g.even).mpr (.inl rfl)
  step2 := (g.steps _ (g.mul m)).mpr (.inr rfl)
  parity := by
    intro n h
    by_cases a : n%2=0
    · have := (all g n).heavy a
      omega
    · rw [(all g _).light (by omega),flip]
      omega
  p1 := by
    intro j
    have := g.mul j
    rw [(all g _).light (by omega),flip,page,Nat.add_sub_cancel_left,Nat.mul_div_cancel _ g.positive]
  p2 := fun j => (all g _).stripe j rfl

theorem first_even_shape (a : n%2=0) (e : n≤r) :
    (allow R 0 n ∧ game R n=2) ∨ (¬allow R 0 n ∧ game R n=0) := by
  have v := first_even g (fun x _ => all g x) a e
  have w := (all g _).heavy a
  by_cases u : allow R 0 n
  · have : game R n≠0 := fun h => (game_spec R n).1 (.inl ⟨u,h⟩)
    exact .inl ⟨u,by omega⟩
  · refine .inr ⟨u,Nat.eq_zero_of_not_pos (fun p => ?_)⟩
    have := (options g a (z:=0) (by decide) (by decide)).mp ((game_spec R n).2 0 p)
    rcases this with ⟨l,_⟩|⟨l,_⟩|⟨l,_⟩
    · exact u l
    · omega
    · have := g.long;omega

theorem second_page (b : Blank R r) (h : r<n) (v : n≤2*r) :
    game R n+game R (n-r)=2+2*(n%2) := by
  by_cases a : n%2=1
  · have := g.even
    rw [(all g _).light a,(all g _).light (by omega),Nat.add_comm,adjacent g h,a]
  have ar : n%2=0 := by omega
  have first := first_even g (fun i _ => all g i)
    (n:=n-r) (by have := g.even;omega) (by omega)
  have vals (z : Nat) (u : z≠1) (w : z≠3) : O R n z ↔ z=game R (n-r) := by
    rw [options g ar u w]
    simp [Axis,b n h v,h,show ¬m*r<n by have := g.long;omega]
  have lo := ((all g n).heavy ar).1
  have pl := ((all g (n-r)).heavy (by have := g.even;omega)).1
  have ne : game R n≠game R (n-r) := fun e =>
    (game_spec R n).1 (.inr (.inl ⟨r,(grid g).step1,h,e⟩))
  have zero := fun p : 0<game R n => (vals 0 (by decide) (by decide)).mp ((game_spec R n).2 0 p)
  have two := fun p : 2<game R n => (vals 2 (by decide) (by decide)).mp ((game_spec R n).2 2 p)
  omega

theorem start (b : Blank R r) : Start R (game R) r where
  origin := game_zero R
  odd := fun n _ h e => ⟨g.opening n h e,((all g n).light e).trans (first_page g h)⟩
  even := fun _ _ h e => first_even_shape g e h
  four := (all g 4).four rfl
  next := fun _ h v => ⟨b _ h v,second_page g b h v⟩

theorem cheap (hz : z<game R n) : Cheap R (game R) n z := by
  rcases (game_spec R n).2 z hz with w|w|⟨k,_,_,hk,_⟩
  · exact .inl w
  · exact .inr (.inl w)
  · exact False.elim (g.none k hk)

theorem paint (b : Blank R r) : Paint R (game R) r (m*r) 0 where
  cap := fun n => by have := cap g n;omega
  grid := grid g
  start := start g b
  avoid := fun n _ h e =>
    (game_spec R n).1 ((same (grid g) h ((grid g).parity _ h)).mpr e)
  furnish := fun _ _ _ _ h _ => cheap g h
  fill := fun _ _ _ _ h => cheap g h
  direct := fun n _ _ k hk v h => (game_spec R n).1 (.inr (.inl ⟨k,hk,v,h⟩))
  disjoint := by intros;omega
  high := by intros;omega
  mixed := by intros;omega

end Moving.Plain
