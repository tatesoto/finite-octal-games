import MovingWindow
import XStart
import XReadout

/-! Interfaces for Appendix A, reducing all-heap mex to explicit local
contacts on the four-low / four-high-band candidate. No unknown game
value occurs in the premises. The construction of the numerical board
from an arbitrary circuit remains a separate task. -/
namespace FixedOctal.Board
open StopOctal
open Moving.Bands

variable {G : Rules} {f : Nat → Nat} {r M d : Nat}

theorem start_of_chart {S : Nat → Bool} (p : FixedOctal.Start.Caps G r S)
    (chart : ∀ n,n≤2*r → f n=FixedOctal.Start.chart r S n) :
    Moving.Bands.Start G f r := by
  constructor
  · rw [chart 0 (by omega)];simp [FixedOctal.Start.chart]
  · intro n a h e
    refine ⟨(p.whole _ (by omega)).mpr ⟨a,h,.inl e⟩,?_⟩
    rw [chart _ (by omega),FixedOctal.Start.first_page a h]
    simp [FixedOctal.Start.first,e]
  · intro n a h e
    rw [chart _ (by omega),FixedOctal.Start.first_page a h,FixedOctal.Start.first]
    have v : n%2≠1 := by omega
    rw [ite_eq_right v]
    by_cases k : S n=true
    · exact .inl ⟨(p.whole _ (by omega)).mpr ⟨a,h,.inr k⟩,ite_eq_left k⟩
    · refine .inr ⟨fun hg => ?_,ite_eq_right k⟩
      have th := (p.whole n (by omega)).mp hg
      exact th.2.2.elim v k
  · rw [chart _ (by have := p.many;omega),p.start_four]
  · intro n a b
    refine ⟨fun k => ?_,?_⟩
    · have h := (p.whole n b).mp k
      omega
    · rw [chart n b,chart (n-r) (by omega),
        FixedOctal.Start.first_page (n:=n-r) (by omega) (by omega)]
      unfold FixedOctal.Start.chart FixedOctal.Start.first
      have hm := p.even
      have q : (n-r)%2=n%2 := by omega
      simp only [ite_eq_right (show n≠0 by omega),ite_eq_right (show ¬n≤r by omega),q]
      rcases Nat.mod_two_eq_zero_or_one n with h|h
      · cases S (n-r) <;> simp [h]
      · simp [h]

structure Ledger (G : Rules) (f : Nat → Nat) (r M d : Nat) : Prop where
  grid : Grid G f r M d
  start : Moving.Bands.Start G f r
  top : ∀ n,f n≤14
  arrives : ∃ n,f n=14
  window : ∀ n,2*r<n → Window G f r M d n
  witnesses : ∀ n z,4≤z → z<f n → Cheap G f n z
  odd_wire : ∀ n k,4≤f n → allow G 1 k → k<n → k%2=1 → f n≠f (n-k)
  double : ∀ n x y,4≤f n → 0<x → 0<y → 0<d → x+y+d=n →
    4≤f x → 4≤f y → f n≠(f x ^^^ f y)
  mixed : ∀ n x y,4≤f n → 0<x → 0<y → 0<d → x+y+d=n →
    f x/4=f n/4 → f y<4 → f y≠(f x ^^^ f n)

theorem Ledger.paint (B : Ledger G f r M d) : Paint G f r M d where
  cap := fun n => by have := B.top n;omega
  grid := B.grid
  start := B.start
  avoid := fun n h => ((B.window n h).check B.grid h).1
  furnish := fun n h => ((B.window n h).check B.grid h).2
  fill := fun n z h _ => B.witnesses n z h
  direct := fun n h _ k l p => by
    rcases Nat.mod_two_eq_zero_or_one k with e|e
    · have nbig : 2*r<n := by
        by_cases j : n≤2*r
        · have := B.start.small B.grid j
          omega
        · omega
      obtain ⟨a,b⟩ := (B.window n nbig).apart h
      rcases B.grid.leaps _ l e with rfl|rfl
      · exact a
      · exact b
    · exact B.odd_wire n k h l p e
  disjoint := fun _ _ _ _ y _ _ _ _ _ => by have := B.top y;omega
  high := fun n h _ x y => B.double n x y h
  mixed := fun n h _ x y => B.mixed n x y h

theorem Ledger.game (B : Ledger G f r M d) : f=StopOctal.game G :=
  B.paint.bounded (fun n => by have := B.top n;omega)

def Ledger.sheet (B : Ledger G f r M d) : Edits.Sheet G where
  label := f
  misses := by rw [B.game];exact fun n => (game_spec G n).1
  fills := by rw [B.game];exact fun n => (game_spec G n).2

theorem Ledger.maximum (B : Ledger G f r M d) :
    (∀ n,StopOctal.game G n≤14) ∧ (∃ n,StopOctal.game G n=14) := by
  rw [←B.game]
  exact ⟨B.top,B.arrives⟩

end FixedOctal.Board

