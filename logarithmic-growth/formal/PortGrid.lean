import PortClock

namespace StopOctal.One17.Port
open ClockPhase Clocks Grid Listed
variable {I : Type} {f : Plane I} {b : I} {n i j v : Nat}

def Evolves (R : LocalRule I) (v : Nat) (f : Plane I) :=
  ∀ i j, f i j=R (site i j=v) (if i=0 then Grid.blank else f (i-1) j)
    (if j=0 then Grid.blank else f i (j-1))

theorem grid_mem (h : gridword f b n) : full n := by
  obtain ⟨i,j,he,_⟩ := h;exact ⟨i,j,he⟩

theorem grid_read : gridword f b (site i j) ↔ f i j b := by
  constructor
  · rintro ⟨x,y,he,h⟩
    obtain ⟨rfl,rfl⟩ := site_injective he;exact h
  · intro h;exact ⟨i,j,rfl,h⟩

theorem domain :
    hex (observe (source f) v n) ↔ full n := domain_all

theorem horizontal (f : Plane I) (v i j : Nat) :
    pull (observe (source f) v (site i j)) p0 =
      if i=0 then Grid.blank else f (i-1) j := by
  funext b
  apply propext
  change xRead allOn (gridword f b) (site i j) ↔ _
  rw [xRead_iff (fun n => grid_mem (f:=f) (b:=b) (n:=n))]
  cases i <;> simp [allOn,Grid.blank,grid_read]

theorem vertical (f : Plane I) (v i j : Nat) :
    pull (observe (source f) v (site i j)) p2 =
      if j=0 then Grid.blank else f i (j-1) := by
  funext b
  apply propext
  change yRead allOn (gridword f b) (site i j) ↔ _
  rw [yRead_iff (fun n => grid_mem (f:=f) (b:=b) (n:=n))]
  cases j <;> simp [allOn,Grid.blank,grid_read]

variable {R : LocalRule I}

theorem data (h : Evolves R v f) (b : I) :
    source f (.data b) n ↔ circuit R (observe (source f) v n) (.data b) := by
  rw [circuit,source,domain]
  by_cases hh : full n
  · obtain ⟨i,j,rfl⟩ := hh
    rw [and_iff_right (show full (site i j) from ⟨i,j,rfl⟩),grid_read,
      horizontal,vertical]
    exact Iff.of_eq (congrFun (h i j) b)
  · exact iff_of_false (fun e => hh (grid_mem e)) (fun e => hh e.1)

theorem evolves (h : Evolves R v f) : Law (circuit R) v (source f) := by
  intro n hn x
  cases x with
  | all => exact Iff.rfl
  | clock _ _ r => exact clock_law R hn r
  | data b => exact data h b

theorem finite_iff (f : Plane I) (b : I) :
    Geo.FiniteEvents (source f (.data b)) ↔
      ∃ N, ∀ i j, N≤site i j → ¬f i j b := by
  constructor
  · rintro ⟨N,hN⟩
    exact ⟨N,fun i j hi he => Nat.not_lt_of_ge hi (hN _ ⟨i,j,rfl,he⟩)⟩
  · rintro ⟨N,hN⟩
    refine ⟨N,?_⟩
    rintro n ⟨i,j,rfl,he⟩
    exact Nat.lt_of_not_ge fun h => hN i j h he

set_option maxRecDepth 8192 in
theorem dedicated [Listed I] [DecidableEq I] (h : Evolves R v f) (hv : 32≤v) (b : I) :
    EventuallyPeriodic (fun n => NormalPlay.losing
      ((network (circuit R) (.data b)).G v) [n]) ↔
      ∃ N, ∀ i j, N≤site i j → ¬f i j b :=
  (realization (I:=Bit I) (F:=circuit R) (v:=v) (w:=source f) (Bit.data b) (evolves h) hv (fun n => grid_mem (f:=f) (b:=b) (n:=n))).trans (finite_iff f b)

end StopOctal.One17.Port
