import PortGrid
import GeomSignalEP

namespace StopOctal.One17

abbrev Loss (G : Rules) := fun n => NormalPlay.losing G [n]

structure Facts (G : Rules) (M : Nat) : Prop where
  take : ∀ n, allow G 0 n ↔ Take n
  split : ∀ n, allow G 2 n ↔ n=77225
  maximum : (∀ n, game G n≤529) ∧ ∃ n, game G n=529
  never : ¬EventuallyPeriodic (game G)
  least : EventuallyPeriodic (Loss G) → HasPeriod (Loss G) (M*C) ∧
    ∀ p, HasPeriod (Loss G) p → M*C∣p

namespace Port
open Geo ClockPhase Clocks Grid Listed
variable {I : Type}

/-- The circuit has a trajectory for *every* marker index, even when
that index encodes no Turing input. -/
def simulate (F : LocalRule I) (v : Nat) : Plane I
  | 0,0 => F (site 0 0=v) Grid.blank Grid.blank
  | i+1,0 => F (site (i+1) 0=v) (simulate F v i 0) Grid.blank
  | 0,j+1 => F (site 0 (j+1)=v) Grid.blank (simulate F v 0 j)
  | i+1,j+1 => F (site (i+1) (j+1)=v) (simulate F v i (j+1)) (simulate F v (i+1) j)
termination_by i j => i+j
decreasing_by all_goals omega

theorem simulated (F : LocalRule I) (v : Nat) : Evolves F v (simulate F v) := by
  intro i j
  cases i <;> cases j <;> rw [simulate] <;> simp

theorem clock_nonperiodic : ¬EventuallyPeriodic (First 1 allOn p0) := by
  rintro ⟨t,p,hp,h⟩
  let k := t+p
  have hk : t+p<16^k := Nat.lt_pow_self (by decide)
  have hh : First 1 allOn p0 (16^k) := first0.mpr ⟨⟨k,by simp⟩,trivial⟩
  have ht := (h _ (by omega : t≤16^k)).mp hh
  have hl := e_gap (first0.mp ht) (first0.mp hh) (by omega)
  omega

variable [Listed I] [DecidableEq I]

set_option maxRecDepth 8192
theorem uniform (F : LocalRule I) (b : I) {v : Nat} (hv : 32≤v) :
    Facts ((network (circuit F) (.data b)).G v) (space (Bit I)).M := by
  let r := run (I:=Bit I) (Bit.data b) (evolves (simulated F v))
  have hs := r.selects hv
  refine ⟨hs.take,hs.split,hs.ceiling,?_,?_⟩
  · exact r.detect hv (norm (.state (.clock false p0 .first))) clock_nonperiodic
  · intro he
    have ht := hs.outcome.mp he
    have hg : ∀ i, r.events i → Grid.full i :=
      fun n => grid_mem (f:=simulate F v) (b:=b) (n:=n)
    exact r.least_game hv ((Net.Run.iff_finite hg).mp ht)

end Port
end StopOctal.One17
