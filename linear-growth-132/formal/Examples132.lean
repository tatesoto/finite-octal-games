import Exact132
import NormalPlay
/-! Common outcomes, least tail parameters, and the growing residue classes. -/
namespace Linear132
open StopOctal StopOctal.NormalPlay
set_option maxHeartbeats 5000000
set_option maxRecDepth 30000
variable {k p N n z : Nat}

theorem sharp132 : game (rules 1) 204=6 ∧ game (rules 1) 420=9 := by
  rw [formula132,formula132]; decide +kernel

theorem distinguish132 :
    value (rules 1) [202,154]=3 ∧ value (rules 0) [202,154]=0 ∧
    ¬losing (rules 1) [202,154] ∧ losing (rules 0) [202,154] := by
  have v (k : Nat) :
      value (rules k) [202,154]=game (rules k) 202 ^^^ game (rules k) 154 := by
    simp only [value,Nat.xor_zero]
  have a : value (rules 1) [202,154]=3 := by
    rw [v,formula132,formula132]; decide +kernel
  have b : value (rules 0) [202,154]=0 := by
    rw [v,control,control]; decide +kernel
  exact ⟨a,b,fun e => (by have := (zero_iff _ _).mp e; omega),(zero_iff _ _).mpr b⟩

end Linear132
