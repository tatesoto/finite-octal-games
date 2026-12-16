import Periods132
import Growth132
import Range132
import Examples132
/-! Main consequences with the normal-play recurrence, not a chosen initial segment. -/
namespace Linear132
open StopOctal StopOctal.NormalPlay
set_option maxHeartbeats 4000000

theorem family_no_period {k : Nat} (hk : 0<k) (N p : Nat) (hp : 0<p) :
    ¬Same (game (rules k)) N p := by
  intro t
  obtain ⟨M,hu,_⟩ := running_exists (rules k) (N+p)
  obtain ⟨a,ha⟩ := higher hk M
  have all (n : Nat) : game (rules k) n≤M := by
    induction n using Nat.strongRecOn with
    | ind n ih =>
      by_cases h : n≤N+p
      · exact hu _ h
      · have v := t (n-p) (by omega)
        rw [Nat.sub_add_cancel (by omega)] at v
        rw [←v]; exact ih _ (by omega)
  have := all a
  omega

theorem level_tail {k : Nat} (hk : 0<k) (z : Nat) :
    Tail (fun n => game (rules k) n=z) (P k*z+94) 216 := by
  intro n hn
  change game (rules k) n=z ↔ game (rules k) (n+216)=z
  by_cases hz : z<4
  · rw [low_values k n hz, low_values k (n+216) hz]
    have hh := h_shift (n:=n) (by omega) 1
    rw [show n+216=n+216*1 by omega,hh]
  · exact ⟨fun t => False.elim (finite_level hk (by omega) hn t),
           fun t => False.elim (finite_level hk (by omega : 4≤z) (by omega : P k*z+94≤n+216) t)⟩

theorem fixed_sum {k : Nat} (hk : 0<k) (L : List Nat) :
    ∃ N, Tail (fun n => losing (rules k) (n::L)) N 216 := by
  refine ⟨P k*value (rules k) L+94,?_⟩
  intro n hn
  simp only [zero_iff,value,xor_zero]
  exact level_tail hk _ n hn

theorem linear132 (N : Nat) :
    ∃ M, Running (rules 1) N M ∧ N/54≤M+3 ∧ M≤N/54+6 :=
  running_max (by decide : 0<1) N

theorem paper132 :
    (∀n, game (rules 0) n=h n) ∧
    (∀n, game (rules 1) n=h n+
      (if 4≤h n then 4*((n-94)/216) else 0)+(if n=202 ∨ n=204 then 1 else 0)) ∧
    (∀n, losing (rules 1) [n] ↔ losing (rules 0) [n]) ∧
    (∀N p, 0<p → (Tail (fun n => losing (rules 1) [n]) N p ↔ 4≤N ∧ 216∣p)) ∧
    (∀N p, 0<p → ¬Same (game (rules 1)) N p) ∧
    (∀M, ∃n, M<game (rules 1) n) := by
  exact ⟨control,formula132,fun n => (same_outcome 1 n).trans (same_outcome 0 n).symm,
    fun _ _ hp => outcome_periods 1 hp,family_no_period (by decide),higher (by decide)⟩

end Linear132
