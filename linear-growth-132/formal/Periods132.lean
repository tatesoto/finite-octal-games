import Exact132
import NormalPlay
/-! Common outcomes, least tail parameters, and the growing residue classes. -/
namespace Linear132
open StopOctal StopOctal.NormalPlay
set_option maxHeartbeats 5000000
set_option maxRecDepth 30000
variable {k p N n z : Nat}

theorem low_values (k n : Nat) (hz : z<4) :
    game (rules k) n=z ↔ h n=z := by
  have t := clipped k n
  rw [control] at t; omega

theorem same_outcome (k n : Nat) : losing (rules k) [n] ↔ h n=0 := by
  rw [single,low_values _ _ (by decide : 0<4)]

theorem max_h : (∀ n, game (rules 0) n≤5) ∧ game (rules 0) 154=5 := by
  constructor
  · intro n; rw [control]; exact h_bound n
  · rw [control]; decide +kernel

def Tail (f : Nat → Prop) (N p : Nat) := ∀n, N≤n → (f n ↔ f (n+p))
def Same (f : Nat → Nat) (N p : Nat) := ∀n, N≤n → f n=f (n+p)

theorem least (hp : 0<p) :
    Tail (fun n => h n=0) N p ↔ 4≤N ∧ 216∣p := by
  constructor
  · intro t
    have reduced (a : Nat) (ha : 4≤a) : h a=0 ↔ h (a+p%216)=0 := by
      have e := t (a+216*N) (by omega)
      change h (a+216*N)=0 ↔ h (a+216*N+p)=0 at e
      rw [h_shift ha,show a+216*N+p=a+p%216+216*(N+p/216) by omega,
        h_shift (by omega)] at e
      exact e
    have probe : ∀d∈List.range 216, (h (4+d)=0 → False) ∨ (h (24+d)=0 → False) ∨
        (h (60+d)=0 → False) ∨ h (8+d)=0 ∨ d=0 := by decide +kernel
    have m : p%216=0 := by
      rcases probe (p%216) (List.mem_range.mpr (by omega)) with a|a|a|a|a
      · exact False.elim (a ((reduced 4 (by decide)).mp (by decide +kernel)))
      · exact False.elim (a ((reduced 24 (by decide)).mp (by decide +kernel)))
      · exact False.elim (a ((reduced 60 (by decide)).mp (by decide +kernel)))
      · exact False.elim ((by decide +kernel : h 8≠0) ((reduced 8 (by decide)).mpr a))
      · exact a
    refine ⟨?_,Nat.dvd_of_mod_eq_zero m⟩
    by_cases e : 4≤N
    · exact e
    have b := (t 3 (by omega)).mp (by decide +kernel)
    rw [show 3+p=219+216*(p/216-1) by omega,h_shift (by omega)] at b
    exact False.elim ((by decide +kernel : h 219≠0) b)
  · rintro ⟨hw,i,rfl⟩ n hn
    change h n=0 ↔ h (n+216*i)=0
    rw [h_shift (by omega)]

theorem outcome_periods (k : Nat) (hp : 0<p) :
    Tail (fun n => losing (rules k) [n]) N p ↔ 4≤N ∧ 216∣p := by
  rw [← least hp]
  simp only [Tail,same_outcome]

theorem control_periods (hp : 0<p) :
    Same (game (rules 0)) N p ↔ 4≤N ∧ 216∣p := by
  simp only [Same,control]
  constructor
  · intro e
    apply (least hp).mp
    intro n hn; change h n=0 ↔ h (n+p)=0; rw [e n hn]
  · rintro ⟨hw,i,rfl⟩ n hn
    rw [h_shift (by omega)]

end Linear132
