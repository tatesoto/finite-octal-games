import Exact132
import NormalPlay
/-! Common outcomes, least tail parameters, and the growing residue classes. -/
namespace Linear132
open StopOctal StopOctal.NormalPlay
set_option maxHeartbeats 5000000
set_option maxRecDepth 30000
variable {k p N n z : Nat}

def classes := (List.range 216).filter (fun r => 4≤h (r+216))

theorem count_classes : classes.length=16 ∧
    ((List.range 216).filter (fun r => h (r+216)<4)).length=200 := by decide +kernel

theorem in_class (k : Nat) (hn : 4≤n) :
    n%216∈classes ↔ 4≤game (rules k) n := by
  have t : h (n%216+216)=h n := by
    rw [←h_shift (n:=n%216+216) (by omega) (n/216)]
    rw [show n%216+216+216*(n/216)=n+216 by omega]
    exact h_shift hn 1
  have c := clipped k n
  rw [control] at c
  simp only [classes,List.mem_filter,List.mem_range,decide_eq_true_eq,t]
  omega

theorem affine (hk : 0<k) (hn : P k<n+12) :
    game (rules k) (n+P k)=game (rules k) n+
      (if 4≤game (rules k) n then 4 else 0) := by
  have := split_bounds hk
  have h0 : h (n+P k)=h n := h_shift (by omega) k
  have g1 : extra k n=0 := ite_eq_right (by omega)
  have g2 : extra k (n+P k)=0 := ite_eq_right (by omega)
  have h1 : band k (n+P k)=band k n+1 := by
    rw [band,show n+P k-94=n-94+P k by omega,Nat.add_div_right _ (by omega)]
    rfl
  rw [exact_word hk,exact_word hk,g,g,h0,g1,g2,h1]
  split <;> split <;> omega

theorem growing (hk : 0<k) (hn : P k<n+12) (i : Nat) :
    game (rules k) (n+P k*i)=game (rules k) n+
      (if n%216∈classes then 4*i else 0) := by
  have h4 : 4≤n := by have := split_bounds hk; omega
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Nat.mul_succ,←Nat.add_assoc,affine hk (by omega),ih]
    simp only [in_class k h4]
    split <;> split <;> omega

theorem affine132 (hn : 205≤n) :
    game (rules 1) (n+216)=game (rules 1) n+
      (if 4≤game (rules 1) n then 4 else 0) :=
  affine (by decide : 0<1) (n:=n) (by unfold P; omega)

end Linear132
