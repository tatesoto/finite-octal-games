import Frame132

namespace Linear132
open StopOctal
set_option maxHeartbeats 6000000
set_option maxRecDepth 30000

def quick (n : Nat) :=
  oneIf (n ∈ takes) (fun _ => 0) ++
  steps.flatMap (fun d => oneIf (d<n) (fun _ => h (n-d)))

theorem quick_ok (n z : Nat) : z∈quick n ↔ Direct h n z := by
  simp only [quick,Direct,List.mem_append,List.mem_flatMap,mem_oneIf]

theorem table : ∀ n ∈ List.range 352, h n=mex (quick n) := by decide +kernel

theorem h_mex (n : Nat) : IsMex (Direct h n) (h n) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases e : n<352
    · rw [table n (List.mem_range.mpr e)]
      exact (mex_correct _).convert (quick_ok n)
    let m := n-216
    have hm : 136≤m := by unfold m; omega
    have he : m+216=n := by unfold m; omega
    have hh := ih m (by omega)
    have hx : h n=h m := by rw [←he]; exact h_shift (by omega) 1
    rw [hx]
    apply hh.convert
    intro z
    have ho (d : Nat) (hd : d∈steps) : d<m ∧ d<n ∧ h (n-d)=h (m-d) := by
      have hb := step_bounds hd
      refine ⟨by omega,by omega,?_⟩
      rw [show n-d=m-d+216*1 by omega,h_shift (by omega)]
    constructor
    · rintro (⟨a,_⟩|⟨d,hd,_,v⟩)
      · simp [takes] at a; omega
      · exact .inr ⟨d,hd,(ho d hd).2.1,v.trans (ho d hd).2.2.symm⟩
    · rintro (⟨a,_⟩|⟨d,hd,_,v⟩)
      · simp [takes] at a; omega
      · exact .inr ⟨d,hd,(ho d hd).1,v.trans (ho d hd).2.2⟩

theorem control (n : Nat) : game (rules 0) n=h n := by
  symm
  apply game_unique
  intro m
  exact (h_mex m).convert (by intro z; rw [move]; simp)

end Linear132
