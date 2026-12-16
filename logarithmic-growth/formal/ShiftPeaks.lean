import ShiftCounts286
open StopOctal DyadicCounts
set_option maxHeartbeats 4000000

namespace Shift286
open Small286 (V f)
variable {S : Nat}

def peak (S N : Nat) : Nat :=
  let j := idx (400+2*S) (124+S) N
  4*(j+2)+(if C S j+6 ≤ N+124 then 1 else 0)

theorem running_max (hr : S%40=0) (N : Nat) (hN : 276+S ≤ N) :
    (∀ n ≤ N, game (rules S) n ≤ peak S N) ∧
    (∃ n ≤ N, game (rules S) n = peak S N) := by
  let j := idx (400+2*S) (124+S) N
  have lim := shifted_range N hN
  change C S j ≤ N+124 ∧ N+124<C S (j+1) at lim
  obtain ⟨le,lt⟩ := lim
  have pc : peak S N = 4*(j+2)+(if C S j+6 ≤ N+124 then 1 else 0) := rfl
  rw [pc]
  constructor
  · intro n hn
    by_cases z : n=0
    · rw [z,game_zero];omega
    by_cases sm : game (rules S) n < 4
    · omega
    have w := exact_word hr (n+107) (by omega)
    obtain ⟨r,v,hb,he⟩ := decomp w (by simpa [G] using Nat.le_of_not_gt sm)
    simp only [G,Nat.add_sub_cancel] at he
    have := band_bd hb
    rcases hb with (⟨_,_,_⟩|⟨i,t,_,ht,et,rfl⟩)
    · omega
    have tab : ∀ t∈V, f t ≤ 1 ∧ (t<6 → f t=0) := by decide +kernel
    have := tab _ ht
    rcases Nat.lt_trichotomy i j with hij|hij|hij
    · omega
    · subst i;split <;>omega
    · have := Cstep (S:=S) hij;rw [CS] at lt;omega
  · have hc := Cfacts hr j
    split
    · exact ⟨C S j-118,by omega,occurrence hr (t:=6) (j:=j) (by decide) (by omega)⟩
    · exact ⟨C S j-124,by omega,first hr j⟩

theorem peak_log (N : Nat) (hn : 276+S≤N) :
    4*N.log2≤peak S N+4*(400+2*S).log2 ∧ peak S N+23≤4*N.log2 := by
  have := variable_logs (by omega : 256+(124+S)≤400+2*S)
    (show 400+2*S≤N+(124+S) by omega)
  unfold peak
  dsimp only
  split <;>omega

#print axioms running_max
#print axioms peak_log
end Shift286

