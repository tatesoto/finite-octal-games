import ShiftCounts466
open StopOctal DyadicCounts
set_option maxHeartbeats 4000000

namespace Shift466
open Small466 (V f)
variable {S : Nat}

def peak (S N : Nat) : Nat :=
  let j := idx (672+2*S) (212+S) N
  4*(j+2)+(if C S j+13≤N+212 then 2 else if C S j+1≤N+212 then 1 else 0)

theorem running_max (hr : S%64=0) (N : Nat) (hN : 460+S ≤ N) :
    (∀ n ≤ N, game (rules S) n ≤ peak S N) ∧
    (∃ n ≤ N, game (rules S) n = peak S N) := by
  let j := idx (672+2*S) (212+S) N
  have lim := shifted_range N hN
  change C S j ≤ N+212 ∧ N+212<C S (j+1) at lim
  obtain ⟨le,lt⟩ := lim
  have pc : peak S N = 4*(j+2)+(if C S j+13≤N+212 then 2 else if C S j+1≤N+212 then 1 else 0) := rfl
  rw [pc]
  constructor
  · intro n hn
    by_cases z : n=0
    · rw [z,game_zero];omega
    by_cases sm : game (rules S) n < 4
    · omega
    have w := exact_word hr (n+199) (by omega)
    obtain ⟨r,v,hb,he⟩ := decomp w (by simpa [G] using Nat.le_of_not_gt sm)
    simp only [G,Nat.add_sub_cancel] at he
    have := band_bd hb
    rcases hb with (⟨_,_,_⟩|⟨i,t,_,ht,et,rfl⟩)
    · omega
    have tab : ∀ t∈V, f t≤2 ∧ (t<13 → f t≤1) ∧ (t<1 → f t=0) := by decide +kernel
    have := tab _ ht
    rcases Nat.lt_trichotomy i j with hij|hij|hij
    · omega
    · subst i
      split
      · omega
      · split <;>omega
    · have := Cstep (S:=S) hij;rw [CS] at lt;omega
  · have hc := Cfacts hr j
    split
    · exact ⟨C S j-199,by omega,occurrence hr (t:=13) (j:=j) (by decide) (by omega)⟩
    · split
      · exact ⟨C S j-211,by omega,occurrence hr (t:=1) (j:=j) (by decide) (by omega)⟩
      · exact ⟨C S j-212,by omega,first hr j⟩

theorem peak_log (N : Nat) (hn : 460+S≤N) :
    4*N.log2≤peak S N+4*(672+2*S).log2 ∧ peak S N+22≤4*N.log2 := by
  have := variable_logs (by omega : 256+(212+S)≤672+2*S)
    (show 672+2*S≤N+(212+S) by omega)
  unfold peak
  dsimp only
  split
  · omega
  · split <;>omega

#print axioms running_max
#print axioms peak_log
end Shift466
