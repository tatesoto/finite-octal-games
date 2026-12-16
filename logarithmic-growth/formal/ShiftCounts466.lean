import ShiftConsequences466
import ShiftIndex
import PairCounts

/-! Leading coefficients and exact counts for fixed, arbitrary S.
    Here j is the paper's k−2 and the effective center is 672+2S. -/
namespace Small466
def background (n : Nat) := B (n+199)
theorem background_period (n : Nat) : background (n+64)=background n :=
  Bcongr (by omega)
end Small466

namespace Shift466
open StopOctal OctalGap DyadicCounts
open Small466 (U u Ubd V f Vbd B Bbd Bcongr background initial low_eq)
variable {S : Nat}
set_option maxHeartbeats 4000000
set_option maxRecDepth 30000

theorem shifted_range (N : Nat) (hn : 460+S≤N) :
    let j := idx (672+2*S) (212+S) N
    C S j ≤ N+212 ∧ N+212 < C S (j+1) := by
  obtain ⟨le,lt⟩ := index_range (by omega : 256+(212+S)≤672+2*S)
    (show 672+2*S≤N+(212+S) by omega)
  rw [←center] at le lt
  dsimp only;omega

theorem unique_group (hr : S%64=0) {i j n t : Nat} (le : C S j≤n+212)
    (lt : n+212<C S (j+1)) (ht : t∈V) (he : n+212=C S i+t) : i=j := by
  have := Cfacts hr i;have := Vbd _ ht
  rcases Nat.lt_trichotomy i j with h|h|h
  · have := Cstep (S:=S) h;omega
  · exact h
  · have := Cstep (S:=S) h;rw [CS] at lt;omega

theorem sg_iff (hr : S%64=0) {j n : Nat} (le : C S j≤n+212) (lt : n+212<C S (j+1)) :
    game (rules S) n≠B (n+199) ↔ n+212-C S j∈V := by
  have cj := Cfacts hr j
  have p := exact_word hr (n+199) (by omega)
  have eg : G S (n+199)=game (rules S) n := by simp [G]
  rw [←eg]
  constructor
  · intro bad
    by_cases hh : High S (n+199)
    · rcases hh with ⟨_,_,(⟨_,hu,_⟩|⟨i,t,_,ht,he,_⟩)⟩
      · have := Ubd _ hu;omega
      · have ij := unique_group hr le lt ht he
        subst i;rw [show n+212-C S j=t by omega];exact ht
    · exact False.elim (bad ((p.2 hh).trans (low_eq (by omega))))
  · intro ht
    have ev := p.1 (j+2) (f (n+212-C S j))
      (.inr ⟨j,n+212-C S j,rfl,ht,by omega,rfl⟩)
    have := Bbd (n+199);omega

theorem window_iff (hr : S%64=0) {j n : Nat} (le : (672+2*S)*2^j≤n+(212+S))
    (lt : n+(212+S)<(672+2*S)*2^(j+1)) :
    game (rules S) n≠background n ↔ n+(212+S)-(672+2*S)*2^j∈V := by
  rw [←center] at le lt ⊢
  rw [show n+(212+S)-(C S j+S)=n+212-C S j by omega]
  exact sg_iff hr (by omega) (by omega)

theorem sg_window (hr : S%64=0) :
    Windowed (game (rules S)) background (672+2*S) (212+S) V :=
  fun _ _ => window_iff hr

theorem unchanged_initial (hr : S%64=0) (n : Nat) (h : 459<n) (hn : n≤459+S) :
    game (rules S) n=background n := by
  have ne : n+199∉U := by intro hu;have := Ubd _ hu;omega
  rw [earlier hr n (by omega),initial,ite_eq_right (by omega),ite_eq_right ne,low_eq (by omega)]
  rfl

theorem sg_initial_count (hr : S%64=0) :
    count (game (rules S)) background (459+S)=13 := by
  rw [count_stable _ _ _ _ (by intro n hl hn;rw [unchanged_initial hr n hl hn])]
  rw [DyadicCounts.congr (u:=initial) (w:=background)
    (by intro n _ hn;rw [earlier hr n (by omega)])]
  decide +kernel

theorem sg_exact_count (hr : S%64=0) (N : Nat) (hn : 460+S≤N) :
    let j := idx (672+2*S) (212+S) N
    count (game (rules S)) background N=
      13+j*7+prefixLen V (N-before (672+2*S) (212+S) j) := by
  have h := exact_count (by omega) (sg_window hr) (by decide +kernel)
    (show 672+2*S≤N+(212+S) by omega)
  rw [show 672+2*S-(212+S+1)=459+S by omega,sg_initial_count hr,
      show prefixLen V 20=7 by decide +kernel] at h
  exact h

theorem sg_log_count (hr : S%64=0) (N : Nat) (hn : 460+S≤N) :
    7*N.log2 ≤ count (game (rules S)) background N+7*(672+2*S).log2 ∧
    count (game (rules S)) background N+36 ≤ 7*N.log2 := by
  have h := bracket (by omega) (sg_window hr) (by decide +kernel)
    (show 672+2*S≤N+(212+S) by omega)
  rw [show 672+2*S-(212+S+1)=459+S by omega,sg_initial_count hr,
      show prefixLen V 20=7 by decide +kernel] at h
  have := variable_logs (by omega : 256+(212+S)≤672+2*S)
    (show 672+2*S≤N+(212+S) by omega)
  omega

#print axioms sg_exact_count
#print axioms sg_log_count

end Shift466
