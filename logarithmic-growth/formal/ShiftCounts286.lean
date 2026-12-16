import ShiftConsequences
import ShiftIndex
import PairCounts

/-! Leading coefficients and exact counts for fixed, arbitrary S.
    Here j is the paper's k−2 and the effective center is 400+2S. -/
namespace Shift286
open StopOctal OctalGap DyadicCounts
open Small286 (U u Ubd V f Vbd B Bbd Bcongr background initial low_eq lost)
variable {S : Nat}
set_option maxHeartbeats 4000000
set_option maxRecDepth 30000

theorem shifted_range (N : Nat) (hn : 276+S≤N) :
    let j := idx (400+2*S) (124+S) N
    C S j ≤ N+124 ∧ N+124 < C S (j+1) := by
  obtain ⟨le,lt⟩ := index_range (by omega : 256+(124+S)≤400+2*S)
    (show 400+2*S≤N+(124+S) by omega)
  rw [←center] at le lt
  dsimp only;omega

theorem unique_group (hr : S%40=0) {i j n t : Nat} (le : C S j≤n+124)
    (lt : n+124<C S (j+1)) (ht : t∈V) (he : n+124=C S i+t) : i=j := by
  have := Cfacts hr i;have := Vbd _ ht
  rcases Nat.lt_trichotomy i j with h|h|h
  · have := Cstep (S:=S) h;omega
  · exact h
  · have := Cstep (S:=S) h;rw [CS] at lt;omega

theorem sg_iff (hr : S%40=0) {j n : Nat} (le : C S j≤n+124) (lt : n+124<C S (j+1)) :
    game (rules S) n≠B (n+107) ↔ n+124-C S j∈V := by
  have cj := Cfacts hr j
  have p := exact_word hr (n+107) (by omega)
  have eg : G S (n+107)=game (rules S) n := by simp [G]
  rw [←eg]
  constructor
  · intro bad
    by_cases hh : High S (n+107)
    · rcases hh with ⟨_,_,(⟨_,hu,_⟩|⟨i,t,_,ht,he,_⟩)⟩
      · have := Ubd _ hu;omega
      · have ij := unique_group hr le lt ht he
        subst i;rw [show n+124-C S j=t by omega];exact ht
    · exact False.elim (bad ((p.2 hh).trans (low_eq (by omega))))
  · intro ht
    have ev := p.1 (j+2) (f (n+124-C S j))
      (.inr ⟨j,n+124-C S j,rfl,ht,by omega,rfl⟩)
    have := Bbd (n+107);omega

theorem window_iff (hr : S%40=0) {j n : Nat} (le : (400+2*S)*2^j≤n+(124+S))
    (lt : n+(124+S)<(400+2*S)*2^(j+1)) :
    game (rules S) n≠background n ↔ n+(124+S)-(400+2*S)*2^j∈V := by
  rw [←center] at le lt ⊢
  rw [show n+(124+S)-(C S j+S)=n+124-C S j by omega]
  exact sg_iff hr (by omega) (by omega)

theorem sg_window (hr : S%40=0) :
    Windowed (game (rules S)) background (400+2*S) (124+S) V :=
  fun _ _ => window_iff hr

theorem earlier (hr : S%40=0) (n : Nat) (hn : n<276+S) :
    game (rules S) n=initial n := by
  by_cases h : n≤132
  · exact verified hr n h
  have p := exact_word hr (n+107) (by omega)
  have nh : ¬High S (n+107) := by
    rintro ⟨_,_,(⟨_,hh,_⟩|⟨j,_,_,_,eq,_⟩)⟩
    · have := Ubd _ hh;omega
    · have := Cfacts hr j;omega
  have ne : n+107∉U := fun h => nh (highU h)
  simpa [G,initial,show n≠0 by omega,ne] using p.2 nh

theorem unchanged_initial (hr : S%40=0) (n : Nat) (h : 275<n) (hn : n≤275+S) :
    game (rules S) n=background n := by
  have ne : n+107∉U := by intro hu;have := Ubd _ hu;omega
  rw [earlier hr n (by omega),initial,ite_eq_right (by omega),ite_eq_right ne,low_eq (by omega)]
  rfl

theorem sg_initial_count (hr : S%40=0) :
    count (game (rules S)) background (275+S)=9 := by
  rw [count_stable _ _ _ _ (by intro n hl hn;rw [unchanged_initial hr n hl hn])]
  rw [DyadicCounts.congr (u:=initial) (w:=background)
    (by intro n _ hn;rw [earlier hr n (by omega)])]
  decide +kernel

theorem sg_exact_count (hr : S%40=0) (N : Nat) (hn : 276+S≤N) :
    let j := idx (400+2*S) (124+S) N
    count (game (rules S)) background N=
      9+j*6+prefixLen V (N-before (400+2*S) (124+S) j) := by
  have h := exact_count (by omega) (sg_window hr) (by decide +kernel)
    (show 400+2*S≤N+(124+S) by omega)
  rw [show 400+2*S-(124+S+1)=275+S by omega,sg_initial_count hr,
      show prefixLen V 20=6 by decide +kernel] at h
  exact h

theorem sg_log_count (hr : S%40=0) (N : Nat) (hn : 276+S≤N) :
    6*N.log2 ≤ count (game (rules S)) background N+6*(400+2*S).log2 ∧
    count (game (rules S)) background N+33 ≤ 6*N.log2 := by
  have h := bracket (by omega) (sg_window hr) (by decide +kernel)
    (show 400+2*S≤N+(124+S) by omega)
  rw [show 400+2*S-(124+S+1)=275+S by omega,sg_initial_count hr,
      show prefixLen V 20=6 by decide +kernel] at h
  have := variable_logs (by omega : 256+(124+S)≤400+2*S)
    (show 400+2*S≤N+(124+S) by omega)
  omega

#print axioms sg_exact_count
#print axioms sg_log_count


theorem pn_window (hr : S%40=0) :
    Windowed (zeroWord (game (rules S))) (zeroWord background) (400+2*S) (124+S) lost := by
  intro j n le lt
  have sg := window_iff hr le lt
  let t := n+(124+S)-(400+2*S)*2^j
  change game (rules S) n≠background n ↔ t∈V at sg
  have et : n+124=C S j+t := by
    unfold t;rw [←center] at le ⊢;omega
  change zeroWord (game (rules S)) n ≠ zeroWord background n ↔ t∈lost
  by_cases ht : t∈V
  · have e := occurrence hr ht et
    have c := Cfacts hr j
    have hb : background n=B (23+t) := Bcongr (by omega)
    have hz : ∀ u∈V, B (23+u)=0 ↔ u∈lost := by decide +kernel
    have := hz _ ht
    unfold zeroWord
    rw [e,hb,←hz _ ht]
    split <;> split <;> omega
  · have hl : t∉lost := fun h => ht ((show ∀ x∈lost, x∈V by decide +kernel) t h)
    have eq : game (rules S) n=background n := Classical.byContradiction (fun he => ht (sg.mp he))
    unfold zeroWord;rw [eq];simp [hl]

theorem pn_initial_count (hr : S%40=0) :
    count (zeroWord (game (rules S))) (zeroWord background) (275+S)=5 := by
  rw [count_stable _ _ _ _ (by intro n hl hn;unfold zeroWord;rw [unchanged_initial hr n hl hn])]
  rw [DyadicCounts.congr (u:=(zeroWord initial)) (w:=(zeroWord background))
    (by intro n _ hn;unfold zeroWord;rw [earlier hr n (by omega)])]
  decide +kernel

theorem pn_exact_count (hr : S%40=0) (N : Nat) (hn : 276+S≤N) :
    let j := idx (400+2*S) (124+S) N
    count (zeroWord (game (rules S))) (zeroWord background) N=
      5+j*3+prefixLen lost (N-before (400+2*S) (124+S) j) := by
  have h := exact_count (by omega) (pn_window hr) (by decide +kernel)
    (show 400+2*S≤N+(124+S) by omega)
  rw [show 400+2*S-(124+S+1)=275+S by omega,pn_initial_count hr,
      show prefixLen lost 20=3 by decide +kernel] at h
  exact h

theorem pn_log_count (hr : S%40=0) (N : Nat) (hn : 276+S≤N) :
    3*N.log2 ≤ count (zeroWord (game (rules S))) (zeroWord background) N+3*(400+2*S).log2 ∧
    count (zeroWord (game (rules S))) (zeroWord background) N+16 ≤ 3*N.log2 := by
  have h := bracket (by omega) (pn_window hr) (by decide +kernel)
    (show 400+2*S≤N+(124+S) by omega)
  rw [show 400+2*S-(124+S+1)=275+S by omega,pn_initial_count hr,
      show prefixLen lost 20=3 by decide +kernel] at h
  have := variable_logs (by omega : 256+(124+S)≤400+2*S)
    (show 400+2*S≤N+(124+S) by omega)
  omega

#print axioms pn_exact_count
#print axioms pn_log_count

end Shift286
