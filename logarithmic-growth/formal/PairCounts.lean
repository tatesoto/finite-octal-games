import PairConsequences
import DyadicCounts

/-! Exact counts of anomalies on positive heaps; the integer bounds below
    imply the leading coefficients in the paper without a limit argument. -/
open StopOctal OctalGap DyadicCounts
set_option maxHeartbeats 8000000
set_option maxRecDepth 60000

def zeroWord (g : Nat → Nat) (n : Nat) : Nat := if g n=0 then 1 else 0

namespace Small286
def background (n : Nat) := B (n+107)

theorem background_period (n : Nat) : background (n+40)=background n :=
  Bcongr (by omega)

theorem unique_group {i j n t : Nat} (le : C j≤n+124) (lt : n+124<C (j+1))
    (ht : t∈V) (he : n+124=C i+t) : i=j := by
  have := Cfacts i;have := Vbd _ ht
  rcases Nat.lt_trichotomy i j with h|h|h
  · have := Cstep h;omega
  · exact h
  · have := Cstep h;rw [CS] at lt;omega

theorem sg_window : Windowed (game rules) background 400 124 V := by
  intro j n le lt
  change C j≤n+124 at le
  change n+124<C (j+1) at lt
  change game rules n≠B (n+107) ↔ n+124-C j∈V
  have cj := Cfacts j
  have p := exact_word (n+107) (by omega)
  have eg : G (n+107)=game rules n := by simp [G]
  rw [←eg]
  constructor
  · intro bad
    by_cases hh : High (n+107)
    · rcases hh with ⟨_,_,(⟨_,hu,_⟩|⟨i,t,_,ht,he,_⟩)⟩
      · have := Ubd _ hu;omega
      · have ij := unique_group le lt ht he
        subst i;rw [show n+124-C j=t by omega];exact ht
    · exact False.elim (bad ((p.2 hh).trans (low_eq (by omega))))
  · intro ht
    have ev := p.1 (j+2) (f (n+124-C j))
      (.inr ⟨j,n+124-C j,rfl,ht,by omega,rfl⟩)
    have := Bbd (n+107);omega

theorem earlier (n : Nat) (hn : n<276) : game rules n=initial n := by
  by_cases h : n≤132
  · exact verified n h
  have p := exact_word (n+107) (by omega)
  have nh : ¬High (n+107) := by
    rintro ⟨_,_,(⟨_,hh,_⟩|⟨j,_,_,_,eq,_⟩)⟩
    · have := Ubd _ hh;omega
    · have := Cfacts j;omega
  have ne : n+107∉U := fun h => nh (highU h)
  simpa [G,initial,show n≠0 by omega,ne] using p.2 nh

theorem sg_initial_count : count (game rules) background 275=9 := by
  rw [DyadicCounts.congr (u:=initial) (w:=background)
    (by intro n _ hn; rw [earlier n (by omega)])]
  decide +kernel

theorem sg_exact_count (N : Nat) (hn : 276≤N) :
    let j := idx 400 124 N
    count (game rules) background N=9+j*6+prefixLen V (N-before 400 124 j) := by
  have h := exact_count (by decide) sg_window (by decide +kernel)
    (show 400≤N+124 by omega)
  rw [show 400-(124+1)=275 by decide,sg_initial_count,
      show prefixLen V 20=6 by decide +kernel] at h
  exact h

theorem sg_log_count (N : Nat) (hn : 276≤N) :
    6*N.log2 ≤ count (game rules) background N+51 ∧
    count (game rules) background N+33 ≤ 6*N.log2 := by
  have h := bracket (by decide) sg_window (by decide +kernel)
    (show 400≤N+124 by omega)
  rw [show 400-(124+1)=275 by decide,sg_initial_count,
      show prefixLen V 20=6 by decide +kernel] at h
  have := index_logs (by decide) (by decide) (show 400≤N+124 by omega)
  omega

end Small286

namespace Small286
def lost : List Nat := [0,6,10]
theorem pn_window : Windowed (zeroWord (game rules)) (zeroWord background) 400 124 lost := by
  intro j n le lt
  change C j≤n+124 at le
  change n+124<C (j+1) at lt
  have := Cfacts j
  have hz : 0<n := by omega
  have eq : defect n ↔ n+124-C j∈lost := by
    constructor
    · rintro (he|⟨i,t,ht,he⟩)
      · simp at he;omega
      · have hv : ∀ t∈lost, t∈V := by decide +kernel
        have hij := unique_group le lt (hv t ht) he
        change n+124=C i+t at he
        subst i
        rw [show n+124-C j=t by omega];exact ht
    · intro ht; exact .inr ⟨j,n+124-C j,ht,by change n+124=C j+_;omega⟩
  change zeroWord (game rules) n ≠ zeroWord background n ↔ n+124-C j∈lost
  rw [←eq,defects n hz,base_eq hz]
  have h := physical_losses n hz
  rw [NormalPlay.single,base_eq hz] at h
  unfold zeroWord background
  split <;> split <;> omega

theorem pn_initial_count : count (zeroWord (game rules)) (zeroWord background) 275=5 := by
  rw [DyadicCounts.congr (u:=zeroWord initial) (w:=zeroWord background)
    (by intro n _ hn; unfold zeroWord;rw [earlier n (by omega)])]
  decide +kernel

theorem pn_exact_count (N : Nat) (hn : 276≤N) :
    let j := idx 400 124 N
    count (zeroWord (game rules)) (zeroWord background) N=
      5+j*3+prefixLen lost (N-before 400 124 j) := by
  have h := exact_count (by decide) pn_window (by decide +kernel)
    (show 400≤N+124 by omega)
  rw [show 400-(124+1)=275 by decide,pn_initial_count,
      show prefixLen lost 20=3 by decide +kernel] at h
  exact h

theorem pn_log_count (N : Nat) (hn : 276≤N) :
    3*N.log2 ≤ count (zeroWord (game rules)) (zeroWord background) N+25 ∧
    count (zeroWord (game rules)) (zeroWord background) N+16 ≤ 3*N.log2 := by
  have h := bracket (by decide) pn_window (by decide +kernel) (show 400≤N+124 by omega)
  rw [show 400-(124+1)=275 by decide,pn_initial_count,
      show prefixLen lost 20=3 by decide +kernel] at h
  have := index_logs (by decide) (by decide) (show 400≤N+124 by omega)
  omega
end Small286

#print axioms Small286.sg_exact_count
#print axioms Small286.sg_log_count
#print axioms Small286.pn_exact_count
#print axioms Small286.pn_log_count
