import ShiftTheorem466
import ShiftControls466

/-! Outcomes with an arbitrary shift divisible by 64. The comparison lemmas
    from ShiftControls are instantiated here, discharging Early and LateLoss. -/
namespace Shift466
open StopOctal
open Small466 (initial B Bcongr U V Ubd low_eq)
set_option maxHeartbeats 4000000
set_option maxRecDepth 30000
variable {S : Nat}

def holes (s : Nat) : List Nat := [2,6,10,68,194,198,202,460+s,462+s,466+s]

theorem high_iff_hole (hr : S%64=0) {n : Nat} (hn : 225<n) (hb : B (n+199)=0) :
    High S (n+199) ↔ n ∈ holes S := by
  have e : n ∈ holes S ↔ n=460+S ∨ n=462+S ∨ n=466+S := by simp [holes];omega
  rw [e]
  constructor
  · rintro ⟨k,v,(⟨_,hu,_⟩|⟨j,t,_,ht,eq,_⟩)⟩
    · have := Ubd _ hu;omega
    · cases j with
      | zero =>
        rw [C0] at eq
        have e0 : ∀ t ∈ V, B (672+t-13)=0 → t=0 ∨ t=2 ∨ t=6 := by decide +kernel
        have := e0 _ ht ((Bcongr (m:=n+199) (by omega)).trans hb)
        omega
      | succ j =>
        rw [CS] at eq
        have := Cfacts hr j
        have e1 : ∀ t ∈ V, B (64+t-13)≠0 := by decide +kernel
        have h : B (64+t-13)=B (n+199) := Bcongr (by omega)
        exact False.elim (e1 _ ht (h.trans hb))
  · rintro (rfl|rfl|rfl)
    · exact highV (j:=0) (t:=0) (by decide) (by rw [C0];omega)
    · exact highV (j:=0) (t:=2) (by decide) (by rw [C0];omega)
    · exact highV (j:=0) (t:=6) (by decide) (by rw [C0];omega)

theorem initialHoles : ∀ n∈List.range 226, 0<n →
    (initial n=0 ↔ B (n+199)=0 ∧ n∉holes 0) := by decide +kernel

theorem losses (hr : S%64=0) {n : Nat} (hn : 0<n) :
    game (rules S) n = 0 ↔ B (n+199)=0 ∧ n ∉ holes S := by
  by_cases h : n ≤ 225
  · have eq : n∈holes S ↔ n∈holes 0 := by simp [holes];omega
    rw [verified hr n h,eq];exact initialHoles n (List.mem_range.mpr (by omega)) hn
  rw [← show G S (n+199)=game (rules S) n by simp [G]]
  have p := exact_word hr (n+199) (by omega)
  constructor
  · intro e
    have lo := low_value p (by omega)
    rw [low_eq (by omega)] at lo
    have hb := lo.symm.trans e
    refine ⟨hb,fun h' => ?_⟩
    obtain ⟨k,v,hv⟩ := (high_iff_hole hr (by omega : 225<n) hb).mpr h'
    have := p.1 _ _ hv;have := band_bd hv;omega
  · rintro ⟨hb,hh⟩
    have he := p.2 (fun hi => hh ((high_iff_hole hr (by omega : 225<n) hb).mp hi))
    rw [he,low_eq (by omega),hb]

theorem late_loss (hr : S%64=0) : Controls.LateLoss S := by
  intro n hn
  rw [losses hr (by omega)]
  simp [holes]
  omega

theorem tail (hr : S%64=0) {n : Nat} (hn : 467+S≤n) :
    game (rules S) n=0 ↔ B (n+199)=0 := by
  have : n ∉ holes S := by simp [holes];omega
  rw [losses hr (by omega),and_iff_left this]

def Repeats (s N p : Nat) :=
  ∀ n ≥ N, (game (rules s) (n+p)=0 ↔ game (rules s) n=0)

theorem period64 (hr : S%64=0) : Repeats S (467+S) 64 := by
  intro n hn
  rw [tail hr (by omega),tail hr hn,Bcongr (n:=n+64+199) (m:=n+199) (by omega)]

theorem rigid : ∀ r ∈ List.range 64, 0<r → ∃ t ∈ List.range 64,
    ¬(B (t+r)=0 ↔ B t=0) := by decide +kernel

theorem least (hr : S%64=0) {N p : Nat} (hp : 0<p) (rep : Repeats S N p) :
    p%64=0 ∧ 467+S≤N := by
  have ep : p%64=0 := by
    by_cases e : p%64=0
    · exact e
    obtain ⟨t,_,ht⟩ := rigid (p%64) (List.mem_range.mpr (by omega)) (by omega)
    let n := 64*N+1152+t+S-199
    have hn : 467+S≤n := by unfold n;omega
    have h := rep n (by unfold n;omega)
    rw [tail hr (by omega),tail hr hn,Bcongr (n:=n+p+199) (m:=t+p%64) (by unfold n;omega),
        Bcongr (n:=n+199) (m:=t) (by unfold n;omega)] at h
    exact False.elim (ht h)
  refine ⟨ep,?_⟩
  by_cases hh : 467+S≤N
  · exact hh
  have hb : B (466+S+p+199)=0 := (Bcongr (m:=665) (by omega)).trans (by decide)
  have h := (rep (466+S) (by omega)).mp ((tail hr (n:=466+S+p) (by omega)).mpr hb)
  exact False.elim (((losses hr (show 0<466+S by omega)).mp h).2 (by simp [holes]))

theorem exact_outcomes (hr : S%64=0) :
    (∀ n ≥ 467+S, NormalPlay.losing (rules S) [n+64] ↔ NormalPlay.losing (rules S) [n]) ∧
    (∀ N p : Nat, 0<p → (∀ n ≥ N, NormalPlay.losing (rules S) [n+p] ↔
      NormalPlay.losing (rules S) [n]) → p%64=0 ∧ 467+S≤N) := by
  simp only [NormalPlay.single]
  exact ⟨period64 hr,fun _ _ => least hr⟩

theorem earlier (hr : S%64=0) : Controls.Early S := by
  intro n hn
  by_cases h : n≤225
  · exact verified hr n h
  have p := exact_word hr (n+199) (by omega)
  have nh : ¬High S (n+199) := by
    rintro ⟨_,_,(⟨_,hh,_⟩|⟨j,_,_,_,eq,_⟩)⟩
    · have := Ubd _ hh;omega
    · have := Cfacts hr j;omega
  have ne : n+199∉U := fun h => nh (highU h)
  simpa [G,initial,show n≠0 by omega,ne] using p.2 nh

theorem controls_all (hr : S%64=0) :
    ((∀ n, game (variant S []) n≤5) ∧ game (variant S []) 194=5) ∧
    (∀ n, NormalPlay.losing (variant S []) [n] ↔ NormalPlay.losing (rules S) [n]) ∧
    (NormalPlay.losing (rules S) [862+2*S] ∧
     NormalPlay.losing (variant S []) [862+2*S] ∧
     ¬NormalPlay.losing (variant S [199+S]) [862+2*S] ∧
     ¬NormalPlay.losing (variant S [203+S]) [862+2*S]) :=
  ⟨Controls.max_five hr,Controls.unchanged hr (earlier hr) (late_loss hr),
   Controls.both_cases hr (earlier hr) (late_loss hr)⟩

theorem single_labels (hr : S%64=0) :
    game (variant S [199+S]) (461+S) = 5 ∧ game (variant S [203+S]) (465+S) = 5 := by
  constructor
  · rw [Controls.single_values hr (earlier hr) (h:=199) (by decide) (by omega),
      Controls.sing,ite_eq_right (by omega),show 461+S-(460+S)=1 by omega]
    rfl
  · rw [Controls.single_values hr (earlier hr) (h:=203) (by decide) (by omega),
      Controls.sing,ite_eq_right (by omega),show 465+S-(460+S)=5 by omega]
    rfl

#print axioms losses
#print axioms exact_outcomes
#print axioms controls_all
#print axioms single_labels
end Shift466
