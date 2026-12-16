import Exact132
import NormalPlay
/-! Exact range, one split versus no split, and linear growth of the running maximum. -/
namespace Linear132
open StopOctal StopOctal.NormalPlay
set_option maxHeartbeats 5000000
set_option maxRecDepth 30000
variable {k n N z i : Nat}

def support (k : Nat) : List Nat :=
  D k :: [1,5,7,9,12,15,23,43,45,84,108,132]

theorem sparsity (hk : 0<k) :
    (support k).Nodup ∧ (support k).length=13 ∧
    (∀ d, d∈support k ↔ (rules k).digit d≠0) ∧
    (rules k).width=max 132 (216*k-87) ∧ (rules k).digit (rules k).width≠0 := by
  have pb := split_bounds hk
  have h : D k=129 ∨ 132<D k := by unfold D P; omega
  refine ⟨?_,rfl,?_,rfl,?_⟩
  · simp only [support,List.nodup_cons]
    simp; omega
  · intro d
    change d∈support k ↔ digits k d≠0
    simp only [digits,support,takes,steps,List.mem_cons,List.not_mem_nil,or_false]
    split <;> split <;> split <;> omega
  · change digits k (max 132 (D k))≠0
    unfold digits
    by_cases u : D k≤132
    · rw [Nat.max_eq_left u,ite_eq_left (by decide : 132∈steps)]
      omega
    · rw [Nat.max_eq_right (by omega),ite_eq_left (show 0<k ∧ D k=D k from ⟨hk,rfl⟩)]
      omega

def unary_steps (R : Rules) :=
  (List.range (R.width+1)).filter (fun d => allow R 1 d)

theorem no_split_bound (R : Rules) (hr : ∀d, ¬allow R 2 d) (n : Nat) :
    game R n≤(unary_steps R).length+1 := by
  let L := 0::(unary_steps R).map (fun d => game R (n-d))
  have u : List.range (game R n) ⊆ L := by
    intro z hz
    rcases (game_spec R n).2 z (List.mem_range.mp hz) with
      ⟨_,rfl⟩|⟨d,hd,_,rfl⟩|⟨d,_,_,hd,_⟩
    · exact .head _
    · apply List.mem_cons.mpr
      right
      apply List.mem_map.mpr
      refine ⟨d,?_,rfl⟩
      simp only [unary_steps,List.mem_filter,List.mem_range,decide_eq_true_eq]
      exact ⟨Nat.lt_succ_of_le hd.2.1,hd⟩
    · exact False.elim (hr d hd)
  simpa only [L,List.length_range,List.length_cons,List.length_map] using
    (List.nodup_range (n:=game R n)).length_le_of_subset u

theorem at_zero (hk : 0<k) (i : Nat) : game (rules k) (P k*i+94)=4*(i+1) := by
  rw [exact_word hk]
  exact donor hk i (.inl rfl)

theorem at_one (hk : 0<k) (i : Nat) : game (rules k) (P k*i+154)=4*(i+1)+1 := by
  rw [exact_word hk]
  exact donor hk i (.inr (.inr (.inl rfl)))

theorem at_six (hk : 0<k) : game (rules k) (P k-14)=6 := by
  have p := split_bounds hk
  have v : P k-14+14=P k ∨ P k-14+12=P k := .inl (by omega)
  rw [exact_word hk,g,exceptional hk v,ite_eq_right (by decide),
      first_band hk (by omega),extra,ite_eq_left v]

theorem tiny (k : Nat) (hz : z<4) : ∃n, 0<n ∧ game (rules k) n=z := by
  have a : ∀ b∈List.range 4,∃m∈List.range 14,0<m ∧ h m=b := by decide +kernel
  obtain ⟨m,_,hp,he⟩ := a z (List.mem_range.mpr hz)
  have := clipped k m
  rw [control] at this
  exact ⟨m,hp,by omega⟩

theorem range_iff (hk : 0<k) (z : Nat) :
    (∃ n, 0<n ∧ game (rules k) n=z) ↔ z≤6 ∨ z%4≤1 := by
  constructor
  · rintro ⟨n,_,rfl⟩
    rw [exact_word hk]
    by_cases h0 : h n<4
    · rw [low_eq k h0]; omega
    have hn : 4≤h n := by omega
    have a := (g_exact hk hn).1
    have := (site hn).values
    by_cases e : n+14=P k ∨ n+12=P k
    · have p := first_band hk (n:=n) (by omega)
      rw [extra,ite_eq_left e] at a; omega
    · rw [extra,ite_eq_right e] at a; omega
  · intro u
    by_cases h0 : z<4
    · exact tiny _ h0
    by_cases h6 : z=6
    · exact ⟨P k-14,by have := split_bounds hk; omega,(at_six hk).trans h6.symm⟩
    by_cases h1 : z%4=0
    · exact ⟨P k*(z/4-1)+94,by omega,(at_zero hk _).trans (by omega)⟩
    · exact ⟨P k*(z/4-1)+154,by omega,(at_one hk _).trans (by omega)⟩

theorem two_heaps (hk : 0<k) (z : Nat) :
    ∃ x y, 0<x ∧ 0<y ∧ value (rules k) [x,y]=z := by
  obtain ⟨x,hx,ex⟩ := (range_iff hk (4*(z/4))).mpr (by omega)
  obtain ⟨y,hy,ey⟩ := tiny k (z:=z%4) (by omega)
  refine ⟨x,y,hx,hy,?_⟩
  simp only [value,ex,ey,Nat.xor_zero]
  have := xor_small (z/4) (by decide : 0<4) (by omega : z%4<4)
  rw [Nat.add_zero,Nat.zero_xor] at this
  omega

theorem higher (hk : 0<k) (M : Nat) : ∃ n, M<game (rules k) n :=
  ⟨P k*M+94,by rw [at_zero hk]; omega⟩

theorem finite_level (hk : 0<k) (hz : 4≤z) (hn : P k*z+94≤n) :
    game (rules k) n≠z := by
  rw [exact_word hk]
  intro e
  have hv : 4≤h n := (g_hi (k:=k)).mp (by omega)
  have := (g_exact hk hv).1
  have v : z≤band k n := by
    have := split_bounds hk
    rw [band,Nat.le_div_iff_mul_le (by omega),Nat.mul_comm z]; omega
  omega

def Running (R : Rules) (N M : Nat) :=
  (∀n, n≤N → game R n≤M) ∧ ∃i, i≤N ∧ game R i=M

theorem running_exists (R : Rules) (N : Nat) : ∃ M, Running R N M := by
  induction N with
  | zero =>
    exact ⟨game R 0,fun n hn => by rw [show n=0 by omega]; exact Nat.le_refl _,0,by decide,rfl⟩
  | succ N ih =>
    obtain ⟨M,hu,i,hi,he⟩ := ih
    by_cases h0 : game R (N+1)≤M
    · refine ⟨M,?_,i,by omega,he⟩
      intro n hn
      by_cases e : n=N+1
      · rw [e]; exact h0
      exact hu n (by omega)
    · refine ⟨game R (N+1),?_,N+1,by omega,rfl⟩
      intro n hn
      by_cases e : n=N+1
      · rw [e]; exact Nat.le_refl _
      have := hu n (by omega); omega

theorem running_max (hk : 0<k) (N : Nat) :
    ∃ M, Running (rules k) N M ∧ N/(54*k)≤M+3 ∧ M≤N/(54*k)+6 := by
  obtain ⟨M,hM⟩ := running_exists (rules k) N
  obtain ⟨i,hi,he⟩ := hM.2
  have hp := split_bounds hk
  have d : N/(54*k)/4=N/P k := by
    rw [Nat.div_div_eq_div_mul,show 54*k*4=P k by unfold P; omega]
  refine ⟨M,hM,?_,?_⟩
  · by_cases h0 : N/P k=0
    · omega
    have pos : 0<N/P k := Nat.pos_of_ne_zero h0
    have a := Nat.mul_div_le N (P k)
    have e : P k*(N/P k-1)+P k=P k*(N/P k) := by
      rw [←Nat.mul_succ, show (N/P k-1).succ=N/P k by omega]
    have := hM.1 _ (show P k*(N/P k-1)+94≤N by omega)
    rw [at_zero hk] at this
    omega
  · have ha : band k i≤N/P k := Nat.div_le_div_right (by omega : i-94≤N)
    have := h_bound i
    rw [exact_word hk,g] at he
    unfold extra at he
    split at he <;> first | omega | split at he <;> omega

end Linear132
