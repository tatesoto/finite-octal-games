import One17Rows

/-! Analytic low-label supply instead of a multiset over all short moves.
The argument works simultaneously for every choice of optional sites.
Among background labels other than the self-label, the only possible
remaining deficits come from a changed clock column read at distance D.
The isolated output deficit is already repaired by the fixed 2P+128. -/
namespace StopOctal.One17

set_option maxHeartbeats 3000000
set_option maxRecDepth 16384

def aux (i : Nat) :=
  if i=1 then 132 else if i=255 then 32638 else
  if i=15 ∨ i=241 then 128*i+12 else 128*i+2

theorem aux_base {i : Nat} (hi : 0<i) (hu : i<256) : Base (aux i) := by
  unfold aux
  split
  · decide
  split
  · decide
  split
  · rename_i h
    rcases h with rfl|rfl <;> decide
  · right;right;left;omega

theorem aux_parity (i : Nat) : aux i%2=0 := by
  unfold aux;repeat' split
  all_goals omega

theorem aux_range {i : Nat} (h : i≠15) (h' : i≠241) :
    128*i-2 ≤ aux i ∧ aux i ≤ 128*i+4 ∧ aux i≠128*i := by
  unfold aux;repeat' split
  all_goals omega

theorem aux_range' {i : Nat} (h : i<255) :
    128*i < aux i ∧ aux i ≤ 128*i+12 := by
  unfold aux;repeat' split
  all_goals omega

def Hole (f : Nat → Nat) (n z : Nat) :=
  ∃ m, m+D=n ∧ z=bg m ∧ f m≠bg m ∧ (m%128=6 ∨ m%128=8)

variable {G : Rules} {f : Nat → Nat} {m n i t z : Nat}

theorem Short.feed (h : Short G) (hn : 32768<n) (hb : Base t)
    (he : f (n-t)=bg (n-t)) (hz : z=bg (n-t)) : MoveValue G f n z :=
  .inr (.inl ⟨t,(h.short _ (Nat.le_of_lt (base_bounds hb).2)).mpr hb,
    Nat.lt_trans (base_bounds hb).2 hn,hz.trans he.symm⟩)

theorem Short.odd (h : Short G) (hf : Stamped f) (hn : 32768<n)
    (hz : z<512) (hp : z%2≠n%2) : MoveValue G f n z := by
  by_cases hc : 3≤n%128
  · let i := (n/128+256-z/2)%256
    let a := 128*i+1
    let b := 128*i+3
    by_cases he : f (n-a)=bg (n-a)
    · exact h.feed hn (.inl (by unfold a i;omega)) he (by unfold bg a i;omega)
    · have h1 : (n-a)/128=(n-b)/128 := by unfold a b i;omega
      have h2 : n-a≠n-b := by unfold a b i;omega
      exact h.feed hn (.inl (by unfold b i;omega)) (hf.other he h1 h2)
        (by unfold bg b i;omega)
  · let i := (n/128+255-z/2)%256
    let a := 128*i+3
    have h1 : 81<(n-a)%128 := by unfold a i;omega
    exact h.feed hn (.inl (by unfold a i;omega)) (hf.last h1)
      (by unfold bg a i;omega)

theorem eq_bg {m n : Nat} (hr : m/128=n/128) (hp : m%2=n%2) : bg m=bg n := by
  unfold bg;rw [hr,hp]

/-- The absent central shift 128·241 is replaced by three nearby shifts.
If the source column c+12 is marked, c+14 is still in the same row. -/
theorem Short.exceptional (h : Short G) (hf : Stamped f) (hn : 32768<n)
    (hz : z=bg (n-30848)) : MoveValue G f n z := by
  by_cases hc : n%128≥116
  · have h1 : 81<(n-30860)%128 := by omega
    exact h.feed hn (by decide) (hf.last h1) (hz.trans (eq_bg (by omega) (by omega)))
  have e0 : (n-30848)/128=(n-30836)/128 := by omega
  by_cases hm : f (n-30836)=bg (n-30836)
  · exact h.feed hn (by decide) hm (hz.trans (eq_bg (by omega) (by omega)))
  have hh := (hf.marked hm).bounds.1
  have e1 : (n-30836)/128=(n-30834)/128 := by
    have hv : ∀ m : Nat, m%128≤81 → m/128=(m+2)/128 := by intro a ha;omega
    rw [show n-30834=n-30836+2 by omega]
    exact hv _ hh
  exact h.feed hn (by decide) (hf.other hm e1 (by omega)) (hz.trans (eq_bg (e0.trans e1) (by omega)))

theorem Short.at_output (h : Short G) (hf : Stamped f)
    (ho : allow G 1 65664) (hn : 32768<n) (hi : 0<i) (hu : i<256)
    (hc : n%128=0) (hm : f (n-128*i)≠bg (n-128*i))
    (hz : z=bg (n-128*i)) : MoveValue G f n z := by
  by_cases he : i=1
  · subst i
    obtain ⟨_,hx,hx'⟩ := (hf.marked hm).out (by omega)
    have hh := hf.ordinary hx'
    refine .inr (.inl ⟨65664,ho,by omega,?_⟩)
    rw [show n-65664=n-128*1-65536 by omega,hh]
    unfold bg at hz ⊢;omega
  let b := aux (i-1)
  have ha : Base b := aux_base (by omega) (by omega)
  have hx : 128*(i-1)<b ∧ b≤128*(i-1)+12 := aux_range' (by omega)
  have hp : b%2=0 := aux_parity _
  have h1 : (n-128*i)/128=(n-b)/128 := by omega
  exact h.feed hn ha (hf.other hm h1 (by omega)) (by unfold bg at hz ⊢;omega)

theorem Short.even (h : Short G) (hf : Stamped f)
    (ho : allow G 1 65664) (hn : 32768<n)
    (hz : z<512) (hp : z%2=n%2) (hne : z≠bg n) :
    MoveValue G f n z ∨ Hole f n z := by
  let i := (n/128+256-z/2)%256
  have hi : 0<i := by unfold bg at hne;unfold i;omega
  have hu : i<256 := Nat.mod_lt _ (by decide)
  have he : z=bg (n-128*i) := by unfold i bg;omega
  by_cases hs : i=241
  · exact .inl (h.exceptional hf hn (by rw [hs] at he;exact he))
  by_cases hm : f (n-128*i)=bg (n-128*i)
  · exact .inl (h.feed hn (.inr (.inl (by omega))) hm he)
  by_cases hc : n%128=0
  · exact .inl (h.at_output hf ho hn hi hu hc hm he)
  have hm' : n%128=6 ∨ n%128=8 ∨ (18≤n%128 ∧ n%128≤81) := by
    have h0 := hf.marked hm
    simp only [Marked,rowTest,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,C] at h0
    omega
  let b := aux i
  have ha : Base b := aux_base hi hu
  have hb : b%2=0 := aux_parity _
  by_cases ha' : i=15 ∧ (n%128=6 ∨ n%128=8)
  · refine .inr ⟨n-128*i,by unfold D;omega,he,hm,by omega⟩
  have hr : b≠128*i ∧ (n-128*i)/128=(n-b)/128 := by
    by_cases ht : i=15
    · have : b=1932 := by unfold b;rw [ht];rfl
      omega
    have hx : 128*i-2 ≤ b ∧ b ≤ 128*i+4 ∧ b≠128*i := aux_range ht hs
    omega
  exact .inl (h.feed hn ha (hf.other hm hr.2 (by omega)) (by unfold bg at he ⊢;omega))

theorem Short.supply (h : Short G) (hf : Stamped f) (ho : allow G 1 65664)
    (hn : 32768<n) (hz : z<512) (hne : z≠bg n) :
    MoveValue G f n z ∨ Hole f n z := by
  by_cases hp : z%2=n%2
  · exact h.even hf ho hn hz hp hne
  · exact .inl (h.odd hf hn hz hp)

end StopOctal.One17
