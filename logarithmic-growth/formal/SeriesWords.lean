import SeriesTrace

namespace StopOctal.One17
open Binary WordCode Raw Effective Second Second.Universal

def letters (u : OctalWord) (P t : Nat) := WinningProblem (rulerWord u P t)

def OccursAfter (X : Nat → Prop) (w : Bits) (B : Nat) :=
  ∃ s, B≤s ∧ ∀ i (hi : i<w.length), X (s+i) ↔ w[i]=true

def OneHole (w : Bits) :=
  ∀ i j (hi : i<w.length) (hj : j<w.length), w[i]=false → w[j]=false → i=j

def SparseTail (X : Nat → Prop) :=
  ∀ (w : Bits) (B : Nat), w.length≤B → (OccursAfter X w B ↔ OneHole w)

theorem tickIndex_large (n : Nat) : n≤tickIndex n := by
  have := Nat.lt_pow_self (n:=n) (by decide : 1<(256:Nat))
  unfold tickIndex;omega

theorem tickIndex_gap {n m : Nat} (h : n<m) : 2*tickIndex n<tickIndex m := by
  have hh := Nat.pow_le_pow_right (by decide : 0<(256:Nat)) (show n+1≤m from h)
  rw [Nat.pow_succ] at hh
  have := Nat.pow_pos (n:=n) (by decide : 0<(256:Nat))
  unfold tickIndex;omega

variable {u : OctalWord} {M : Nat}

theorem near_unique (h : Controlled u M) {s i j : Nat} (hi : i≤s) (hj : j≤s)
    (hx : ¬letters u (M*C) (s+i)) (hy : ¬letters u (M*C) (s+j)) : i=j := by
  have hx' := Classical.byContradiction (mt (h.2.2.2 (s+i)) hx)
  have hy' := Classical.byContradiction (mt (h.2.2.2 (s+j)) hy)
  obtain ⟨n,hn⟩ := hx'
  obtain ⟨m,hm⟩ := hy'
  rcases Nat.lt_trichotomy n m with hl|hl|hl
  · have := tickIndex_gap hl;omega
  · subst m;omega
  · have := tickIndex_gap hl;omega

theorem single_hole (h : Controlled u M) {w : Bits} {B : Nat} (hb : w.length≤B)
    (ho : OccursAfter (letters u (M*C)) w B) : OneHole w := by
  obtain ⟨s,hs,he⟩ := ho
  intro i j hi hj h1 h2
  exact near_unique h (s:=s) (by omega) (by omega)
    (by rw [he i hi,h1];decide) (by rw [he j hj,h2];decide)

private theorem nonzero {b : Bool} (h : b≠false) : b=true := by cases b <;> simp_all

theorem place_hole {w : Bits} (h : OneHole w) :
    ∃ i, i≤w.length ∧ ∀ j (hj : j<w.length), w[j]=true ↔ j≠i := by
  by_cases hz : ∃ i, ∃ hi : i<w.length, w[i]=false
  · obtain ⟨i,hi,he⟩ := hz
    refine ⟨i,by omega,fun j hj => ⟨?_,?_⟩⟩
    · rintro ht rfl;rw [he] at ht;cases ht
    · intro hn;exact nonzero (fun h' => hn (h j i hj hi h' he))
  · exact ⟨w.length,Nat.le_refl _,fun j hj =>
      iff_of_true (nonzero (fun he => hz ⟨j,hj,he⟩)) (Nat.ne_of_lt hj)⟩

theorem large_failure (hf : Marked.FullStride (trace u (M*C)) 1) (B : Nat) :
    ∃ t, B≤t ∧ ¬letters u (M*C) t := by
  obtain ⟨n,hn,hw⟩ := hf.2 [false] B
  refine ⟨tickIndex n,Nat.le_trans hn (tickIndex_large _),?_⟩
  intro ht
  have hh := (hw 0 (by decide)).mp ht
  cases hh

/-- For L≤B the set of length-L factors after B is *exactly* the
L+1 words with at most one negative answer. -/
theorem sparse_tail (h : Controlled u M) (hf : Marked.FullStride (trace u (M*C)) 1) :
    SparseTail (letters u (M*C)) := by
  intro w B hb
  refine ⟨single_hole h hb,fun hw => ?_⟩
  obtain ⟨i,hi,he⟩ := place_hole hw
  obtain ⟨t,ht,hn⟩ := large_failure hf (B+w.length)
  let s := t-i
  have hs : B≤s := by unfold s;omega
  have hx : ¬letters u (M*C) (s+i) := by rwa [show s+i=t by unfold s;omega]
  refine ⟨s,hs,fun j hj => ?_⟩
  rw [he j hj]
  exact ⟨fun ha heq => hx (heq ▸ ha),
    fun hh => Classical.byContradiction (fun hb' => hh (near_unique h (by omega) (by omega) hb' hx))⟩

end StopOctal.One17
