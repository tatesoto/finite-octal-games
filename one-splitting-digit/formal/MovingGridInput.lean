import MovingPowers
import MovingBitDecode

/-! The filter equations determine every available prefix. We use
absolute logical frames, so c=51 rather than 1 for the readout. -/
namespace Moving.PowFilter
open Moving.Early

structure Solves (c : Nat) (D B : Bank) (N : Nat) : Prop where
  pos : ∀ i, i<4 → ¬D i 0 ∧ ¬B i 0
  eqn : ∀ i, i<4 → ∀ n, n≤N →
    (D i n ↔ high c D B i n) ∧ (B i n ↔ low c D B i n)

variable {c N i n : Nat} {D B : Bank}

theorem exists_filter (hc : 0<c) (N : Nat) : Solves c (pure c) (mixed c) N := by
  refine ⟨fun i _ => ⟨?_,?_⟩,fun _ hi n _ => partition hc hi n⟩
  · rintro ⟨k,_,e⟩
    exact Nat.ne_of_gt (Nat.mul_pos hc (Nat.two_pow_pos k)) e.symm
  · rintro ⟨j,k,_,_,_,e⟩
    have hj : 0<atom c j := Nat.mul_pos hc (Nat.two_pow_pos j)
    omega

theorem sums_local {X Y : Sig} (hx : ¬X 0) (hy : ¬Y 0)
    (eq : ∀ m, m<n → (X m ↔ Y m)) :
    both X X n ↔ both Y Y n := by
  constructor
  · rintro ⟨a,b,ha,hb,h⟩
    have h1 : a≠0 := fun e => hx (e ▸ ha)
    have h2 : b≠0 := fun e => hx (e ▸ hb)
    exact ⟨a,b,(eq _ (by omega)).mp ha,(eq _ (by omega)).mp hb,h⟩
  · rintro ⟨a,b,ha,hb,h⟩
    have h1 : a≠0 := fun e => hy (e ▸ ha)
    have h2 : b≠0 := fun e => hy (e ▸ hb)
    exact ⟨a,b,(eq _ (by omega)).mpr ha,(eq _ (by omega)).mpr hb,h⟩

theorem unique (hc : 0<c) (v : Solves c D B N) (hn : n≤N) (hi : i<4) :
    (D i n ↔ pure c i n) ∧ (B i n ↔ mixed c i n) := by
  have w := exists_filter hc N
  induction n using Nat.strongRecOn generalizing i with
  | ind n ih =>
    have t (j m : Nat) (hm : m≤n) : T D j m ↔ T (pure c) j m := by
      have hj : prev j<4 := Nat.mod_lt _ (by decide)
      exact sums_local (v.pos _ hj).1 (w.pos _ hj).1
        (fun k hk => (ih k (by omega) (by omega) hj).1)
    have hq : prev i<4 := Nat.mod_lt _ (by decide)
    have b : both (B (prev i)) (B (prev i)) n ↔ both (mixed c (prev i)) (mixed c (prev i)) n :=
      sums_local (v.pos _ hq).2 (w.pos _ hq).2
        (fun k hk => (ih k hk (by omega) hq).2)
    have a : wire c (T D 0) n ↔ wire c (T (pure c) 0) n := by
      unfold wire
      apply exists_congr
      intro j
      by_cases e : n=j+c
      · rw [t 0 j (by omega)]
      · exact iff_of_false (fun h => e h.2) (fun h => e h.2)
    obtain ⟨h1,h2⟩ := v.eqn _ hi _ hn
    obtain ⟨h3,h4⟩ := w.eqn _ hi _ hn
    simp only [high,low,reject] at h1 h2 h3 h4
    rw [t i n (Nat.le_refl _),a,b] at h1 h2
    exact ⟨h1.trans h3.symm,h2.trans h4.symm⟩

def collect (D : Bank) := fun n => ∃ i, i<4 ∧ D i n

theorem power_support (v : Solves 51 D B N) (hn : n≤N) :
    collect D n ↔ OneBit.powers n := by
  constructor
  · rintro ⟨i,hi,h⟩
    obtain ⟨k,_,e⟩ := (unique (by decide) v hn hi).1.mp h
    exact ⟨k,e⟩
  · rintro ⟨i,e⟩
    have hi : i%4<4 := Nat.mod_lt _ (by decide)
    exact ⟨_,hi,(unique (by decide) v hn hi).1.mpr ⟨i,rfl,e⟩⟩

/-- Fixed M=256, k=2008; a single coincidence input. The packet at
boundary t contains binary positions 8t-7 through 8t, t≥1. -/
theorem recover {L : Line} {m x : Nat} (hm : L.a.M=256) (hb : 1<L.a.beta)
    (hf : Clock.Fits L.a (L.s (code m x))) :
    Clock.copies L.a=2008 ∧
    (∃ b, OneBit.Flip (OneBit.zero L.a (L.s (code m x))) b) ∧
    ∀ b, OneBit.Flip (OneBit.zero L.a (L.s (code m x))) b →
    (∃ k, ∀ D B a, Solves 51 D B (OneBit.boundary k) →
      OneBit.Reads (collect D) b a k → OneBit.decode? L a k=some (m,x)) ∧
    ∀ k D B a, Solves 51 D B (OneBit.boundary k) →
      OneBit.Reads (collect D) b a k → ∀ z, OneBit.decode? L a k=some z → z=(m,x) := by
  refine ⟨by rw [Clock.copies,hm],
    ⟨_,(OneBit.clock hm hb hf _).mpr rfl⟩,?_⟩
  intro b e
  obtain ⟨_,⟨k,hk⟩,h⟩ := OneBit.correct hm hb hf e
  exact ⟨⟨k,fun D B a v => hk (collect D) a (fun _ hn => power_support v hn)⟩,
    fun _ D _ _ v => h _ (collect D) _ (fun _ hn => power_support v hn)⟩

end Moving.PowFilter
