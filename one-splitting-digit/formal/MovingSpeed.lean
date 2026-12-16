import MovingWait

/-! Sparse effective time schedules stay sparse under dilation. This
is the only geometric fact needed for slow growth. -/
namespace Moving.Serial
open StopOctal Binary Effective

def Expands (f : Nat → Nat) := ∀ {i j}, i<j → f i<f j

theorem Expands.gap {f : Nat → Nat} (h : Expands f) {i j : Nat} (e : i≤j) :
    f i + (j-i) ≤ f j := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le e
  clear e
  induction t with
  | zero => simp
  | succ t ih => have := h (show i+t<i+(t+1) by omega);omega

theorem Expands.lower {f : Nat → Nat} (h : Expands f) (i : Nat) : i≤f i := by
  have := h.gap (Nat.zero_le i)
  omega

theorem Expands.reflect {f : Nat → Nat} (h : Expands f) {i j : Nat} (e : f i<f j) :
    i<j := Nat.lt_of_not_ge fun h1 => by have := h.gap h1;omega

def Located (r : Rate) (loc : Nat → Nat) (S : Nat → Prop) :=
  ∀ t, S t → ∃ i, loc (r.schedule.time i)=t

namespace Located
variable {r : Rate} {loc : Nat → Nat} {S : Nat → Prop} {k : Nat} {f : Nat → Nat}

theorem pull (hl : Expands loc) (h : Located r loc S) (hk : ∀ i, i<k → S (f i))
    (hs : Spaced 0 k f) :
    ∃ g, (∀ i, i<k → loc (r.schedule.time (g i))=f i) ∧ Spaced 0 k g := by
  have choose (i : Nat) : ∃ j, i<k → loc (r.schedule.time j)=f i := by
    by_cases e : i<k
    · obtain ⟨j,hj⟩ := h _ (hk i e)
      exact ⟨j,fun _ => hj⟩
    · exact ⟨0,fun e' => False.elim (e e')⟩
  let g (i : Nat) := Classical.choose (choose i)
  have hg (i : Nat) (hi : i<k) : loc (r.schedule.time (g i))=f i :=
    Classical.choose_spec (choose i) hi
  refine ⟨g,hg,?_⟩
  intro i j hij hj
  have e : f i < f j := hs i j hij hj
  rw [←hg i (by omega),←hg j hj] at e
  exact r.schedule.reflect (hl.reflect e)

theorem early (hl : Expands loc) (h : Located r loc S) (N : Nat)
    (hk : (size (fun i => i≤N ∧ S i)).has k) : 4*k ≤ r.h N := by
  by_cases zero : k=0
  · rw [zero];omega
  obtain ⟨f,hf,hs⟩ := hk
  obtain ⟨g,hg,ht⟩ := h.pull hl (f:=f) (fun i hi => (hf i hi).2) hs
  have hj : k-1<k := by omega
  have he : r.schedule.time (g (k-1))≤N :=
    Nat.le_trans (hl.lower _) (Nat.le_trans (Nat.le_of_eq (hg _ hj)) (hf _ hj).1)
  have := ht.growth _ hj
  exact Nat.le_trans (by omega) (Nat.le_trans (r.growth (g (k-1))) (r.mono he))

theorem interval (hl : Expands loc) (h : Located r loc S) (a N : Nat)
    (hk : (size (Window a N S)).has k) : k≤1 ∨ 4*k≤r.h N := by
  by_cases one : k≤1
  · exact .inl one
  right
  obtain ⟨f,hf,hs⟩ := hk
  obtain ⟨g,hg,ht⟩ := h.pull hl (f:=f) (fun i hi => (hf i hi).2.2) hs
  have h0 : 0<k := by omega
  have hj : k-1<k := by omega
  have he : g 0 < g (k-1) := ht 0 _ (by omega) hj
  have hl0 := hl.gap (Nat.le_of_lt (r.schedule.strict he))
  rw [hg 0 h0,hg _ hj] at hl0
  have t : r.schedule.time (g (k-1))-r.schedule.time (g 0)≤N := by
    have := (hf 0 h0).1
    have := (hf _ hj).2.1
    omega
  have := ht.growth _ hj
  exact Nat.le_trans (by omega) (Nat.le_trans (r.spread he) (r.mono t))

end Located

structure Timed (P : Pulse) (w : Bits) (base : Nat) (g : Nat → Nat)
    (S : Nat → Prop) : Prop where
  causal : ∀ n, g n ≤ base+4*hits (P.R w) (n+1)
  expanded : ∃ loc, Expands loc ∧ ∀ n, S n → ∃ t, P.D w t=true ∧ loc t=n

def Slow (r : Rate) (base : Nat) (g : Nat → Nat) (S : Nat → Prop) :=
  (∀ n, g n≤base+r.h n) ∧
    ∀ a N k, (size (Window a N S)).has k → k≤max 1 (r.h N)

theorem slow {r : Rate} {W : Worker} {w : Bits} {base : Nat} {g : Nat → Nat}
    {S : Nat → Prop} (h : Timed (W.run r.schedule) w base g S) :
    Slow r base g S := by
  constructor
  · intro n
    have ht : Located r id (fun t => (W.run r.schedule).R w t=true) := by
      intro t ht
      obtain ⟨i,hi,_⟩ := (r.schedule.tick_iff _ _ _ _).mp ht
      exact ⟨_,hi⟩
    have he := ht.early (fun h => h) n (packing_mono
      (fun _ e => ⟨Nat.le_of_lt_succ e.1,e.2⟩) (Hits.lower ((W.run r.schedule).R w) (n+1)))
    have := h.causal n
    omega
  · intro a N k hk
    obtain ⟨loc,hl,hd⟩ := h.expanded
    have ht : Located r loc S := by
      intro n hn
      obtain ⟨t,ht,h0⟩ := hd n hn
      obtain ⟨i,hi,_⟩ := (r.schedule.tick_iff _ _ _ _).mp ht
      exact ⟨_,(congrArg loc hi).trans h0⟩
    have := ht.interval hl a N hk
    omega

def TimedSupports (L : Line) :=
  ∀ (P : Pulse) (M : Binary.Program), Pulse.realizes M P →
  ∃ a, ∀ w, let i := code a (rankBits w)
            Events L.a (L.s i) (L.G i) L.reference (P.stats w) ∧
            Timed P w L.a.floor (L.G i) (diff L.reference (Loss (L.G i)) (L.a.T (L.s i)))

theorem TimedSupports.outputs {L : Line} (h : TimedSupports L) : Supports L := by
  intro P M hm
  obtain ⟨a,ha⟩ := h P M hm
  exact ⟨a,fun w => (ha w).1⟩

/-- Exact profiles with any prescribed computable slow rate. The
numerical Events contract alone would omit the two causality facts. -/
theorem slow_line {L : Line} (h : TimedSupports L) (r : Rate)
    {A : Bits → Prop} {u v : Profile} (e : Prescribable A u v) :
    ∃ a, L.Exact (code a) A u v ∧ ∀ w,
      let g := SG (L.family (code a)) w
      Slow r L.a.floor g (diff L.reference (Loss g) (L.cutoffAt (code a) w)) := by
  obtain ⟨W,hW⟩ := waiting e
  obtain ⟨M,hm⟩ := (W.run r.schedule).table
  obtain ⟨a,ha⟩ := h _ M hm
  have eq := hW r.schedule
  exact ⟨a,⟨fun w => (ha w).1.sg.trans (eq w).1,fun w => (eq w).2.1 ▸ (ha w).1.height,
    fun w => (ha w).1.losses.trans (eq w).2.2⟩,fun w => slow (ha w).2⟩

end Moving.Serial
