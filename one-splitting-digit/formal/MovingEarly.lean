import MovingCounts

/-!
Early guard for the two-clock construction.
We work with the actual delayed NOR and sumset equations for the added
gate and the Q family. A separate reset input covering [34L,W) and
spacing of the genuine records are explicit assumptions on the interface.
-/
namespace Moving.Early

abbrev Sig := Nat → Prop
def interval (a b : Nat) : Sig := fun n => a ≤ n ∧ n ≤ b
def both (X Y : Sig) : Sig := fun n => ∃ i j, X i ∧ Y j ∧ n = i+j
def wire (d : Nat) (X : Sig) : Sig := fun n => ∃ i, X i ∧ n=i+d
def mix (d : Nat) (X Y : Sig) := wire d (both X Y)
def neg (A d : Nat) (X : Sig) : Sig := fun n => A≤n ∧ ¬wire d X n
def always (A : Nat) : Sig := fun n => A≤n
def base (A L : Nat) := neg A L (always A)
def extra (A L : Nat) := neg A (L+1) (both (always A) (always A))

/-- Q₁ is the base strip; the remaining terms use the two negations. -/
def Q (A L : Nat) : Nat → Sig
  | 0 => fun _ => False
  | 1 => base A L
  | i+2 => neg A L (neg A L (both (Q A L (i+1)) (base A L)))

def aux (A L i : Nat) := mix L (extra A L) (Q A L i)
def blocked (A L : Nat) : Sig :=
  fun n => wire L (extra A L) n ∨ aux A L 5 n
def guarded (A L : Nat) (P : Sig) : Sig := fun n => P n ∧ ¬blocked A L n

private theorem mix_iff {x d : Nat} {X Y : Sig} :
    mix d X Y x ↔ ∃ i j, X i ∧ Y j ∧ x=i+j+d := by
  constructor
  · rintro ⟨_,⟨i,j,hx,hy,rfl⟩,rfl⟩
    exact ⟨i,j,hx,hy,rfl⟩
  · rintro ⟨i,j,hx,hy,rfl⟩
    exact ⟨i+j,⟨i,j,hx,hy,rfl⟩,rfl⟩

private theorem sum_interval {a b c d : Nat} (hab : a≤b) (hcd : c≤d) (lag : Nat) :
    mix lag (interval a b) (interval c d) = interval (a+c+lag) (b+d+lag) := by
  apply funext
  intro n
  apply propext
  rw [mix_iff]
  unfold interval
  constructor
  · rintro ⟨i,j,⟨h1,h2⟩,⟨h3,h4⟩,h5⟩
    omega
  · intro he
    exact ⟨max a (n-lag-d), n-lag-max a (n-lag-d),by omega,by omega,by omega⟩

theorem extra_eq (A L : Nat) : extra A L = interval A (2*A+L) := by
  apply funext
  intro n
  apply propext
  constructor
  · rintro ⟨ha,hn⟩
    refine ⟨ha,?_⟩
    exact Nat.le_of_not_lt (fun h => hn ⟨n-(L+1),⟨A,n-(L+1)-A,
      Nat.le_refl _,by change A ≤ _; omega,by omega⟩,by omega⟩)
  · rintro ⟨ha,hn⟩
    refine ⟨ha,?_⟩
    rintro ⟨_,⟨i,j,hi,hj,rfl⟩,rfl⟩
    unfold always at hi hj
    omega

theorem base_eq {A L : Nat} (hl : 0<L) : base A L = interval A (A+L-1) := by
  apply funext
  intro n
  apply propext
  constructor
  · rintro ⟨ha,hn⟩
    refine ⟨ha,?_⟩
    exact Nat.le_of_not_lt (fun h => hn ⟨n-L,by change A ≤ _; omega, by omega⟩)
  · rintro ⟨ha,hn⟩
    refine ⟨ha,?_⟩
    rintro ⟨i,hi,rfl⟩
    unfold always at hi
    omega

private theorem qstep (A L i n : Nat) :
    Q A L (i+2) n ↔ base A L n ∨ mix (2*L) (Q A L (i+1)) (base A L) n := by
  rw [Q,mix_iff]
  constructor
  · rintro ⟨hn,he⟩
    by_cases h : n<A+L
    · left
      refine ⟨hn,?_⟩
      rintro ⟨u,hu,rfl⟩
      unfold always at hu
      omega
    · right
      have hw : wire L (both (Q A L (i+1)) (base A L)) (n-L) :=
        Classical.byContradiction (fun hw => he ⟨n-L,⟨by omega,hw⟩,by omega⟩)
      obtain ⟨_,⟨u,v,hu,hv,rfl⟩,eq⟩ := hw
      exact ⟨u,v,hu,hv,by omega⟩
  · rintro (h|⟨u,v,hu,hv,rfl⟩)
    · exact ⟨h.1,fun ⟨t,ht,eq⟩ => h.2 ⟨t,ht.1,eq⟩⟩
    · have h := hv.1
      refine ⟨by omega,?_⟩
      rintro ⟨t,ht,eq⟩
      exact ht.2 ⟨u+v,⟨u,v,hu,hv,rfl⟩,by omega⟩

private theorem aux_step (A L i n : Nat) :
    aux A L (i+2) n ↔ aux A L 1 n ∨ mix (2*L) (aux A L (i+1)) (base A L) n := by
  unfold aux
  rw [mix_iff,mix_iff,mix_iff]
  constructor
  · rintro ⟨x,y,hx,hy,rfl⟩
    rcases (qstep _ _ _ _).mp hy with hv|he
    · exact Or.inl ⟨x,y,hx,hv,rfl⟩
    · obtain ⟨a,b,ha,hb,rfl⟩ := mix_iff.mp he
      exact Or.inr ⟨x+a+L,b,mix_iff.mpr ⟨x,a,hx,ha,rfl⟩,hb,by omega⟩
  · rintro (⟨x,y,hx,hy,rfl⟩|⟨u,v,hu,hv,rfl⟩)
    · exact ⟨x,y,hx,(qstep _ _ _ _).mpr (Or.inl hy),rfl⟩
    · obtain ⟨x,a,hx,ha,rfl⟩ := mix_iff.mp hu
      refine ⟨x,a+v+2*L,hx,(qstep _ _ _ _).mpr ?_, by omega⟩
      exact Or.inr (mix_iff.mpr ⟨a,v,ha,hv,rfl⟩)

private theorem first_aux {A L : Nat} (hl : 0<L) :
    aux A L 1 = interval (2*A+L) (3*A+3*L-1) := by
  unfold aux
  rw [extra_eq,Q,base_eq hl,sum_interval (by omega) (by omega)]
  rw [show A+A+L = 2*A+L by omega, show 2*A+L+(A+L-1)+L=3*A+3*L-1 by omega]

/-- The sum wire for Q_(i+1) is a single interval: no list of
per-strip exceptions or mask-depth induction is needed. -/
theorem aux_eq {A L : Nat} (hl : 0<L) (i : Nat) :
    aux A L (i+1) = interval (2*A+L) (3*A+3*L-1+i*(A+3*L-1)) := by
  induction i with
  | zero =>
    rw [Nat.zero_mul,Nat.add_zero]
    exact first_aux hl
  | succ i ih =>
    apply funext
    intro n
    apply propext
    rw [aux_step,first_aux hl,ih,base_eq hl,sum_interval (by omega) (by omega), Nat.succ_mul i (A+3*L-1)]
    unfold interval
    omega

theorem blocked_eq {A L : Nat} (hl : 0<L) :
    blocked A L = interval (A+L) (7*A+15*L-5) := by
  apply funext
  intro n
  apply propext
  unfold blocked
  rw [aux_eq hl 4,extra_eq]
  unfold interval wire
  constructor
  · rintro (⟨x,⟨ha,hb⟩,rfl⟩|⟨ha,hb⟩) <;> omega
  · intro he
    by_cases h : n<2*A+L
    · exact Or.inl ⟨n-L,by omega, by omega⟩
    · exact Or.inr (by omega)

theorem block_bounds {s β A L : Nat} (ha : A = 27*s) (hl : L = 8*(s+β))
    (hb : 1<β) (hs : 8*β<s) :
    34*L ≤ 7*A+15*L-5 ∧ 7*A+15*L-5 < 39*L ∧ 8*(s+1)<L ∧ L≤9*(s+1) := by
  omega

theorem forced {A L : Nat} {X : Sig} (hx : ∀ n, X n → A≤n) (n : Nat)
    (hn : n<A+L) : neg A L X n ↔ A≤n := by
  constructor
  · exact And.left
  · intro e
    refine ⟨e,?_⟩
    rintro ⟨m,hm,rfl⟩
    have := hx _ hm
    omega

theorem before {s β A L W : Nat} {P : Sig}
    (ha : A = 27*s) (hl : L = 8*(s+β)) (hb : 1<β) (hs : 8*β<s)
    (hstart : ∀ n, n<A+L → (P n ↔ A≤n))
    (hreset : ∀ n, 34*L≤n → n<W → ¬P n) (n : Nat) (hn : n<W) :
    guarded A L P n ↔ A≤n ∧ n<A+L := by
  have hg := block_bounds ha hl hb hs
  unfold guarded
  rw [blocked_eq (by omega)]
  unfold interval
  by_cases h : n<A+L
  · rw [hstart n h]
    omega
  · constructor
    · rintro ⟨hp,hnn⟩
      exact False.elim (hreset n (by omega) hn hp)
    · intro he
      exact False.elim (h he.2)

theorem after {s β A L W : Nat} {P : Sig}
    (ha : A = 27*s) (hl : L = 8*(s+β)) (hb : 1<β) (hs : 8*β<s)
    (hw : 39*L≤W) (n : Nat) (hn : W≤n) :
    guarded A L P n ↔ P n := by
  have hg := block_bounds ha hl hb hs
  unfold guarded
  rw [blocked_eq (by omega)]
  unfold interval
  exact ⟨And.left,fun h => ⟨h,by omega⟩⟩

private theorem growth {s k : Nat} {f : Nat → Nat} (hs : Spaced s k f)
    (i : Nat) (hi : i<k) : f 0 + i*(s+1) ≤ f i := by
  induction i with
  | zero => simp
  | succ i ih =>
    have e := hs i (i+1) (by omega) hi
    have := ih (by omega)
    rw [Nat.succ_mul]
    omega

private theorem step_bound {s i : Nat} (hi : i<9) :
    i*(s+1) ≤ 8*(s+1) :=
  Nat.mul_le_mul_right (s+1) (show i≤8 by omega)

private theorem step_spaced {s i j : Nat} (hij : i<j) :
    i*(s+1)+s < j*(s+1) := by
  have h := Nat.mul_le_mul_right (s+1) (show i+1≤j by omega)
  rw [Nat.add_mul, Nat.one_mul] at h
  omega

/-- No delayed NOR with the prescribed minimum delay can contribute
fewer than nine points to its startup packing, even with zero inputs. -/
theorem forced_nine {s β A L : Nat} {X : Sig}
    (hl : L = 8*(s+β)) (hb : 1<β) (hx : ∀ n, X n → A≤n) :
    (packing s (neg A L X)).has 9 := by
  refine ⟨fun i => A+i*(s+1),?_,?_⟩
  · intro i hi
    have := step_bound (s:=s) hi
    dsimp only
    exact (forced hx _ (by omega)).mpr (by omega)
  · intro i j hij _
    have := step_spaced (s:=s) hij
    dsimp only
    omega

/-- Concatenating the initial nine-point chain and an arbitrary
finite subsample of the separated tail. Count semantics include infinity. -/
theorem pack_nine {s A L W : Nat} {P : Sig}
    (hl : 8*(s+1)<L) (hu : L≤9*(s+1)) (hw : A+L+s≤W)
    (he : ∀ n, n<W → (P n ↔ A≤n ∧ n<A+L))
    (ht : ∀ i j, Tail W P i → Tail W P j → i<j → i+s<j) :
    packing s P = Count.add 9 (size (Tail W P)) := by
  apply Count.ext
  intro k
  change (packing s P).has k ↔ (size (Tail W P)).has (k-9)
  constructor
  · rintro ⟨f,hf,hg⟩
    refine ⟨fun i => f (i+9),?_,?_⟩
    · intro i hi
      have h9 : 9<k := by omega
      have p0 := hf 0 (by omega)
      have e : A ≤ f 0 := by
        by_cases a : f 0<W
        · exact ((he _ a).mp p0).1
        · omega
      have g := growth hg 9 h9
      have a9 : W ≤ f 9 := by
        by_cases a : f 9<W
        · have := ((he _ a).mp (hf 9 h9)).2
          omega
        · omega
      refine ⟨?_,hf (i+9) (by omega)⟩
      dsimp only
      by_cases iz : i=0
      · rw [iz]
        exact a9
      · have := hg 9 (i+9) (by omega) (by omega)
        omega
    · intro i j hij hj
      have := hg (i+9) (j+9) (by omega) (by omega)
      dsimp only
      omega
  · rintro ⟨f,hf,hg⟩
    refine ⟨fun i => if i<9 then A+i*(s+1) else f (i-9),?_,?_⟩
    · intro i hi
      dsimp only
      split
      · rename_i h
        have := step_bound (s:=s) h
        exact (he _ (by omega)).mpr ⟨by omega,by omega⟩
      · exact (hf _ (by omega)).2
    · intro i j hij hj
      dsimp only
      by_cases hj9 : j<9
      · rw [ite_eq_left (show i<9 by omega),ite_eq_left hj9]
        have := step_spaced (s:=s) hij
        omega
      rw [ite_eq_right hj9]
      by_cases hi9 : i<9
      · rw [ite_eq_left hi9]
        have := (hf (j-9) (by omega)).1
        have := step_bound (s:=s) hi9
        omega
      · rw [ite_eq_right hi9]
        have h := hg (i-9) (j-9) (by omega) (by omega)
        exact ht _ _ (hf _ (by omega)) (hf _ (by omega)) (by omega)

theorem startup_packing {s β A L W : Nat} {P : Sig}
    (ha : A=27*s) (hl : L=8*(s+β)) (hb : 1<β) (hs : 8*β<s)
    (hw : 39*L≤W)
    (hstart : ∀ n, n<A+L → (P n ↔ A≤n))
    (hreset : ∀ n, 34*L≤n → n<W → ¬P n)
    (ht : ∀ i j, Tail W P i → Tail W P j → i<j → i+s<j) :
    packing s (guarded A L P) = Count.add 9 (size (Tail W P)) := by
  have h := block_bounds ha hl hb hs
  have he : Tail W (guarded A L P) = Tail W P := by
    apply funext
    intro n
    apply propext
    exact ⟨fun ⟨hn,p⟩ => ⟨hn,p.1⟩,
      fun ⟨hn,p⟩ => ⟨hn,(after ha hl hb hs hw _ hn).mpr p⟩⟩
  rw [pack_nine h.2.2.1 h.2.2.2 (show A+L+s≤W by omega)
    (before ha hl hb hs hstart hreset) (by rw [he];exact ht),he]

end Moving.Early
