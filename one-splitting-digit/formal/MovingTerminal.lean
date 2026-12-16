import MovingEvents

/-!
Longest-chain and terminal-mex calculations for Appendix B.4.
The local contact ledger is an explicit hypothesis, not a formalization of
the full board. All capacities, ranks and mex claims below are all-time.
-/
namespace Moving.Terminal
open StopOctal
variable {s t y n j k a : Nat} {E : Nat → Prop}

/-- Clocks strictly far enough before t for all four donors to be legal. -/
def eligible (s : Nat) (E : Nat → Prop) (t : Nat) := fun y => E y ∧ y+s<t

private theorem bounded (s : Nat) (E : Nat → Prop) (t : Nat) :
    (packing s (eligible s E t)).finite :=
  (packing_finite _ _).mpr ⟨t,fun _ h hx => by have := hx.2; omega⟩

noncomputable def capacity (s : Nat) (E : Nat → Prop) (t : Nat) :=
  Classical.choose (Count.attained (bounded s E t))

theorem capacity_spec (s : Nat) (E : Nat → Prop) (t j : Nat) :
    (packing s (eligible s E t)).has j ↔ j≤capacity s E t := by
  rw [Classical.choose_spec (Count.attained (bounded s E t))]
  exact Iff.rfl

noncomputable def rank (s : Nat) (E : Nat → Prop) (t : Nat) := 4+capacity s E t

/-- Append a final record to any already eligible packed prefix. -/
theorem append (h : j≤capacity s E t) (he : E t) :
    (packing s (fun y => E y ∧ y≤t)).has (j+1) := by
  obtain ⟨f,hf,hs⟩ := (capacity_spec _ _ _ _).mpr h
  refine ⟨fun i => if i<j then f i else t,?_,?_⟩
  · intro i hi
    dsimp only
    split
    · rename_i e
      exact ⟨(hf i e).1,by have := (hf i e).2;omega⟩
    · exact ⟨he,Nat.le_refl _⟩
  · intro i u hu hut
    simp only [ite_eq_left (show i<j by omega)]
    by_cases h0 : u<j
    · rw [ite_eq_left h0]
      exact hs i u hu h0
    · rw [ite_eq_right h0]
      exact (hf i (by omega)).2

private theorem last_of_path {E' : Nat → Prop} (h : (packing s E').has (j+1))
    (h' : ∀ n, E' n → E n) : ∃ y, E' y ∧ j≤capacity s E y := by
  obtain ⟨f,hf,hs⟩ := h
  refine ⟨f j,hf j (by omega),(capacity_spec _ _ _ _).mp ?_⟩
  exact ⟨f,fun i hi => ⟨h' _ (hf i (by omega)),hs i j hi (by omega)⟩,
    fun i k h1 h2 => hs i k h1 (by omega)⟩

theorem grows (h : eligible s E t y) : capacity s E y < capacity s E t := by
  apply (capacity_spec _ _ _ _).mp
  exact packing_mono (fun _ e => ⟨e.1,by have := h.2;have := e.2;omega⟩)
    (append (Nat.le_refl _) h.1)

theorem below : j<capacity s E t ↔ ∃ y, eligible s E t y ∧ capacity s E y=j := by
  constructor
  · induction t using Nat.strongRecOn with
    | ind t ih =>
      intro hj
      obtain ⟨y,hy,hj'⟩ := last_of_path ((capacity_spec _ _ _ _).mpr hj)
        (E:=E) (fun _ e => e.1)
      rcases Nat.eq_or_lt_of_le hj' with e|e
      · exact ⟨y,hy,e.symm⟩
      · obtain ⟨z,hz,he⟩ := ih y (by have := hy.2;omega) e
        exact ⟨z,⟨hz.1,by have := hy.2;have := hz.2;omega⟩,he⟩
  · rintro ⟨y,hy,rfl⟩
    exact grows hy

theorem spectrum :
    (packing s E).has (j+1) ↔ ∃ y, E y ∧ capacity s E y=j := by
  constructor
  · intro hj
    obtain ⟨y,hy,he⟩ := last_of_path hj (fun _ e => e)
    rcases Nat.eq_or_lt_of_le he with e|e
    · exact ⟨y,hy,e.symm⟩
    · obtain ⟨z,hz,hq⟩ := below.mp e
      exact ⟨z,hz.1,hq⟩
  · rintro ⟨y,hy,rfl⟩
    exact packing_mono (fun _ e => e.1) (append (Nat.le_refl _) hy)


/-- In site w r u, r=false is S and r=true is R; u indicates
the upper of the two adjacent labels. -/
structure Layout where
  C : Nat
  d : Nat
  base : Bool → Bool → Nat
  wide : 2≤C
  order : base false false < base true false ∧ base true false < base false true ∧
          base false true < base true true
  span : base true true < base false false+d
  room : base true true+d < base false false+C

namespace Layout
variable (l : Layout)
def site (s w : Nat) (r u : Bool) := l.base r u + (w-10*s)*l.C

theorem bounds (r u : Bool) :
    l.base false false ≤ l.base r u ∧ l.base r u ≤ l.base true true := by
  have := l.order
  cases r <;> cases u <;> omega

theorem present (hy : 27*s≤y) (ht : 27*s≤t) (r u q v : Bool) :
    l.site s y q v + l.d + s*l.C < l.site s t r u ↔ y+s<t := by
  have hq := l.bounds q v
  have hr := l.bounds r u
  have hd := l.span
  have hc := l.room
  unfold site
  constructor
  · intro h
    apply Nat.lt_of_not_ge
    intro h0
    have e := Nat.mul_le_mul_right l.C (show t-10*s≤y-10*s+s by omega)
    rw [Nat.add_mul] at e
    omega
  · intro h
    have e := Nat.mul_le_mul_right l.C (show y-10*s+s+1≤t-10*s by omega)
    rw [Nat.add_mul,Nat.add_mul,Nat.one_mul] at e
    omega

theorem past (ht : 27*s≤t) (r u : Bool) : t≤l.site s t r u := by
  have e := Nat.mul_le_mul_left (t-10*s) l.wide
  unfold site
  omega
end Layout

variable {l : Layout} {R : Rules}

def val (l : Layout) (s : Nat) (R : Rules) (t : Nat) (r u : Bool) :=
  game R (l.site s t r u)

/-- Explicit local assumptions: the ledger of options at the four
terminal sites, with the *actual* SG values of all earlier donors,
and the bound outside these sites. -/
structure Ledger (l : Layout) (s : Nat) (E : Nat → Prop) (R : Rules) : Prop where
  start : ∀ w, E w → 27*s≤w
  first : E (27*s)
  outside : ∀ n, 14<game R n → ∃ w r u, E w ∧ n=l.site s w r u
  contacts : ∀ w, E w → ∀ r u z,
    MoveValue R (game R) (l.site s w r u) z ↔
       z<16 ∨ (u=true ∧ z=val l s R w (!r) false) ∨
       ∃ y q v, E y ∧ l.site s y q v+l.d+s*l.C < l.site s w r u ∧
           z=(val l s R y q v ^^^ if q=r then 1 else 2)

def offset (v : Bool) := if v then 1 else 0
def word (a : Nat) (v : Bool) := 4*a+offset v

theorem block_bit {d : Nat} (v : Bool) (hd : d<4) :
    (word a v ^^^ d) = 4*a+(offset v ^^^ d) := by
  have ho : offset v < 4 := by unfold offset; split <;> omega
  have h1 := Nat.xor_div_two_pow (a:=word a v) (b:=d) (n:=2)
  have h2 := Nat.xor_mod_two_pow (a:=word a v) (b:=d) (n:=2)
  rw [show 2^2=4 by decide,show word a v/4=a by unfold word;omega,
    show d/4=0 by omega,Nat.xor_zero] at h1
  rw [show 2^2=4 by decide,show word a v%4=offset v by unfold word;omega,
    show d%4=d by omega] at h2
  omega

theorem block (a : Nat) (r : Bool) (z : Nat) :
    (∃ q v : Bool, z=(word a v ^^^ if q=r then 1 else 2)) ↔
    4*a≤z ∧ z<4*a+4 := by
  constructor
  · rintro ⟨q,v,rfl⟩
    rw [block_bit v (by split <;> omega)]
    have h : (offset v ^^^ if q=r then 1 else 2)<4 := by
      cases v <;> cases q <;> cases r <;> decide
    omega
  · intro h
    rcases (show z=4*a ∨ z=4*a+1 ∨ z=4*a+2 ∨ z=4*a+3 by omega) with h|h|h|h
    · exact ⟨r,true,by rw [block_bit _ (by split <;> omega),ite_eq_left rfl];exact h.trans (by simp [offset])⟩
    · exact ⟨r,false,by rw [block_bit _ (by split <;> omega),ite_eq_left rfl];exact h⟩
    · exact ⟨!r,false,by rw [block_bit _ (by split <;> omega),ite_eq_right (by cases r <;> decide)];exact h⟩
    · exact ⟨!r,true,by rw [block_bit _ (by split <;> omega),ite_eq_right (by cases r <;> decide)];exact h⟩


private theorem bands (h : Ledger l s E R) (hE : E t) (r u : Bool) (z : Nat)
    (ih : ∀ y, y<t → E y → ∀ q v, val l s R y q v=word (rank s E y) v) :
    (∃ y q v, E y ∧ l.site s y q v+l.d+s*l.C < l.site s t r u ∧
           z=(val l s R y q v ^^^ if q=r then 1 else 2)) ↔
    16≤z ∧ z<4*rank s E t := by
  constructor
  · rintro ⟨y,q,v,hy,hd,hz⟩
    have he : eligible s E t y :=
      ⟨hy,(l.present (h.start y hy) (h.start t hE) _ _ _ _).mp hd⟩
    rw [ih y (by have := he.2;omega) hy q v] at hz
    have hb := (block (rank s E y) r z).mp ⟨q,v,hz⟩
    have hu := grows he
    unfold rank at *
    omega
  · intro hz
    unfold rank at hz
    have he : z/4-4<capacity s E t := by omega
    obtain ⟨y,hy,hc⟩ := below.mp he
    obtain ⟨q,v,hv⟩ := (block (rank s E y) r z).mpr (by unfold rank;omega)
    refine ⟨y,q,v,hy.1,(l.present (h.start y hy.1) (h.start t hE) _ _ _ _).mpr hy.2,?_⟩
    rw [ih y (by have := hy.2;omega) hy.1 q v]
    exact hv

theorem labels (h : Ledger l s E R) (hE : E t) (r u : Bool) :
    val l s R t r u = word (rank s E t) u := by
  induction t using Nat.strongRecOn generalizing r u with
  | ind t ih =>
    have form (r u : Bool) (z : Nat) :
        MoveValue R (game R) (l.site s t r u) z ↔
        z<4*rank s E t ∨ (u=true ∧ z=val l s R t (!r) false) := by
      rw [h.contacts t hE,bands h hE r u z ih]
      have : 4≤rank s E t := by unfold rank;omega
      constructor
      · rintro (h₁|h₂|h₃)
        · exact .inl (by omega)
        · exact .inr h₂
        · exact .inl h₃.2
      · rintro (h₁|h₂)
        · by_cases hz : z<16
          · exact .inl hz
          · exact .inr (.inr ⟨by omega,h₁⟩)
        · exact .inr (.inl h₂)
    have lo (r : Bool) : val l s R t r false = 4*rank s E t := by
      apply (game_spec R _).unique
      constructor
      · rw [form]
        simp
      · exact fun z hz => (form _ _ _).mpr (.inl hz)
    cases u with
    | false => exact lo _
    | true =>
      change game R (l.site s t r true)=4*rank s E t+1
      apply (game_spec R _).unique
      constructor
      · rw [form,lo]
        simp
      · intro z hz
        rw [form,lo]
        exact (Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hz)).imp_right fun he => ⟨rfl,he⟩

theorem attained (h : Ledger l s E R) (hp : (packing s E).has (j+1)) (u : Bool) :
    ∃ n, game R n=word (4+j) u := by
  obtain ⟨t,ht,he⟩ := spectrum.mp hp
  exact ⟨l.site s t false u,by rw [←he];exact labels h ht _ u⟩

theorem height (h : Ledger l s E R) (k : Nat) :
    (Count.sup (game R)).has k ↔
    ∃ j, (packing s E).has j ∧ k≤13+4*j := by
  have low : (packing s E).has 1 :=
    packing_mono (fun _ a => a.1) (append (Nat.zero_le _) h.first)
  constructor
  · rintro ⟨n,hn⟩
    by_cases ht : 14<game R n
    · obtain ⟨w,r,u,hw,rfl⟩ := h.outside _ ht
      have hp := spectrum (s:=s) (E:=E) (j:=capacity s E w)
      refine ⟨_,hp.mpr ⟨w,hw,rfl⟩,?_⟩
      change k≤val l s R w r u at hn
      rw [labels h hw] at hn
      unfold word rank offset at hn
      split at hn <;> omega
    · exact ⟨1,low,by omega⟩
  · rintro ⟨j,hj,hk⟩
    cases j with
    | zero =>
      obtain ⟨n,hn⟩ := attained (j:=0) h low true
      exact ⟨n,by rw [hn]; change k≤17;omega⟩
    | succ j =>
      obtain ⟨n,hn⟩ := attained (j:=j) h hj true
      exact ⟨n,by rw [hn]; change k≤4*(4+j)+1;omega⟩

theorem unbounded (h : Ledger l s E R) (e : ¬(size E).finite) : Consecutive (game R) := by
  have hu : ¬(packing s E).finite :=
    fun h => e ((packing_finite 0 E).mpr ((packing_finite _ _).mp h))
  intro q hq
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hq
  exact ⟨attained h (Count.has_all hu (j+1)) false,attained h (Count.has_all hu (j+1)) true⟩


/-- Match the more general abstract interface allowing an empty record
track as well. In the delayed-NOR construction the disjunct k≤14 is redundant. -/
theorem compiled_height (h : Ledger l s E R) (k : Nat) :
    (Count.sup (game R)).has k ↔ k≤14 ∨
        ∃ j, (packing s E).has j ∧ k≤13+4*j := by
  rw [height h]
  refine ⟨Or.inr,?_⟩
  rintro (hk|he)
  · exact ⟨1,packing_mono (fun _ e => e.1) (append (Nat.zero_le _) h.first),by omega⟩
  · exact he

private theorem gain {f : Nat → Nat} {m : Nat}
    (h : Spaced s m f) (j : Nat) (hj : j<m) : f 0+j*(s+1)≤f j := by
  induction j with
  | zero => simp
  | succ j ih =>
    have := ih (by omega)
    have := h j (j+1) (by omega) hj
    rw [Nat.succ_mul]
    omega

theorem truncate {W : Nat} (h : Ledger l s E R)
    (early : ∀ i, E i → i<W → i<27*s+9*(s+1))
    (hp : (packing s (fun i => E i ∧ i≤n)).has j) :
    (size (fun i => W≤i ∧ i≤n ∧ E i)).has (j-9) := by
  obtain ⟨f,hf,hs⟩ := hp
  refine ⟨fun i => f (9+i),?_,?_⟩
  · intro i hi
    have he := hf (9+i) (by omega)
    refine ⟨?_,he.2,he.1⟩
    apply Nat.le_of_not_lt
    intro h0
    have h1 := early (f (9+i)) he.1 h0
    have h2 := gain hs (9+i) (by omega)
    have h3 := h.start _ (hf 0 (by omega)).1
    rw [Nat.add_mul] at h2
    omega
  · intro a b hab hb
    have := hs (9+a) (9+b) (by omega) (by omega)
    dsimp only
    omega

theorem causal {W : Nat} (h : Ledger l s E R)
    (early : ∀ i, E i → i<W → i<27*s+9*(s+1)) (n : Nat) :
    ∃ j, (size (fun i => W≤i ∧ i≤n ∧ E i)).has j ∧ game R n≤49+4*j := by
  by_cases h0 : 14<game R n
  · obtain ⟨t,r,u,ht,hn⟩ := h.outside _ h0
    have hl : t≤n := hn ▸ l.past (h.start t ht) r u
    have hx : (packing s (fun i => E i ∧ i≤n)).has (capacity s E t+1) :=
      packing_mono (fun _ e => ⟨e.1,Nat.le_trans e.2 hl⟩) (append (Nat.le_refl _) ht)
    refine ⟨_,truncate h early hx,?_⟩
    rw [hn]
    change val l s R t r u≤_
    rw [labels h ht]
    unfold rank word offset
    split <;> omega
  · exact ⟨0,Count.zero _,by omega⟩

theorem causal_at {W β : Nat} (h : Ledger l s E R) (hs : 32*β<s)
    (early : ∀ i, E i → i<W → i<27*s+8*(s+β)) (n : Nat) :
    ∃ j, (size (fun i => W≤i ∧ i≤n ∧ E i)).has j ∧ game R n≤49+4*j :=
  causal h (fun i hi he => by have := early i hi he;omega) n


end Moving.Terminal
