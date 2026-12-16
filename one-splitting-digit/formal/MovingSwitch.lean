import MovingLift

/-!
Appendix B.3. From a ledger of *local option supports* at X,Y,U,T,K,B
derive the delayed Boolean recurrence and its inverse on the primary taps.
The isolation of the listed contacts, the low donor supplies, twins, etc.,
are board hypotheses, not discharged by this file. A source is a primary
or a primary-auxiliary sum; self-sums are allowed.
-/
namespace Moving.Switch
open StopOctal Moving.Early

variable {R : Rules} {s β δ n z a b w : Nat} {ι : Type}

/-- Local mex support: isolated low vacancy c and candidate higher
vacancy h. The high vacancy matters only when the low one gets filled. -/
structure Port (R : Rules) (n c h : Nat) (P : Prop) : Prop where
  up : c<h
  below : ∀ z, z<c → MoveValue R (game R) n z
  atLow : MoveValue R (game R) n c ↔ P
  inside : P → ∀z, c<z → z<h → MoveValue R (game R) n z
  out : P → ¬MoveValue R (game R) n h

variable {c h : Nat} {P : Prop}

theorem Port.off (e : Port R n c h P) (hp : ¬P) : game R n=c :=
  (game_spec R n).unique ⟨fun hz => hp (e.atLow.mp hz),e.below⟩

theorem Port.on (e : Port R n c h P) (hp : P) : game R n=h := by
  apply (game_spec R n).unique
  refine ⟨e.out hp,?_⟩
  intro z hz
  rcases Nat.lt_trichotomy z c with h₀|h₀|h₀
  · exact e.below z h₀
  · exact h₀.symm ▸ e.atLow.mpr hp
  · exact e.inside hp z h₀ hz

theorem Port.active (e : Port R n c h P) : game R n=h ↔ P :=
  ⟨fun he => Classical.byContradiction fun hp =>
    Nat.ne_of_lt e.up ((e.off hp).symm.trans he),e.on⟩

theorem Port.quiet (e : Port R n c h P) : game R n=c ↔ ¬P :=
  ⟨fun he hp => Nat.ne_of_lt e.up (he.symm.trans (e.on hp)),e.off⟩

inductive Source (ι : Type) where
  | one (i : ι)
  | sum (i j : ι)
abbrev Program (ι : Type) := ι → List (Source ι × Nat)

structure Places (ι : Type) where
  C : Nat
  Y : Bool → ι → Nat
  X : Bool → ι → Nat
  U : Bool → ι → Nat
  T : Bool → ι → Nat
  K : ι → ι → Nat
  B : ι → ι → Nat


namespace Places
variable (p : Places ι)

def atRow (x a : Nat) := x+a*p.C

def source : Source ι → Nat
  | .one i => p.T false i
  | .sum i j => p.B i j

def direct (R : Rules) (s β : Nat) (N : Program ι) (i : ι) (a : Nat) :=
  ∃ src δ, (src,δ) ∈ N i ∧ ∃ t, 13*s≤t ∧ t+8*β+δ=a ∧
        game R (p.atRow (p.source src) t)=8

def meet (R : Rules) (s : Nat) (i j : ι) (k : Nat) :=
  ∃ u v, 13*s≤u ∧ 13*s≤v ∧ u+v+s=k ∧
    (game R (p.atRow (p.T false i) u) ^^^ game R (p.atRow (p.T true j) v))=3

def primary (R : Rules) (s : Nat) (i : ι) : Sig :=
  fun w => 27*s≤w ∧ game R (p.atRow (p.T false i) (w-14*s))=8

end Places

/-- At Y the X₁ wire only affects the twin, not this main.
The fixed split donors D,P₁ have values 9,6. -/
structure Ledger (p : Places ι) (R : Rules) (s β : Nat) (N : Program ι) : Prop where
  y : ∀ u i a, 5*s≤a →
      Port R (p.atRow (p.Y u i) a) 8 11 (p.direct R s β N i a)
  u : ∀ u i a, 5*s≤a →
      Port R (p.atRow (p.U u i) (a+4*s)) 1 8
        ((game R (p.atRow (p.Y u i) a) ^^^ 9)=1)
  x : ∀ u i a, 5*s≤a →
      Port R (p.atRow (p.X u i) (a+4*s)) 8 11
        (game R (p.atRow (p.U u i) (a+4*s))=8)
  t : ∀ u i a, 5*s≤a →
      Port R (p.atRow (p.T u i) (a+8*s)) 2 (if u then 11 else 8)
        ((game R (p.atRow (p.X u i) (a+4*s)) ^^^ 9)=2)
  k : ∀ i j a, Port R (p.atRow (p.K i j) a) 3 4 (p.meet R s i j a)
  b : ∀ i j a, Port R (p.atRow (p.B i j) (a+13*s)) 2 8
        ((game R (p.atRow (p.K i j) a) ^^^ 6)=2)

variable {p : Places ι} {N : Program ι} {i j : ι} {u : Bool}

theorem contacts (e : Ledger p R s β N) (h : 5*s≤a) (i : ι) (u : Bool) :
    let F := p.direct R s β N i a
    let y := game R (p.atRow (p.Y u i) a)
    let v := game R (p.atRow (p.U u i) (a+4*s))
    let x := game R (p.atRow (p.X u i) (a+4*s))
    let t := game R (p.atRow (p.T u i) (a+8*s))
    (F → y=11 ∧ v=1 ∧ x=8 ∧ t=2) ∧
    (¬F → y=8 ∧ v=8 ∧ x=11 ∧ t=(if u then 11 else 8)) := by
  constructor
  · intro he
    have hy := (e.y u i a h).on he
    have hv := (e.u u i a h).off (by rw [hy];decide)
    have hx := (e.x u i a h).off (by rw [hv];decide)
    exact ⟨hy,hv,hx,(e.t u i a h).off (by rw [hx];decide)⟩
  · intro he
    have hy := (e.y u i a h).off he
    have hv := (e.u u i a h).on (by rw [hy];decide)
    have hx := (e.x u i a h).on hv
    exact ⟨hy,hv,hx,(e.t u i a h).on (by rw [hx];decide)⟩


theorem boolean_gate (e : Ledger p R s β N) (h : 5*s≤a) (i : ι) :
    p.primary R s i (a+22*s) ↔ ¬p.direct R s β N i a := by
  unfold Places.primary
  rw [and_iff_right (by omega),show a+22*s-14*s=a+8*s by omega]
  have q := contacts e h i false
  refine ⟨fun x he => ?_,fun he => (q.2 he).2.2.2⟩
  have := (q.1 he).2.2.2
  omega

theorem doubled (e : Ledger p R s β N) (h : 13*s≤a) (i : ι) (u : Bool) :
    (p.primary R s i (a+14*s) →
      game R (p.atRow (p.T u i) a)=(if u then 11 else 8)) ∧
    (¬p.primary R s i (a+14*s) → game R (p.atRow (p.T u i) a)=2) := by
  let b := a-8*s
  have e1 : 5*s≤b := by unfold b;omega
  have eq : b+8*s=a := by unfold b;omega
  have e2 : a+14*s=b+22*s := by omega
  have q := contacts e e1 i u
  dsimp only at q
  rw [eq] at q
  rw [e2,boolean_gate e e1,Classical.not_not]
  exact ⟨fun he => (q.2 he).2.2.2,fun he => (q.1 he).2.2.2⟩

theorem pulse_xor (e : Ledger p R s β N) (h : 13*s≤a) (h' : 13*s≤b)
    (i j : ι) :
    (game R (p.atRow (p.T false i) a) ^^^ game R (p.atRow (p.T true j) b))=3 ↔
    p.primary R s i (a+14*s) ∧ p.primary R s j (b+14*s) := by
  have x := doubled e h i false
  have y := doubled e h' j true
  by_cases h1 : p.primary R s i (a+14*s)
  · by_cases h2 : p.primary R s j (b+14*s)
    · rw [x.1 h1,y.1 h2,and_iff_left h2]
      exact iff_of_true (by decide) h1
    · rw [x.1 h1,y.2 h2]
      exact iff_of_false (by decide) fun he => h2 he.2
  · by_cases h2 : p.primary R s j (b+14*s)
    · rw [x.2 h1,y.1 h2]
      exact iff_of_false (by decide) fun he => h1 he.1
    · rw [x.2 h1,y.2 h2]
      exact iff_of_false (by decide) fun he => h1 he.1

theorem sum_event (e : Ledger p R s β N) (i j : ι) (a : Nat) :
    p.meet R s i j a ↔ both (p.primary R s i) (p.primary R s j) (a+27*s) := by
  constructor
  · rintro ⟨x,y,hx,hy,he,hv⟩
    obtain ⟨hu,ht⟩ := (pulse_xor e hx hy i j).mp hv
    exact ⟨_,_,hu,ht,by omega⟩
  · rintro ⟨x,y,hx,hy,he⟩
    have e1 := hx.1
    have e2 := hy.1
    refine ⟨x-14*s,y-14*s,by omega,by omega,by omega,?_⟩
    rw [pulse_xor e (by omega) (by omega),Nat.sub_add_cancel (by omega),
      Nat.sub_add_cancel (by omega)]
    exact ⟨hx,hy⟩

theorem sum_output (e : Ledger p R s β N) (i j : ι) (a : Nat) :
    (both (p.primary R s i) (p.primary R s j) (a+27*s) →
      game R (p.atRow (p.B i j) (a+13*s))=8) ∧
    (¬both (p.primary R s i) (p.primary R s j) (a+27*s) →
      game R (p.atRow (p.B i j) (a+13*s))=2) := by
  rw [←sum_event e]
  constructor
  · exact fun h => (e.b i j a).on (by rw [(e.k i j a).on h];decide)
  · exact fun h => (e.b i j a).off (by rw [(e.k i j a).off h];decide)


def read (V : ι → Sig) : Source ι → Sig
  | .one i => V i
  | .sum i j => both (V i) (V j)

def fired (V : ι → Sig) (L : Nat) (N : Program ι) (i : ι) : Sig :=
  fun w => ∃ src δ, (src,δ)∈N i ∧ wire (L+δ) (read V src) w

theorem input_min (p : Places ι) (x : Source ι)
    (hx : read (p.primary R s) x w) : 27*s≤w := by
  cases x with
  | one _ => exact hx.1
  | sum _ _ =>
    obtain ⟨a,b,h1,h2,he⟩ := hx
    have h3 := h1.1
    have h4 := h2.1
    omega

theorem source_bit (e : Ledger p R s β N) (x : Source ι) (ha : 13*s≤a) :
    game R (p.atRow (p.source x) a)=8 ↔ read (p.primary R s) x (a+14*s) := by
  cases x with
  | one i =>
    change _ ↔ p.primary R s i (a+14*s)
    rw [Places.primary,and_iff_right (by omega),Nat.add_sub_cancel]
    exact Iff.rfl
  | sum i j =>
    have q := sum_output e i j (a-13*s)
    rw [Nat.sub_add_cancel ha,show a-13*s+27*s=a+14*s by omega] at q
    exact ⟨fun he => Classical.byContradiction fun hx => by
      have h1 := q.2 hx
      exact (by decide : (2:Nat)≠8) (h1.symm.trans he),q.1⟩

theorem delay (e : Ledger p R s β N) (i : ι) (a : Nat) :
    p.direct R s β N i a ↔
    fired (p.primary R s) (8*(s+β)) N i (a+22*s) := by
  constructor
  · rintro ⟨x,d,hx,t,ht,ht',hv⟩
    exact ⟨x,d,hx,t+14*s,(source_bit e x ht).mp hv,by omega⟩
  · rintro ⟨x,d,hx,w,hw,he⟩
    have hr := input_min p x hw
    refine ⟨x,d,hx,w-14*s,by omega,by omega,?_⟩
    rw [source_bit e _ (by omega),Nat.sub_add_cancel (by omega)]
    exact hw

def Solves (A L : Nat) (N : Program ι) (V : ι → Sig) :=
  ∀ i w, V i w ↔ A≤w ∧ ¬fired V L N i w

theorem realization (e : Ledger p R s β N) :
    Solves (27*s) (8*(s+β)) N (p.primary R s) := by
  intro i w
  by_cases h : 27*s≤w
  · have he := (boolean_gate e (a:=w-22*s) (by omega) i).trans
      (not_congr (delay e i _))
    rw [Nat.sub_add_cancel (by omega)] at he
    exact he.trans (and_iff_right h).symm
  · exact iff_of_false (fun hx => h hx.1) (fun hx => h hx.1)

private theorem earlier {V U : ι → Sig} (hw : a<w)
    (e : ∀ i t, t<w → (V i t ↔ U i t)) (x : Source ι) :
    read V x a ↔ read U x a := by
  cases x with
  | one i => exact e i a hw
  | sum i j =>
    constructor
    · rintro ⟨b,c,hb,hc,he⟩
      exact ⟨b,c,(e i b (by omega)).mp hb,(e j c (by omega)).mp hc,he⟩
    · rintro ⟨b,c,hb,hc,he⟩
      exact ⟨b,c,(e i b (by omega)).mpr hb,(e j c (by omega)).mpr hc,he⟩

theorem uniqueness {A L : Nat} (hl : 0<L) {V U : ι → Sig}
    (v : Solves A L N V) (u : Solves A L N U) : V=U := by
  funext i w
  apply propext
  induction w using Nat.strongRecOn generalizing i with
  | ind w ih =>
    rw [v i w,u i w]
    apply and_congr_right
    intro _
    apply not_congr
    have e (x : Source ι) (t : Nat) (ht : t<w) : read V x t ↔ read U x t :=
      earlier ht (fun j a ha => ih a ha j) x
    constructor
    · rintro ⟨x,d,hx,t,ht,he⟩
      exact ⟨x,d,hx,t,(e x t (by omega)).mp ht,he⟩
    · rintro ⟨x,d,hx,t,ht,he⟩
      exact ⟨x,d,hx,t,(e x t (by omega)).mpr ht,he⟩

theorem identifies (e : Ledger p R s β N) (hβ : 0<β) {V : ι → Sig}
    (v : Solves (27*s) (8*(s+β)) N V) : p.primary R s=V :=
  uniqueness (by omega) (realization e) v


/-- The exact primary word: the two alternatives, including the
inactive value 2, not merely an indicator formula. -/
theorem inverse (e : Ledger p R s β N) (hw : 27*s≤w) (i : ι) :
    let n := addr (p.T false i) (14*s) p.C w
    (p.primary R s i w → game R n=8) ∧
      (¬p.primary R s i w → game R n=2) := by
  have h := doubled e (a:=w-14*s) (by omega) i false
  rw [Nat.sub_add_cancel (by omega)] at h
  exact h

/-- The erasure donor at J₀ is 8. -/
theorem deletes (e : Ledger p R s β N) (ha : 5*s≤a) (i : ι) :
    (game R (p.atRow (p.Y false i) a) ^^^ 8)=0 ↔ p.primary R s i (a+22*s) := by
  rw [boolean_gate e ha]
  have q := contacts e ha i false
  constructor
  · intro hx he
    rw [(q.1 he).1] at hx
    exact (by decide : ((11:Nat) ^^^ 8)≠0) hx
  · intro he
    rw [(q.2 he).1]
    decide

theorem erasure_port (e : Ledger p R s β N) (ha : 5*s≤a) (i : ι) (Z : Nat)
    (hz : Port R (p.atRow Z (a+3*s)) 0 4
      ((game R (p.atRow (p.Y false i) a) ^^^ 8)=0)) :
    let n := addr Z (19*s) p.C (a+22*s)
    (game R n=4 ↔ p.primary R s i (a+22*s)) ∧
    (game R n=0 ↔ ¬p.primary R s i (a+22*s)) := by
  have h1 : addr Z (19*s) p.C (a+22*s) = p.atRow Z (a+3*s) := by
    unfold addr Places.atRow
    rw [show a+22*s-19*s=a+3*s by omega]
  dsimp only
  rw [h1,←deletes e ha i]
  exact ⟨hz.active,hz.quiet⟩

/-- A numbering of logical wires as coordinates; some may simply
be unused. This convention matches the padded list of gates. -/
def Displays (A : ι → Sig) (V : Signals) :=
  ∀ j, (∀ w, ¬V.gates w j) ∨ ∃ i, ∀ w, V.gates w j ↔ A i w

theorem reads {a : Parameters} {V : Signals} (e : Ledger p R s β N)
    (hc : p.C=a.C) (hβ : 0<β) {A : ι → Sig} (v : Solves (27*s) (8*(s+β)) N A)
    (hd : Displays A V) : Lift.Reads a s V (game R) := by
  rw [←identifies e hβ v] at hd
  intro j
  rcases hd j with h|⟨i,hi⟩
  · exact .inl (fun w _ => h w)
  · refine .inr ⟨p.T false i,?_⟩
    intro w hw
    rw [hi,Places.primary,and_iff_right hw,←hc]
    exact Iff.rfl


end Moving.Switch
