import MovingSwitch

/-!
A residue-wise decomposition using only actual switch marks and static
tails. Derive the B.5 painted-column hypothesis from the B.3 option ledger
and the absence, after the last record, of other varying marks.
-/
namespace Moving.Switch
open StopOctal Moving.Early Moving.Lift

variable {ι : Type} {V : Signals} {s β d C x r t : Nat} {R : Rules}
variable {p : Places ι} {N : Program ι} {X : Sig} {g : Nat → Nat}


private theorem lag_test (d : Nat) (h : Lift.Test V X) :
    Lift.Test V (fun n => X (n-d)) := by
  refine .change (.after d h) ⟨d,?_⟩
  intro n hn
  apply propext
  exact ⟨fun ⟨i,hi,e⟩ => by change X (n-d);rw [e,Nat.add_sub_cancel];exact hi,
    fun hi => ⟨n-d,hi,by omega⟩⟩

private theorem lag_paint (d : Nat) (h : Paint V g) :
    Paint V (fun n => g (n-d)) := by
  induction h with
  | constant a => exact .constant a
  | choose ht _ _ e f ih ih' =>
    exact .choose (lag_test d ht) ih ih' (fun _ h0 => e _ h0) (fun _ h0 => f _ h0)
  | change _ he ih =>
    obtain ⟨u,hU⟩ := he
    exact .change ih ⟨u+d,fun n hn => hU (n-d) (by omega)⟩

theorem residue (h : Paint V (column g C x)) :
    Paint V (column g C (x%C)) := by
  refine .change (lag_paint (x/C) h) ⟨x/C,?_⟩
  intro n hn
  dsimp only [column]
  congr 1
  have he : x%C+x/C*C=x := by rw [Nat.mul_comm (x/C)];exact Nat.mod_add_div x C
  rw [Nat.sub_mul]
  have := Nat.mul_le_mul_right C hn
  omega

private theorem twocolor {lo hi : Nat} (h : Lift.Test V X)
    (e : ∀ n, t≤n → (X n → g n=hi) ∧ (¬X n → g n=lo)) :
    Paint V g := by
  classical
  let f (n : Nat) := if X n then hi else lo
  have hf : Paint V f := .choose h (.constant hi) (.constant lo)
    (fun _ h₀ => ite_eq_left h₀) (fun _ h₀ => ite_eq_right h₀)
  refine .change hf ⟨t,?_⟩
  intro n hn
  unfold f
  split
  · exact ((e n hn).1 (by assumption)).symm
  · exact ((e n hn).2 (by assumption)).symm

def Taps (V : Signals) (A : ι → Sig) := ∀ i, ∃ j, ∀ w, V.gates w j ↔ A i w

theorem TapTest {A : ι → Sig} (e : Taps V A) (i : ι) :
    Lift.Test V (A i) := by
  obtain ⟨j,hj⟩ := e i
  exact .change (.input j) ⟨0,fun n _ => propext (hj n)⟩

/-- A nonstatic macro-column is one of the seven named types; no
truth or periodicity condition is imposed on the gate signals. -/
inductive Mark (p : Places ι) (Z : Nat) : Nat → Prop where
  | y (u i) : Mark p Z (p.Y u i)
  | u (u i) : Mark p Z (p.U u i)
  | x (u i) : Mark p Z (p.X u i)
  | t (u i) : Mark p Z (p.T u i)
  | k (i j) : Mark p Z (p.K i j)
  | b (i j) : Mark p Z (p.B i j)
  | z : Mark p Z Z

def Eraser (p : Places ι) (R : Rules) (s Z : Nat) (i : ι) :=
  ∀ a, 5*s≤a → Port R (p.atRow Z (a+3*s)) 0 4
      ((game R (p.atRow (p.Y false i) a) ^^^ 8)=0)

theorem paint_mark {Z : Nat} {d₀ : ι}
    (e : Ledger p R s β N) (h : Taps V (p.primary R s))
    (eZ : Eraser p R s Z d₀) (hx : Mark p Z x) :
    Paint V (column (game R) p.C x) := by
  cases hx with
  | y u i =>
    apply twocolor (lo:=11) (hi:=8) (t:=5*s) (.before (22*s) (TapTest h i))
    intro n hn
    have q := contacts e hn i u
    change (p.primary R s i (n+22*s) → _) ∧ (¬p.primary R s i (n+22*s) → _)
    rw [boolean_gate e hn,Classical.not_not]
    exact ⟨fun hx => (q.2 hx).1,fun hx => (q.1 hx).1⟩
  | u u i =>
    apply twocolor (lo:=1) (hi:=8) (t:=9*s) (.before (18*s) (TapTest h i))
    intro n hn
    have h0 : 5*s≤n-4*s := by omega
    have q := contacts e h0 i u
    dsimp only at q
    rw [Nat.sub_add_cancel (by omega)] at q
    change (p.primary R s i (n+18*s) → _) ∧ (¬p.primary R s i (n+18*s) → _)
    rw [show n+18*s=n-4*s+22*s by omega,boolean_gate e h0,Classical.not_not]
    exact ⟨fun hx => (q.2 hx).2.1,fun hx => (q.1 hx).2.1⟩
  | x u i =>
    apply twocolor (lo:=8) (hi:=11) (t:=9*s) (.before (18*s) (TapTest h i))
    intro n hn
    have h0 : 5*s≤n-4*s := by omega
    have q := contacts e h0 i u
    dsimp only at q
    rw [Nat.sub_add_cancel (by omega)] at q
    change (p.primary R s i (n+18*s) → _) ∧ (¬p.primary R s i (n+18*s) → _)
    rw [show n+18*s=n-4*s+22*s by omega,boolean_gate e h0,Classical.not_not]
    exact ⟨fun hx => (q.2 hx).2.2.1,fun hx => (q.1 hx).2.2.1⟩
  | t u i =>
    exact twocolor (t:=13*s) (.before (14*s) (TapTest h i))
      (fun _ hn => doubled e hn i u)
  | k i j =>
    apply twocolor (lo:=3) (hi:=4) (t:=0)
      (.before (27*s) (.sum (TapTest h i) (TapTest h j)))
    intro n _
    rw [←sum_event e]
    exact ⟨(e.k i j n).on,(e.k i j n).off⟩
  | b i j =>
    apply twocolor (lo:=2) (hi:=8) (t:=13*s)
      (.before (14*s) (.sum (TapTest h i) (TapTest h j)))
    intro n hn
    have q := sum_output e i j (n-13*s)
    rw [Nat.sub_add_cancel hn,show n-13*s+27*s=n+14*s by omega] at q
    exact q
  | z =>
    apply twocolor (lo:=0) (hi:=4) (t:=8*s) (.before (19*s) (TapTest h d₀))
    intro n hn
    have h0 : 5*s≤n-3*s := by omega
    have q := erasure_port e h0 d₀ _ (eZ _ h0)
    dsimp only at q
    rw [show n-3*s+22*s=n+19*s by omega,addr,Nat.add_sub_cancel] at q
    exact ⟨q.1.mpr,q.2.mpr⟩

/-- Static tails account in particular for twins, center changes,
constant marked columns, and eventually absent terminal groups. -/
def Cover (p : Places ι) (Z : Nat) (E : Sig) (g : Nat → Nat) :=
  (size E).finite → ∀ r, r<p.C →
    (∃ t a, ∀ n, t≤n → column g p.C r n = a) ∨
    ∃ x, Mark p Z x ∧ x%p.C=r

theorem paints {Z : Nat} {d₀ : ι}
    (e : Ledger p R s β N) (h : Taps V (p.primary R s))
    (eZ : Eraser p R s Z d₀) (hc : Cover p Z V.recs (game R))
    (hf : (size V.recs).finite) (r : Nat) (hr : r<p.C) :
    Paint V (column (game R) p.C r) := by
  rcases hc hf r hr with ⟨t,a,hx⟩|⟨x,hx,rfl⟩
  · exact .change (.constant a) ⟨t,fun n hn => (hx n hn).symm⟩
  · exact residue (paint_mark e h eZ hx)


variable {a : Parameters} {P : Sig} {d₀ : ι}

/-- The background comparison is only asserted off the Z progression.
No claim about the erasure timings or an eventual period of g is assumed. -/
structure Background (a : Parameters) (s : Nat) (g : Nat → Nat) (P : Sig) : Prop where
  base : Per P a.C
  mark : ∃ ell x, a.C=Marker.C ell ∧
    Marker.marks (Marker.sample P x (2*Marker.R ell)) (Marker.M ell) ∧
    x%(2*Marker.R ell)≠a.Z%(2*Marker.R ell)
  zero : ∀ j, P (a.Z+j*a.C)
  outside : ∀ n, a.Z+30*s*a.C≤n →
    (¬∃ j, n=a.Z+j*a.C) → (Loss g n ↔ P n)

private theorem aligned {j : Nat} (E : Sig) :
    image a.Z (19*s) a.C E (a.Z+j*a.C) ↔ E (j+19*s) := by
  constructor
  · rintro ⟨w,hw,he,hx⟩
    unfold addr at hx
    have eq := Nat.mul_right_cancel a.pos (Nat.add_left_cancel hx)
    have : w=j+19*s := by omega
    exact this ▸ he
  · intro h
    exact ⟨j+19*s,by omega,h,by rw [addr,Nat.add_sub_cancel]⟩

theorem losses (e : Ledger p R s β N) (hc : p.C=a.C)
    (eZ : Eraser p R s a.Z d₀) (h : Background a s (game R) P) :
    Erasures a s (p.primary R s d₀) P (game R) := by
  refine ⟨h.base,h.mark,?_,?_⟩
  · intro n hn
    by_cases hz : ∃ j, n=a.Z+j*a.C
    · obtain ⟨j,rfl⟩ := hz
      have hj := Nat.le_of_mul_le_mul_right (Nat.le_of_add_le_add_left hn) a.pos
      have h0 : 5*s≤j-3*s := by omega
      have he := (erasure_port e h0 d₀ a.Z (eZ _ h0)).2
      rw [show j-3*s+22*s=j+19*s by omega,addr,Nat.add_sub_cancel,hc] at he
      rw [and_iff_right (h.zero j),aligned]
      exact he
    · have hy : ¬image a.Z (19*s) a.C (p.primary R s d₀) n :=
        fun ⟨w,_,_,hw⟩ => hz ⟨w-19*s,hw⟩
      exact (h.outside n hn hz).trans (and_iff_left hy).symm
  · rintro _ _ ⟨w,_,_,rfl⟩
    exact h.zero _

/-- Outside the seven active mark types and terminal occurrences,
every column has a constant tail. -/
def Fixed (p : Places ι) (Z s : Nat) (l : Terminal.Layout) (E : Sig) (g : Nat → Nat) :=
  ∀ r, r<p.C →
    (∃ t a, ∀ n, t≤n → (¬∃ w q u, E w ∧ r+n*p.C=l.site s w q u) →
                              column g p.C r n=a) ∨
    ∃ x, Mark p Z x ∧ x%p.C=r

theorem fixed_cover {Z : Nat} {l : Terminal.Layout} {E : Sig} (hp : 0<p.C)
    (e : Fixed p Z s l E g) : Cover p Z E g := by
  intro hf r hr
  rcases e r hr with ⟨t,a,he⟩|hm
  · obtain ⟨B,hB⟩ := (packing_finite 0 E).mp hf
    refine .inl ⟨t+l.base true true+B*l.C+1,a,?_⟩
    intro n hn
    apply he n (by omega)
    rintro ⟨w,q,u,hw,hx⟩
    have hw' : w<B := Nat.lt_of_not_ge fun h => hB w h hw
    have hl := (l.bounds q u).2
    have h1 := Nat.mul_le_mul_right l.C (show w-10*s≤B by omega)
    have h2 := Nat.le_mul_of_pos_right n hp
    unfold Terminal.Layout.site at hx
    omega
  · exact .inr hm


/-- Only the option ledger and fixed-part description are board facts;
`value`, `number`, `seen` specify the intended identification of wires. -/
structure Board (p : Places ι) (a : Parameters) (s : Nat) (N : Program ι) (R : Rules)
    (d₀ : ι) (l : Terminal.Layout) (P : Sig) (V : Signals) (A : ι → Sig) : Prop where
  scale : p.C=a.C
  terminal_scale : l.C=a.C
  terminal_split : l.d=a.d
  switches : Ledger p R s a.beta N
  eraser : Eraser p R s a.Z d₀
  background : Background a s (game R) P
  terminal : Terminal.Ledger l s V.recs R
  fixed : Fixed p a.Z s l V.recs (game R)
  solved : Solves (27*s) (8*(s+a.beta)) N A
  value : A d₀=V.del
  number : Displays A V
  seen : Taps V A

variable {l : Terminal.Layout} {A : ι → Sig}

theorem assemble (e : Board p a s N R d₀ l P V A) : Lift.Ledger a s V R P := by
  have h := identifies e.switches a.offset e.solved
  have hv := losses e.switches e.scale e.eraser e.background
  rw [h,e.value] at hv
  refine ⟨⟨l,e.terminal_scale,e.terminal_split,e.terminal⟩,hv,
    reads e.switches e.scale a.offset e.solved e.number,?_⟩
  rw [←e.scale]
  have hp : 0<p.C := e.scale.symm ▸ a.pos
  have ht : Taps V (p.primary R s) := h.symm ▸ e.seen
  exact paints e.switches ht e.eraser (fixed_cover hp e.fixed)

theorem compiled_board (e : Board p a s N R d₀ l P V A) :
    Compiled a s V (game R) P := Lift.compiled (assemble e)

theorem board_periods (e : Board p a s N R d₀ l P V A) :
    (∀ h, Per (Loss (game R)) h ↔ a.C∣h ∧ Per V.del (h/a.C)) ∧
    (∀ h, Per (game R) h ↔ (size V.recs).finite ∧ a.C∣h ∧ Per V.gates (h/a.C)) :=
  both_periods (assemble e)

theorem board_events {E : Stats} (e : Board p a s N R d₀ l P V A)
    (h : Programmed a s V E) : Events a s (game R) P E :=
  bridge (compiled_board e) h


end Moving.Switch
