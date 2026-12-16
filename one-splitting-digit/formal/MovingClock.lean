import MovingReset
import InputRead

/-!
Actual delayed-NOR equations for the two clock pairs. We derive their pulse
law for every time, including the initial boundary where an earlier tap
could see a reset. The positive polarity at slot zero implements precisely
Moving.Input.pulse. The abstract latch and the input recovery then apply.
There is no assumption that the compiled game implements a particular
circuit; the octal-to-circuit and machine translations remain separate.
-/
namespace Moving.Clock
open Moving.Early Moving.Reset

def chain (A L : Nat) (X : Sig) : Nat → Sig
  | 0 => X
  | t+1 => neg A L (chain A L X t)

def branch (A L t extraDelay : Nat) (X : Sig) :=
  wire extraDelay (chain A L X t)

/-- NOR the two branches, then NOR the result with the timed reset. -/
def step (A L b k M f : Nat) (X : Sig) : Sig :=
  let Y := branch A L 50 ((k-8)*b) (Q A L (k-8))
  let Z := branch A L (M-2) (f-M*L) X
  fun n => neg A L (neg A L (fun w => Y w ∨ Z w)) n ∧ ¬reset A L b k n

/-- Strictly causal recurrence on the output. -/
def run (S : Sig → Sig) (n : Nat) : Prop :=
  S (fun i => if _ : i<n then run S i else False) n
termination_by n

variable {s β A L b k W M F f n : Nat} {X Y : Sig}

private theorem wire_eval {d : Nat} (h : d≤n) : wire d X n ↔ X (n-d) := by
  constructor
  · rintro ⟨i,hi,rfl⟩
    rwa [Nat.add_sub_cancel]
  · exact fun he => ⟨n-d,he,by omega⟩

private theorem wire_congr {d : Nat} (h : ∀ i, i+d=n → (X i ↔ Y i)) :
    wire d X n ↔ wire d Y n := by
  exact ⟨fun ⟨i,hi,he⟩ => ⟨i,(h i he.symm).mp hi,he⟩,
    fun ⟨i,hi,he⟩ => ⟨i,(h i he.symm).mpr hi,he⟩⟩

private theorem chain_congr (h : ∀ i, i≤n → (X i ↔ Y i)) (t : Nat) :
    chain A L X t n ↔ chain A L Y t n := by
  induction t generalizing n with
  | zero => exact h n (Nat.le_refl _)
  | succ t ih =>
    apply and_congr_right
    intro _
    apply not_congr
    exact wire_congr fun i hi => ih (fun j hj => h j (by omega))

theorem step_congr (hl : 0<L) (h : ∀ i, i<n → (X i ↔ Y i)) :
    step A L b k M f X n ↔ step A L b k M f Y n := by
  apply and_congr_left
  intro _
  apply and_congr_right
  intro _
  apply not_congr
  apply wire_congr
  intro i hi
  apply and_congr_right
  intro _
  apply not_congr
  apply wire_congr
  intro j hj
  apply or_congr_right
  apply wire_congr
  intro w hw
  exact chain_congr (fun v hv => h v (by omega)) _

theorem fixed (hl : 0<L) :
    run (step A L b k M f) = step A L b k M f (run (step A L b k M f)) := by
  funext n
  apply propext
  rw [run]
  exact step_congr hl (fun i hi => by simp only [dite_eq_left hi])

theorem unique (hl : 0<L) (hx : X=step A L b k M f X) : X=run (step A L b k M f) := by
  funext n
  apply propext
  induction n using Nat.strongRecOn with
  | ind n ih =>
    exact (iff_of_eq (congrFun hx n)).trans ((step_congr hl ih).trans
      (iff_of_eq (congrFun (fixed hl).symm n)))

theorem chain_eval (t : Nat) (hw : A+t*L≤n) :
    chain A L X t n ↔ if t%2=0 then X (n-t*L) else ¬X (n-t*L) := by
  induction t generalizing n with
  | zero => simp [chain]
  | succ t ih =>
    rw [Nat.succ_mul] at hw
    rw [chain,neg,wire_eval (by omega),ih (by omega),Nat.succ_mul,
      show n-L-t*L=n-(t*L+L) by omega]
    have ha : A≤n := by omega
    by_cases he : t%2=0
    · rw [ite_eq_left he,ite_eq_right (show (t+1)%2≠0 by omega)]
      exact and_iff_right ha
    · rw [ite_eq_right he,ite_eq_left (show (t+1)%2=0 by omega)]
      exact (and_iff_right ha).trans Classical.not_not

private theorem branch_eval {t d : Nat} (hw : A+t*L+d≤n) (ht : t%2=0) :
    branch A L t d X n ↔ X (n-t*L-d) := by
  rw [branch,wire_eval (by omega),chain_eval t (by omega),ite_eq_left ht,
    show n-d-t*L=n-t*L-d by omega]

/-- Common numerical hypotheses for either of the clocks (k or k-8). -/
structure Calibrated (s β A L b k W M f : Nat)  : Prop extends Align s β A L b k W where
  h14 : 14≤k
  h90 : 90*L≤W
  hM : 256≤M
  hpar : M%2=0
  hperiod : M*L≤f ∧ f≤M*L+1
  hfit : 34*L+f≤W

theorem calibrated (h : Align s β A L b k W) (hk : k*51=8*(50*M+1))
    (hM : 256≤M) (hp : M%2=0) (hw : W=50*(M*L)) (hf : M*L≤f ∧ f≤M*L+1) :
    Calibrated s β A L b k W M f ∧ Calibrated s β A L b (k-8) (W-51*L) M f := by
  have hz := h.hbound
  have ht := Nat.mul_le_mul_right L hM
  exact ⟨⟨h,by omega,by omega,hM,hp,hf,by omega⟩,
    ⟨h.advance (by omega) (by omega),by omega,by omega,hM,hp,hf,by omega⟩⟩

theorem trigger (h : Calibrated s β A L b k W M f) (hn : W≤n) :
    Q A L (k-8) (n-52*L-(k-8)*b) ↔ n=W := by
  have ha := h.toAlign.advance h.h14 h.h90
  have hw := h.h90
  have hb := ha.hbound
  have hq := reset_exact ha (n:=n-51*L-1) (by omega)
  unfold reset at hq
  rw [wire_eval (by omega),show n-51*L-1-(L+(k-8)*b-1) = n-52*L-(k-8)*b by omega] at hq
  exact hq.trans (by omega)

private theorem double_neg (ha : A+2*L≤n) : neg A L (neg A L X) n ↔ X (n-L-L) := by
  rw [neg,wire_eval (by omega),neg,wire_eval (by omega),and_iff_right (by omega),
    and_iff_right (by omega)]
  exact Classical.not_not

theorem recurrence (h : Calibrated s β A L b k W M f) (X : Sig) (hn : W≤n) :
    step A L b k M f X n ↔ n=W ∨ X (n-f) := by
  have hw := h.h90
  have hb := (h.toAlign.advance h.h14 h.h90).hbound
  have ha := h.ha
  have hl := h.hl
  have hm := h.hM
  have he := h.hpar
  have hf := h.hperiod
  have hwf := h.hfit
  have eq : (M-2)*L+2*L=M*L := by rw [←Nat.add_mul,show M-2+2=M by omega]
  unfold step
  rw [reset_exact h.toAlign (by omega),and_iff_left (by omega),double_neg (by omega),
    branch_eval (by omega) (by decide),branch_eval (by omega) (by omega),
    show n-L-L-50*L-(k-8)*b=n-52*L-(k-8)*b by omega,trigger h hn,
    show n-L-L-(M-2)*L-(f-M*L)=n-f by omega]

def train (W f : Nat) : Sig := fun n => ∃ i, n=W+i*f

theorem pulse_train (h : Calibrated s β A L b k W M f)
    (hx : X=step A L b k M f X) (hn : 34*L≤n) :
    X n ↔ train W f n := by
  have hl := h.hbound
  have ht := Nat.mul_le_mul_right L h.hM
  have hf := h.hperiod
  have hw := h.hfit
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [congrFun hx n]
    by_cases he : n<W
    · exact ⟨fun ex => False.elim (ex.2 ((reset_exact h.toAlign hn).mpr he)),
        fun ⟨i,hi⟩ => False.elim (by omega)⟩
    refine (recurrence h X (by omega)).trans ?_
    refine (or_congr_right (ih (n-f) (by omega) (by omega))).trans ?_
    constructor
    · rintro (eg|⟨i,hi⟩)
      · exact ⟨0,by simpa using eg⟩
      · exact ⟨i+1,by rw [Nat.succ_mul]; omega⟩
    · rintro ⟨i,hi⟩
      cases i with
      | zero => exact Or.inl (by simpa using hi)
      | succ i =>
        rw [Nat.succ_mul] at hi
        exact Or.inr ⟨i,by omega⟩

def positive (A L t : Nat) (X Y : Sig) :=
  if t%2=0 then chain A L X t else chain A L Y (t+51)

def negative (A L t : Nat) (X Y : Sig) :=
  if t%2=0 then chain A L Y (t+51) else chain A L X t

/-- The delayed twin clock starts 51 slots earlier. This checks both
polarities even if the sample precedes the first pulse. -/
theorem polarities (h : Calibrated s β A L b k W M f)
    (h' : Calibrated s β A L b (k-8) (W-51*L) M f)
    (hx : X=step A L b k M f X) (hy : Y=step A L b (k-8) M f Y)
    (hw : W=50*(M*L)) (hn : W-L≤n) {t : Nat} (ht : t≤M) :
    (positive A L t X Y n ↔ train (W+t*L) f n) ∧
    (negative A L t X Y n ↔ ¬train (W+t*L) f n) := by
  have ha := h.ha
  have hl := h.hl
  have hf := Nat.mul_le_mul_right L h.hM
  have ht' := Nat.mul_le_mul_right L ht
  have eq : (t+51)*L=t*L+51*L := Nat.add_mul _ _ _
  have hp : train W f (n-t*L) ↔ train (W+t*L) f n := by
    exact ⟨fun ⟨i,hi⟩ => ⟨i,by omega⟩,fun ⟨i,hi⟩ => ⟨i,by omega⟩⟩
  have hp' : train (W-51*L) f (n-(t+51)*L) ↔ train (W+t*L) f n := by
    exact ⟨fun ⟨i,hi⟩ => ⟨i,by omega⟩,fun ⟨i,hi⟩ => ⟨i,by omega⟩⟩
  have ex := (chain_eval (X:=X) (A:=A) (L:=L) (n:=n) t (by omega))
  have ey := (chain_eval (X:=Y) (A:=A) (L:=L) (n:=n) (t+51) (by omega))
  rw [pulse_train h hx (by omega),hp] at ex
  rw [pulse_train h' hy (by omega),hp'] at ey
  unfold positive negative
  by_cases he : t%2=0
  · rw [ite_eq_left he] at ex
    rw [ite_eq_right (show (t+51)%2≠0 by omega)] at ey
    rw [ite_eq_left he,ite_eq_left he]
    exact ⟨ex,ey⟩
  · rw [ite_eq_right he] at ex
    rw [ite_eq_left (show (t+51)%2=0 by omega)] at ey
    rw [ite_eq_right he,ite_eq_right he]
    exact ⟨ey,ex⟩

/-- The t supplied to the chain is a *fixed* slot index, independent
of the variable spacing L of the circuit. -/
def slot (M j : Nat) := if j=0 then 0 else (256-j)*(M/256)

theorem slot_law (j : Nat) (hm : M%256=0) :
    slot M j≤M ∧ slot M j*L=Input.tapDelay (M*L) j := by
  have hM : M=256*(M/256) := by omega
  have hc : M*L=256*(M/256*L) := by
    rw [← Nat.mul_assoc,hM.symm]
  have hh : M*L/256=M/256*L := by omega
  have hu := Nat.mul_le_mul_right (M/256) (show 256-j≤256 by omega)
  unfold slot Input.tapDelay
  by_cases hj : j=0
  · simp [hj]
  · rw [ite_eq_right hj,ite_eq_right hj, Nat.mul_assoc,hh]
    exact ⟨by omega,rfl⟩

def tap (A L W M : Nat) (X Y : Sig) (x j : Nat) : Prop :=
  j<256 ∧ positive A L (slot M j) X Y (W+x*(M*L))

theorem tap_pulse (h : Calibrated s β A L b k W M (M*L+1))
    (h' : Calibrated s β A L b (k-8) (W-51*L) M (M*L+1))
    (hx : X=step A L b k M (M*L+1) X) (hy : Y=step A L b (k-8) M (M*L+1) Y)
    (hw : W=50*(M*L)) (hm : M%256=0) :
    tap A L W M X Y=Input.pulse (M*L) := by
  funext x j
  apply propext
  obtain ⟨hs,he⟩ := slot_law (L:=L) j hm
  have hp := polarities h h' hx hy hw (n:=W+x*(M*L)) (by omega) hs
  unfold tap Input.pulse
  rw [hp.1,he]
  apply and_congr_right
  intro _
  exact ⟨fun ⟨i,hi⟩ => ⟨i,by omega⟩,fun ⟨i,hi⟩ => ⟨i,by omega⟩⟩

/-- No pulse-law hypothesis on the inputs. Both clocks here are the
unique solutions of the explicit delayed-NOR equations. -/
theorem two_clocks (h : Align s β A L b k W) (hk : k*51=8*(50*M+1))
    (hM : 256≤M) (hm : M%256=0) (hw : W=50*(M*L)) :
    tap A L W M (run (step A L b k M (M*L+1))) (run (step A L b (k-8) M (M*L+1)))
      =Input.pulse (M*L) := by
  obtain ⟨h1,h2⟩ := calibrated (f:=M*L+1) h hk hM (by omega) hw (by omega)
  have hl : 0<L := by have := h.hbound; omega
  exact tap_pulse h1 h2 (fixed hl) (fixed hl) hw hm


def latch (P : Nat → Nat → Prop) (a : Nat → Nat) : Prop :=
  (∀ x j, P x j → a x=j) ∧
  (∀ x, (¬ ∃ j, P (x+1) j) → a (x+1)=a x)

def taps (A L b k W M : Nat) :=
  tap A L W M (run (step A L b k M (M*L+1))) (run (step A L b (k-8) M (M*L+1)))

theorem latch_iff (h : Align s β A L b k W) (hk : k*51=8*(50*M+1))
    (hM : 256≤M) (hm : M%256=0) (hw : W=50*(M*L)) (a : Nat → Nat) :
    latch (taps A L b k W M) a ↔ Input.IsLatch (M*L) a := by
  rw [taps,two_clocks h hk hM hm hw]
  exact Iff.rfl

theorem latch_exists_unique (h : Align s β A L b k W) (hk : k*51=8*(50*M+1))
    (hM : 256≤M) (hm : M%256=0) (hw : W=50*(M*L)) (a : Nat → Nat) :
    latch (taps A L b k W M) a ↔ a=Input.byte (M*L) := by
  rw [latch_iff h hk hM hm hw]
  have hl := h.hbound
  have hf := Nat.mul_le_mul_right L hM
  have hp : M*L%256=0 := by rw [Nat.mul_mod,hm,Nat.zero_mul,Nat.zero_mod]
  exact ⟨fun e => funext (Input.unique_latch (by omega) hp e),
    fun e => e.symm ▸ Input.exact_latch (by omega) hp⟩

end Moving.Clock
