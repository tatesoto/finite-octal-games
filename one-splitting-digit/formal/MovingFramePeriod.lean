import MovingFrameSystem

/-!
The periodic signals of the frame construction.
We take the finite-expression closure of the two stored outputs and four
clock outputs under fixed delays, Boolean operations and sumset. Every
finite table with its reset, selector and transmission gates is covered.
The common-period predicate is pointwise in this (possibly infinite)
closure. On a finite circuit, thresholds can be maximized.
-/
namespace Moving.Frame.Timing
open StopOctal Moving.Early Moving.Reset Moving.Clock

variable {ι : Type} {s β A L b n i j k p q t W f : Nat} {X Y : Sig}


theorem fixed_delay (h : Per X p) (d : Nat) : Per (wire d X) p := by
  obtain ⟨hp,T,hT⟩ := h
  refine ⟨hp,T+d,?_⟩
  intro n hn
  apply propext
  constructor
  · rintro ⟨i,hi,he⟩
    exact ⟨i+p,(hT i (by omega)) ▸ hi,by omega⟩
  · rintro ⟨i,hi,he⟩
    refine ⟨i-p,?_,by omega⟩
    rw [hT (i-p) (by omega), Nat.sub_add_cancel (by omega)]
    exact hi

theorem boolean (hx : Per X p) (hy : Per Y p) (B : Prop → Prop → Prop) :
    Per (fun n => B (X n) (Y n)) p := by
  obtain ⟨hp,U,hU⟩ := hx
  obtain ⟨_,T,hT⟩ := hy
  exact ⟨hp,U+T,fun n hn => by change B (X n) (Y n) = _; rw [hU n (by omega),hT n (by omega)]⟩

theorem sum_period (hx : Per X p) (hy : Per Y p) : Per (both X Y) p := by
  obtain ⟨hp,U,hU⟩ := hx
  obtain ⟨_,T,hT⟩ := hy
  refine ⟨hp,U+T+p,?_⟩
  intro n hn
  apply propext
  constructor
  · rintro ⟨i,j,hi,hj,he⟩
    by_cases h : U≤i
    · exact ⟨i+p,j,(hU i h) ▸ hi,hj,by omega⟩
    · exact ⟨i,j+p,hi,(hT j (by omega)) ▸ hj,by omega⟩
  · rintro ⟨i,j,hi,hj,he⟩
    by_cases h : U+p≤i
    · refine ⟨i-p,j,?_,hj,by omega⟩
      rw [hU (i-p) (by omega),Nat.sub_add_cancel (by omega)]
      exact hi
    · refine ⟨i,j-p,hi,?_,by omega⟩
      rw [hT (j-p) (by omega),Nat.sub_add_cancel (by omega)]
      exact hj

private theorem clock_iff (hf : 0<f)
    (hx : ∀ n, W≤n → (X n ↔ train W f n)) :
    Per X p ↔ 0<p ∧ f∣p := by
  constructor
  · rintro ⟨hp,T,hT⟩
    have ht := Nat.le_mul_of_pos_right T hf
    have hon : X (W+T*f) := (hx _ (by omega)).mpr ⟨T,rfl⟩
    rw [hT _ (by omega)] at hon
    obtain ⟨j,hj⟩ := (hx _ (by omega)).mp hon
    have htf : f ∣ T*f := ⟨T,Nat.mul_comm _ _⟩
    have hjf : f ∣ j*f := ⟨j,Nat.mul_comm _ _⟩
    exact ⟨hp,(show j*f-T*f=p by omega) ▸ Nat.dvd_sub hjf htf⟩
  · rintro ⟨hp,k,rfl⟩
    refine ⟨hp,W,?_⟩
    intro n hn
    apply propext
    rw [hx n hn,hx (n+f*k) (by omega),Nat.mul_comm f k]
    constructor
    · rintro ⟨i,rfl⟩
      exact ⟨i+k,by rw [Nat.add_mul,Nat.add_assoc]⟩
    · rintro ⟨i,he⟩
      exact ⟨i-k,by rw [Nat.sub_mul];omega⟩

def osc (A L b k f : Nat) := run (step A L b k 256 f)

theorem clock_period (h : Calibrated s β A L b k W 256 f) :
    Per (osc A L b k f) p ↔ 0<p ∧ f∣p := by
  have hf := h.hperiod
  have hl : 0<L := by have := h.hbound;omega
  have he := h.hfit
  exact clock_iff (by omega : 0<f) (fun _ hn => pulse_train h (fixed hl) (by omega))


private theorem slot_add (hn : 1≤n) (L t k : Nat) :
    atSlot L (n+k) t = atSlot L n t + k*(256*L) := by
  unfold atSlot
  rw [show n+k-1=n-1+k by omega,Nat.add_mul]
  omega

private theorem slot_order (hl : 0<L) (hi : 1≤i)
    (h : atSlot L i t ≤ atSlot L j t) (hj : 1≤j) : i≤j := by
  unfold atSlot at h
  have := Nat.le_of_mul_le_mul_right (Nat.le_of_add_le_add_right h) (by omega)
  omega

private theorem grow (hl : 0<L) (hp : Per X k) (A t : Nat) :
    Per (store A L t X) (k*(256*L)) := by
  obtain ⟨hk,T,hT⟩ := hp
  refine ⟨Nat.mul_pos hk (by omega),A+L+atSlot L (T+51) t,?_⟩
  intro n hn
  apply propext
  constructor
  · rintro (h|⟨i,hi,hx,he⟩)
    · omega
    have ht : T+51≤i := slot_order (t:=t) hl (by omega) (by omega) (by omega)
    refine Or.inr ⟨i+k,by omega,(hT i (by omega)) ▸ hx,?_⟩
    rw [slot_add (by omega)]
    omega
  · rintro (h|⟨i,hi,hx,he⟩)
    · omega
    have ht : T+51+k≤i := by
      apply slot_order (t:=t) hl (by omega) _ (by omega)
      rw [slot_add (by omega)]
      omega
    refine Or.inr ⟨i-k,by omega,?_,?_⟩
    · rw [hT (i-k) (by omega),Nat.sub_add_cancel (by omega)]
      exact hx
    · have he' := slot_add (n:=i-k) (by omega) L t k
      rw [Nat.sub_add_cancel (by omega)] at he'
      omega

private theorem read (hl : 0<L) (ha : A≤4*L)
    (hp : Per (store A L t X) (k*(256*L))) : Per X k := by
  obtain ⟨hk,T,hT⟩ := hp
  refine ⟨Nat.pos_of_mul_pos_right hk,T+51,?_⟩
  intro n hn
  have h0 := Nat.le_mul_of_pos_right (n-1) (by omega : 0<256*L)
  have eq := hT (atSlot L n t) (by unfold atSlot;omega)
  rw [← slot_add (by omega)] at eq
  apply propext
  have hx (i : Nat) (hi : 51≤i) : store A L t X (atSlot L i t) ↔ X i := 
    (store_read hl ha (by omega)).trans (and_iff_right hi)
  exact (hx n (by omega)).symm.trans ((iff_of_eq eq).trans (hx _ (by omega)))

theorem store_period (hl : 0<L) (ha : A≤4*L) :
    Per (store A L t X) (k*(256*L)) ↔ Per X k :=
  ⟨read hl ha,fun h => grow hl h _ _⟩

/-- Observable taps and their finite Boolean, delay and sum closure.
The basic inputs are the four oscillators, two copies of each output,
and thresholds (in particular the empty NOR at time A). -/
inductive Gate (A L b : Nat) (V : ι → Sig) : Sig → Prop where
  | start (a : Nat) : Gate A L b V (always a)
  | clock (k f : Nat) (hk : k=2008 ∨ k=2000) (hf : 256*L≤f ∧ f≤256*L+1) :
      Gate A L b V (osc A L b k f)
  | stored (i : ι) (t : Nat) (ht : t=128 ∨ t=129) : Gate A L b V (store A L t (V i))
  | delay {X : Sig} (d : Nat) : Gate A L b V X → Gate A L b V (wire d X)
  | sum {X Y : Sig} : Gate A L b V X → Gate A L b V Y → Gate A L b V (both X Y)
  | combine {X Y : Sig} (g : Prop → Prop → Prop) :
      Gate A L b V X → Gate A L b V Y → Gate A L b V (fun n => g (X n) (Y n))

def Common (A L b : Nat) (V : ι → Sig) (p : Nat) :=
  ∀ X, Gate A L b V X → Per X p

variable {V : ι → Sig}

private theorem clock_cal (h : Fits s β A L b) (hk : k=2008 ∨ k=2000)
    (hf : 256*L≤f ∧ f≤256*L+1) :
    Per (osc A L b k f) p ↔ 0<p ∧ f∣p := by
  have e := calibrated (M:=256) (f:=f) h (by decide) (by decide) (by decide) rfl hf
  rcases hk with rfl|rfl
  · exact clock_period e.1
  · exact clock_period e.2

private theorem forward (h : Fits s β A L b) (hper : Common A L b V p) :
    ∃ k, p=k*(256*L) ∧ 0<k ∧ (256*L+1)∣k ∧ ∀i, Per (V i) k := by
  have hl : 0<L := by have := h.hbound;omega
  have ha : A≤4*L := by have := h.ha;have := h.hl;omega
  have hr (f : Nat) (hf : 256*L≤f ∧ f≤256*L+1) : 0<p ∧ f∣p :=
    (clock_cal h (Or.inl rfl) hf).mp (hper _ (.clock _ _ (.inl rfl) hf))
  obtain ⟨hp,k,he⟩ := hr (256*L) (by omega)
  have hq := (hr (256*L+1) (by omega)).2
  rw [Nat.mul_comm] at he
  subst p
  refine ⟨k,rfl,Nat.pos_of_mul_pos_right hp,?_,?_⟩
  · have hu : (256*L+1) ∣ k*(256*L+1) := ⟨k,Nat.mul_comm _ _⟩
    have eq : k*(256*L+1)-k*(256*L)=k := by rw [Nat.mul_add,Nat.mul_one];omega
    exact eq ▸ Nat.dvd_sub hu hq
  · intro i
    exact (store_period (t:=128) hl ha).mp (hper _ (.stored _ _ (.inl rfl)))

private theorem backward (h : Fits s β A L b) (hk : 0<k)
    (hd : (256*L+1)∣k) (hv : ∀i, Per (V i) k) :
    Common A L b V (k*(256*L)) := by
  have hl : 0<L := by have := h.hbound;omega
  have hp := Nat.mul_pos hk (by omega : 0<256*L)
  intro X hx
  induction hx with
  | start a =>
    refine ⟨hp,a,?_⟩
    intro n hn
    apply propext
    unfold always
    omega
  | clock j f hj hf =>
    refine (clock_cal h hj hf).mpr ⟨hp,?_⟩
    rcases (show f=256*L ∨ f=256*L+1 by omega) with rfl|rfl
    · exact ⟨k,Nat.mul_comm _ _⟩
    · exact Nat.dvd_mul_right_of_dvd hd _
  | stored i t _ => exact grow hl (hv i) _ _
  | delay d _ ih => exact fixed_delay ih d
  | sum _ _ ih ih' => exact sum_period ih ih'
  | combine g _ _ ih ih' => exact boolean ih ih' g

/-- A period of the physical gates is exactly F times a simultaneous
logical period divisible by F+1. -/
theorem transfer (h : Fits s β A L b) :
    Common A L b V p ↔
      ∃ k, p=k*(256*L) ∧ 0<k ∧ (256*L+1)∣k ∧ ∀i, Per (V i) k := by
  refine ⟨forward h,?_⟩
  rintro ⟨k,rfl,hk,hd,hv⟩
  exact backward h hk hd hv

theorem fundamental (h : Fits s β A L b) (hv : ∀i, Per (V i) (256*L+1)) :
    Common A L b V ((256*L)*(256*L+1)) ∧
      ∀p, Common A L b V p → (256*L)*(256*L+1)∣p := by
  constructor
  · rw [Nat.mul_comm]
    exact backward h (by omega) (Nat.dvd_refl _) hv
  · intro p hp
    obtain ⟨k,rfl,_,⟨a,rfl⟩,_⟩ := (transfer h).mp hp
    exact ⟨a,by rw [Nat.mul_comm _ (256*L),← Nat.mul_assoc (256*L)]⟩


end Moving.Frame.Timing
