import MovingClock

/-!
The fixed-frame translation. A signal is stored twice in positive polarity.
We verify that the prior bit, sum bits, at-slot clock bits and the full
truth table, including the output masks, implement their support equations.
This is not a proof of the octal board or the Turing-machine interpretation.
-/
namespace Moving.Frame
open Moving.Early Moving.Reset Moving.Clock

def atSlot (L n j : Nat) := (n-1)*(256*L)+j*L

def store (A L j : Nat) (z : Sig) : Sig :=
  fun w => (A≤w ∧ w<A+L) ∨ ∃ n, 51≤n ∧ z n ∧ w=atSlot L n j

def observed (A L n : Nat) (X : Sig) (k : Nat) :=
  chain A L X k (atSlot L n 126)

variable {A L b k s β W i j n t : Nat} {X Y : Sig}

private theorem slot_large (h : 50≤n) (t : Nat) : 49*(256*L) ≤ atSlot L n t := by
  have e := Nat.mul_le_mul_right (256*L) (show 49≤n-1 by omega)
  unfold atSlot
  omega

private theorem slot_inj (hl : 0<L) (hi : 1≤i) (hj : 1≤j)
    (h : atSlot L i t=atSlot L j t) : i=j := by
  unfold atSlot at h
  have := Nat.mul_right_cancel (show 0<256*L by omega) (Nat.add_right_cancel h)
  omega

theorem store_read (hl : 0<L) (ha : A≤4*L) (hn : 50≤n) :
    store A L t X (atSlot L n t) ↔ Tail 51 X n := by
  have hz := slot_large (L:=L) hn t
  constructor
  · rintro (e|⟨i,hi,hx,he⟩)
    · omega
    have e := slot_inj hl (by omega) (by omega) he
    exact ⟨by omega,e.symm ▸ hx⟩
  · exact fun e => Or.inr ⟨n,e.1,e.2,rfl⟩

private theorem mixed (_hl : 0<L) (ha : A≤4*L)
    {e r : Nat} (he : A≤e ∧ e<A+L) (hr : 128≤r ∧ r≤129) (ht : t≤1) :
    atSlot L n t ≠ e+atSlot L i r := by
  intro h
  unfold atSlot at h
  have lo := Nat.mul_le_mul_right L hr.1
  have hi := Nat.mul_le_mul_right L hr.2
  have hh := Nat.mul_le_mul_right L ht
  have hm := congrArg (fun z => z%(256*L)) h
  rw [Nat.add_comm _ (t*L), Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt (by omega),
    show e+((i-1)*(256*L)+r*L)=e+r*L+(i-1)*(256*L) by omega,
    Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)] at hm
  omega

private theorem exact_add (hi : 51≤i) (hj : 51≤j) :
    atSlot L (i+j) t=atSlot L i (128+t)+atSlot L j 128 := by
  unfold atSlot
  rw [show i+j-1=(i-1)+(j-1)+1 by omega,Nat.add_mul,Nat.one_mul,
    Nat.add_mul,Nat.add_mul 128 t]
  omega

/-- Only the two intended late copies can contribute a sum in either
sample. Includes the initial strip on both operands. -/
theorem store_sum (hl : 0<L) (ha : A≤4*L) (hn : 51≤n) (ht : t≤1) :
    both (store A L (128+t) X) (store A L 128 Y) (atSlot L n t) ↔
      both (Tail 51 X) (Tail 51 Y) n := by
  constructor
  · rintro ⟨u,v,e|⟨a,ha',hx,rfl⟩,f|⟨b,hb',hy,rfl⟩,he⟩
    · have := slot_large (L:=L) (n:=n) (by omega) t
      omega
    · exact False.elim (mixed hl ha e (by omega) ht he)
    · rw [Nat.add_comm] at he
      exact False.elim (mixed hl ha f (by omega) ht he)
    · rw [←exact_add ha' hb'] at he
      exact ⟨a,b,⟨ha',hx⟩,⟨hb',hy⟩,slot_inj hl (by omega) (by omega) he⟩
  · rintro ⟨a,b,⟨ha',hx⟩,⟨hb',hy⟩,rfl⟩
    exact ⟨_,_,.inr ⟨a,ha',hx,rfl⟩,.inr ⟨b,hb',hy,rfl⟩,exact_add ha' hb'⟩

private theorem slot_prev (hn : 51≤n) :
    atSlot L n 126 = atSlot L (n-1) 128 + 254*L := by
  unfold atSlot
  have h := congrArg (fun v => v*(256*L)) (show n-1=n-1-1+1 by omega)
  change (n-1)*(256*L)=(n-1-1+1)*(256*L) at h
  rw [Nat.add_mul,Nat.one_mul] at h
  omega

theorem prior (hl : 0<L) (ha : A≤4*L) (hn : 51≤n) :
    (observed A L n (store A L 128 X) 254 ↔ Tail 51 X (n-1)) ∧
    (observed A L n (store A L 129 X) 253 ↔ ¬ Tail 51 X (n-1)) := by
  have hw := slot_large (L:=L) (n:=n) (by omega) 126
  have e := slot_prev (L:=L) hn
  have e' : atSlot L n 126 = atSlot L (n-1) 129 + 253*L := by
    unfold atSlot at *
    omega
  unfold observed
  rw [chain_eval 254 (by omega),ite_eq_left (by decide),chain_eval 253 (by omega),
    ite_eq_right (by decide),show atSlot L n 126-254*L=atSlot L (n-1) 128 by omega,
    show atSlot L n 126-253*L=atSlot L (n-1) 129 by omega,
    store_read hl ha (by omega),store_read hl ha (by omega)]
  exact ⟨Iff.rfl,Iff.rfl⟩

private theorem slot_now (L n : Nat) :
    atSlot L n 126 = atSlot L n 0 + 126*L ∧
    atSlot L n 126 = atSlot L n 1 + 125*L := by
  unfold atSlot
  omega

theorem addition (hl : 0<L) (ha : A≤4*L) (hn : 51≤n) :
    (observed A L n (both (store A L 128 X) (store A L 128 Y)) 126 ↔
        both (Tail 51 X) (Tail 51 Y) n) ∧
    (observed A L n (both (store A L 129 X) (store A L 128 Y)) 125 ↔
        ¬both (Tail 51 X) (Tail 51 Y) n) := by
  have hw := slot_large (L:=L) (n:=n) (by omega) 126
  have e := slot_now L n
  unfold observed
  rw [chain_eval 126 (by omega),ite_eq_left (by decide),chain_eval 125 (by omega),
    ite_eq_right (by decide),show atSlot L n 126-126*L=atSlot L n 0 by omega,
    show atSlot L n 126-125*L=atSlot L n 1 by omega]
  exact ⟨store_sum (t:=0) hl ha hn (by decide),
    not_congr (store_sum (t:=1) hl ha hn (by decide))⟩

theorem taps (hl : 0<L) (ha : A≤4*L) (hn : 51≤n) :
    observed A L n X 126 ↔ X (atSlot L n 0) := by
  have hw := slot_large (L:=L) (n:=n) (by omega) 126
  have e := slot_now L n
  unfold observed
  rw [chain_eval 126 (by omega),ite_eq_left (by decide),
    show atSlot L n 126-126*L=atSlot L n 0 by omega]

def mainClock (A L b : Nat) := run (step A L b 2008 256 (256*L))
def earlyClock (A L b : Nat) := run (step A L b 2000 256 (256*L))

def mask (A L b t : Nat) :=
  negative A L t (mainClock A L b) (earlyClock A L b)

def Masked (A L b t : Nat) (I : Sig) :=
  controller A L b 2008 (fun w => mask A L b t w ∨ I w)

abbrev Fits (s β A L b : Nat) := Align s β A L b 2008 (50*(256*L))

theorem mask_law (h : Fits s β A L b) (ht : t≤256)
    (hn : 50*(256*L)-L≤n) :
    mask A L b t n ↔ ¬train (50*(256*L)+t*L) (256*L) n := by
  have hl : 0<L := by have := h.hbound;omega
  obtain ⟨h1,h2⟩ := calibrated (M:=256) (f:=256*L) h
    (by decide) (by decide) (by decide) rfl (by omega)
  exact (polarities h1 h2 (fixed hl) (fixed hl) rfl hn ht).2

private theorem mask_start {w : Nat} (ht : 1≤t) (hm : mask A L b t w) : A≤w := by
  cases t with
  | zero => omega
  | succ t =>
    unfold mask negative at hm
    split at hm
    · exact hm.1
    · exact hm.1

private theorem train_slot (t : Nat) (hn : 50*(256*L)≤n) :
    train (50*(256*L)+t*L) (256*L) (n-L) ↔
    ∃ i, 51≤i ∧ n=atSlot L i (t+1) := by
  constructor
  · rintro ⟨i,hi⟩
    refine ⟨51+i,by omega,?_⟩
    unfold atSlot
    rw [show 51+i-1=50+i by omega,Nat.add_mul, Nat.add_mul t,Nat.one_mul]
    omega
  · rintro ⟨i,hi,rfl⟩
    refine ⟨i-51,?_⟩
    unfold atSlot
    rw [show i-1=50+(i-51) by omega,Nat.add_mul, Nat.add_mul t,Nat.one_mul]
    omega

private theorem sample_wire (hw : L≤n) : wire L X n ↔ X (n-L) := by
  constructor
  · rintro ⟨i,hi,rfl⟩
    rwa [Nat.add_sub_cancel]
  · exact fun he => ⟨n-L,he,by omega⟩

theorem masked_store (h : Fits s β A L b) (ht : 1≤t) (hu : t≤256)
    {I : Sig} (hi : ∀ w, I w → A≤w)
    (he : ∀ i, 51≤i → (¬I (atSlot L i t) ↔ X i)) :
    Masked A L b t I = store A L (t+1) X := by
  have hl := h.hbound
  have ha := h.ha
  have hh := h.hl
  have hm : ∀ w, (mask A L b t w ∨ I w) → A≤w :=
    fun w e => e.elim (fun a => mask_start ht a) (hi w)
  funext n
  apply propext
  rw [Masked,controller_iff h hm]
  unfold store
  apply or_congr_right
  constructor
  · rintro ⟨hw,_,hw'⟩
    rw [sample_wire (by omega)] at hw'
    have mx : ¬mask A L b t (n-L) := fun e => hw' (Or.inl e)
    have nx : ¬I (n-L) := fun e => hw' (Or.inr e)
    rw [mask_law h hu (by omega),Classical.not_not,train_slot t hw] at mx
    obtain ⟨i,hi',he'⟩ := mx
    have eq : n-L=atSlot L i t := by
      rw [he']
      unfold atSlot
      rw [Nat.add_mul,Nat.one_mul]
      omega
    rw [eq] at nx
    exact ⟨i,hi',(he i hi').mp nx,he'⟩
  · rintro ⟨i,hi',hx,he'⟩
    have hi0 := Nat.mul_le_mul_right (256*L) (show 50≤i-1 by omega)
    have hw : 50*(256*L)≤n := by unfold atSlot at he';omega
    have eq : n-L=atSlot L i t := by
      rw [he']
      unfold atSlot
      rw [Nat.add_mul,Nat.one_mul]
      omega
    refine ⟨hw,by omega,?_⟩
    rw [sample_wire (by omega)]
    have w : train (50*(256*L)+t*L) (256*L) (n-L) :=
      (train_slot t hw).mpr ⟨i,hi',he'⟩
    rintro (mx|ex)
    · exact (mask_law h hu (by omega)).mp mx w
    · exact (he i hi').mpr hx (eq ▸ ex)

/-- A table with an arbitrary type of input pins.  When the pins form
a finite set these are finite NOR lists (one for each literal pattern). -/
structure Pins (ι : Type) where
  pos : ι → Sig
  neg : ι → Sig

variable {ι : Type} {P : Pins ι} {z : Nat → ι → Prop}

def Reads (L : Nat) (P : Pins ι) (z : Nat → ι → Prop) : Prop :=
  ∀ n, 51≤n → ∀ i, (P.pos i (atSlot L n 126) ↔ z n i) ∧
                     (P.neg i (atSlot L n 126) ↔ ¬z n i)

def row (A L : Nat) (P : Pins ι) (r : ι → Prop) :=
  neg A L (fun w => ∃ i, (¬r i ∧ P.pos i w) ∨ (r i ∧ P.neg i w))

def rows (A L : Nat) (P : Pins ι) (B : (ι → Prop) → Prop) : Sig :=
  fun w => ∃ r, B r ∧ row A L P r w

def writeFirst (A L b : Nat) (P : Pins ι) (B : (ι → Prop) → Prop) :=
  Masked A L b 127 (rows A L P (fun r => ¬B r))

def writeSecond (A L b : Nat) (P : Pins ι) (B : (ι → Prop) → Prop) :=
  Masked A L b 128 (neg A L (rows A L P B))

theorem unique_row (_hl : 0<L) (ha : A≤4*L) (hn : 51≤n)
    (hp : Reads L P z) (r : ι → Prop) :
    row A L P r (atSlot L n 127) ↔ r=z n := by
  have hw := slot_large (L:=L) (n:=n) (by omega) 127
  have eq : atSlot L n 127-L = atSlot L n 126 := by unfold atSlot;omega
  rw [row,neg,sample_wire (by omega),eq,and_iff_right (by omega)]
  constructor
  · intro he
    funext i
    apply propext
    obtain ⟨he1,he2⟩ := hp n hn i
    exact ⟨fun h => Classical.byContradiction (fun ex => he ⟨i,.inr ⟨h,he2.mpr ex⟩⟩),
      fun h => Classical.byContradiction (fun ex => he ⟨i,.inl ⟨ex,he1.mpr h⟩⟩)⟩
  · rintro rfl'
    subst r
    rintro ⟨i,⟨hi1,hi2⟩|⟨hi1,hi2⟩⟩
    · exact hi1 ((hp _ hn i).1.mp hi2)
    · exact (hp _ hn i).2.mp hi2 hi1

theorem matching (hl : 0<L) (ha : A≤4*L) (hn : 51≤n)
    (hp : Reads L P z) (B : (ι → Prop) → Prop) :
    rows A L P B (atSlot L n 127) ↔ B (z n) := by
  constructor
  · rintro ⟨r,hr,he⟩
    rw [← (unique_row hl ha hn hp r).mp he]
    exact hr
  · exact fun he => ⟨z n,he,(unique_row hl ha hn hp _).mpr rfl⟩

theorem write_table (h : Fits s β A L b) (hp : Reads L P z) (B : (ι → Prop) → Prop) :
    writeFirst A L b P B = store A L 128 (fun n => B (z n)) ∧
    writeSecond A L b P B = store A L 129 (fun n => B (z n)) := by
  have hl : 0<L := by have := h.hbound;omega
  have ha : A≤4*L := by have := h.ha;have := h.hl;omega
  constructor
  · apply masked_store (t:=127) h (by decide) (by decide)
    · rintro w ⟨r,_,hr⟩
      exact hr.1
    · intro i hi
      rw [matching hl ha hi hp,Classical.not_not]
  · apply masked_store (t:=128) h (by decide) (by decide)
    · exact fun _ e => e.1
    · intro i hi
      have hw := slot_large (L:=L) (n:=i) (by omega) 128
      have eq : atSlot L i 128-L=atSlot L i 127 := by unfold atSlot;omega
      rw [neg,sample_wire (by omega),eq,matching hl ha hi hp,and_iff_right (by omega),
        Classical.not_not]


/-- An input pin is one of the physical tap pairs, a previous bit or
a sum, including a self-sum. -/
inductive Port (ι κ : Type) where
  | tap : κ → Port ι κ
  | prev : ι → Port ι κ
  | add : ι → ι → Port ι κ

variable {κ : Type}

def arg (L : Nat) (V : ι → Sig) (C : Pins κ) (n : Nat) : Port ι κ → Prop
  | .tap d => C.pos d (atSlot L n 0)
  | .prev i => Tail 51 (V i) (n-1)
  | .add i j => both (Tail 51 (V i)) (Tail 51 (V j)) n

def access (A L : Nat) (V : ι → Sig) (C : Pins κ) : Pins (Port ι κ) where
  pos
    | .tap d => chain A L (C.pos d) 126
    | .prev i => chain A L (store A L 128 (V i)) 254
    | .add i j => chain A L (both (store A L 128 (V i)) (store A L 128 (V j))) 126
  neg
    | .tap d => chain A L (C.neg d) 126
    | .prev i => chain A L (store A L 129 (V i)) 253
    | .add i j => chain A L (both (store A L 129 (V i)) (store A L 128 (V j))) 125

def TapPairs (L : Nat) (C : Pins κ) : Prop :=
  ∀ n, 51≤n → ∀ d, (C.neg d (atSlot L n 0) ↔ ¬C.pos d (atSlot L n 0))

theorem read_all (hl : 0<L) (ha : A≤4*L) (V : ι → Sig)
    {C : Pins κ} (hc : TapPairs L C) :
    Reads L (access A L V C) (arg L V C) := by
  intro n hn p
  cases p with
  | tap d => exact ⟨taps hl ha hn,(taps hl ha hn).trans (hc n hn d)⟩
  | prev i => exact prior hl ha hn
  | add i j => exact addition hl ha hn

theorem simulation (h : Fits s β A L b) {V : ι → Sig} {C : Pins κ}
    (hc : TapPairs L C) (B : ι → (Port ι κ → Prop) → Prop)
    (hz : ∀ n, 51≤n → ∀ i, V i n ↔ B i (arg L V C n)) (i : ι) :
    writeFirst A L b (access A L V C) (B i) = store A L 128 (V i) ∧
    writeSecond A L b (access A L V C) (B i) = store A L 129 (V i) := by
  have hl : 0<L := by have := h.hbound;omega
  have ha : A≤4*L := by have := h.ha;have := h.hl;omega
  have fit (t : Nat) :
      store A L t (fun n => B i (arg L V C n)) = store A L t (V i) := by
    funext w
    apply propext
    apply or_congr_right
    exact ⟨fun ⟨n,hn,hx,he⟩ => ⟨n,hn,(hz _ hn i).mpr hx,he⟩,
      fun ⟨n,hn,hx,he⟩ => ⟨n,hn,(hz _ hn i).mp hx,he⟩⟩
  obtain ⟨hw,hw'⟩ := write_table h (read_all hl ha V hc) (B i)
  exact ⟨hw.trans (fit _),hw'.trans (fit _)⟩

end Moving.Frame
