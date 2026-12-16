import MovingFrame

namespace Moving.Frame
open Moving.Early Moving.Reset Moving.Clock

variable {s β A L b n t : Nat}

/-- False selects the clock with period F delayed by F; true selects
the clock with period F+1 without a shift. -/
def clockPair (A L b f t : Nat) : Pins Unit :=
  let X := run (step A L b 2008 256 f)
  let Y := run (step A L b 2000 256 f)
  ⟨fun _ => positive A L t X Y,fun _ => negative A L t X Y⟩

def combine (c0 c1 : Pins Unit) : Pins Bool :=
  ⟨fun d => if d then c1.pos () else c0.pos (),
   fun d => if d then c1.neg () else c0.neg ()⟩

theorem combine_support {C D : Pins Unit} (hc : TapPairs L C) (hd : TapPairs L D) :
    TapPairs L (combine C D) := by
  intro n hn d
  cases d with
  | false => exact hc n hn ()
  | true => exact hd n hn ()

theorem combine_left {C D : Pins Unit} {w : Nat} : 
    (combine C D).pos false w ↔ C.pos () w := Iff.rfl

theorem combine_right {C D : Pins Unit} {w : Nat} : 
    (combine C D).pos true w ↔ D.pos () w := Iff.rfl

def inputs (A L b : Nat) : Pins Bool :=
  combine (clockPair A L b (256*L) 256) (clockPair A L b (256*L+1) 0)

private theorem pair_law (h : Fits s β A L b) {f : Nat}
    (hf : 256*L≤f ∧ f≤256*L+1) (ht : t≤256) (hn : 51≤n) :
    let C := clockPair A L b f t
    let p := train (50*(256*L)+t*L) f (atSlot L n 0)
    (C.pos () (atSlot L n 0) ↔ p) ∧ (C.neg () (atSlot L n 0) ↔ ¬p) := by
  have hl : 0<L := by have := h.hbound;omega
  obtain ⟨h1,h2⟩ := calibrated (M:=256) (f:=f) h
    (by decide) (by decide) (by decide) rfl hf
  have hw := Nat.mul_le_mul_right (256*L) (show 50≤n-1 by omega)
  exact polarities h1 h2 (fixed hl) (fixed hl) rfl (by unfold atSlot;omega) ht


private theorem signs (h : Fits s β A L b) {f : Nat}
    (hf : 256*L≤f ∧ f≤256*L+1) (ht : t≤256) : TapPairs L (clockPair A L b f t) := by
  intro n hn _
  have hx := pair_law h hf ht hn
  exact hx.2.trans (not_congr hx.1.symm)

theorem input_pairs (h : Fits s β A L b) : TapPairs L (inputs A L b) := by
  apply combine_support
  · apply signs h <;> omega
  · apply signs h <;> omega
theorem initial (h : Fits s β A L b) (hn : 51≤n) :
    (inputs A L b).pos false (atSlot L n 0) ↔ 51<n := by
  rw [inputs,combine_left]
  refine (pair_law (f:=256*L) (t:=256) h (by omega) (by decide) hn).1.trans ?_
  have hl := h.hbound
  constructor
  · rintro ⟨i,hi⟩
    by_cases he : n=51
    · subst n
      simp only [atSlot] at hi
      omega
    · omega
  · intro h0
    refine ⟨n-52,?_⟩
    unfold atSlot
    rw [show n-1=51+(n-52) by omega,Nat.add_mul]
    omega

theorem coincidence (h : Fits s β A L b) (hn : 51≤n) :
    (inputs A L b).pos true (atSlot L n 0) ↔ (n-51)%(256*L+1)=0 := by
  rw [inputs,combine_right]
  refine (pair_law (f:=256*L+1) (t:=0) h (by omega) (by decide) hn).1.trans ?_
  rw [←Input.untapped_iff]
  unfold atSlot
  have he : (n-1)*(256*L)=50*(256*L)+(n-51)*(256*L) := by
    rw [← Nat.add_mul, show 50+(n-51)=n-1 by omega]
  exact ⟨fun ⟨i,hi⟩ => ⟨i,by omega⟩,fun ⟨i,hi⟩ => ⟨i,by omega⟩⟩


/-- The first pin is on after (but not during) the initial frame; the
second pin is on when the two clocks coincide. The remaining pins are
prior-frame and sum bits of the given logical signal vector. -/
def localArg {ι : Type} (L : Nat) (V : ι → Sig) (n : Nat) : Port ι Bool → Prop
  | .tap false => 51<n
  | .tap true => (n-51)%(256*L+1)=0
  | .prev i => Tail 51 (V i) (n-1)
  | .add i j => both (Tail 51 (V i)) (Tail 51 (V j)) n

theorem correct (h : Fits s β A L b) {ι : Type} {V : ι → Sig}
    (B : ι → (Port ι Bool → Prop) → Prop)
    (hz : ∀ n, 51≤n → ∀ i, V i n ↔ B i (localArg L V n)) (i : ι) :
    writeFirst A L b (access A L V (inputs A L b)) (B i) = store A L 128 (V i) ∧
    writeSecond A L b (access A L V (inputs A L b)) (B i) = store A L 129 (V i) := by
  apply simulation h (input_pairs h) B _ i
  intro n hn j
  have hx : arg L V (inputs A L b) n = localArg L V n := by
    funext p
    apply propext
    cases p with
    | tap d =>
      cases d with
      | false => exact initial h hn
      | true => exact coincidence h hn
    | prev _ => exact Iff.rfl
    | add _ _ => exact Iff.rfl
  rw [hx]
  exact hz n hn j


end Moving.Frame
