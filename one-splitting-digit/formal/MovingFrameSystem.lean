import MovingTap

/-!
Causal solvability of both the logical and the delayed equations in Appendix D.4.
A finite index type gives a finite truth table. The results are extensional on
signals; no complexity or finite-game compilation statement is made here.
-/
namespace Moving.Frame.System
open Moving.Early Moving.Reset Moving.Clock

variable {ι : Type} {A L b s β n : Nat}
abbrev Table (ι : Type) := ι → (Port ι Bool → Prop) → Prop
abbrev Channels (ι : Type) := ι → Sig


def evolve (L : Nat) (B : Table ι) (i : ι) (n : Nat) : Prop :=
  51≤n ∧ B i (localArg L (fun j t => if _ : t<n then evolve L B j t else False) n)
termination_by n

def Logic (L : Nat) (B : Table ι) (V : Channels ι) :=
  ∀ i n, V i n ↔ 51≤n ∧ B i (localArg L V n)

variable {B : Table ι} {V U : Channels ι}

private theorem earlier (hn : 51≤n) (h : ∀ i t, t<n → (V i t ↔ U i t)) :
    localArg L V n = localArg L U n := by
  funext p
  apply propext
  cases p with
  | tap d => cases d <;> exact Iff.rfl
  | prev i => exact and_congr_right (fun _ => h i _ (by omega))
  | add i j =>
    constructor
    · rintro ⟨a,b,⟨h₁,h₂⟩,⟨h₃,h₄⟩,he⟩
      exact ⟨a,b,⟨h₁,(h i _ (by omega)).mp h₂⟩,⟨h₃,(h j _ (by omega)).mp h₄⟩,he⟩
    · rintro ⟨a,b,⟨h₁,h₂⟩,⟨h₃,h₄⟩,he⟩
      exact ⟨a,b,⟨h₁,(h i _ (by omega)).mpr h₂⟩,⟨h₃,(h j _ (by omega)).mpr h₄⟩,he⟩

theorem logical (L : Nat) (B : Table ι) : Logic L B (evolve L B) := by
  intro i n
  rw [evolve]
  apply and_congr_right
  intro hn
  apply iff_of_eq
  apply congrArg (B i)
  exact earlier hn (fun _ _ he => by simp only [dite_eq_left he])

theorem logical_unique (h : Logic L B V) : V=evolve L B := by
  funext i n
  induction n using Nat.strongRecOn generalizing i with
  | ind n ih =>
    apply propext
    rw [h i n,logical L B i n]
    apply and_congr_right
    intro hn
    apply iff_of_eq
    apply congrArg (B i)
    exact earlier hn (fun j t ht => iff_of_eq (ih t ht j))


/-- X,Y are the *unknown* physical storage outputs; the pins read from
both outputs without presupposing any mask or support formula. -/
def wires (A L b : Nat) (X Y : Channels ι) : Pins (Port ι Bool) where
  pos
    | .tap d => chain A L ((inputs A L b).pos d) 126
    | .prev i => chain A L (X i) 254
    | .add i j => chain A L (both (X i) (X j)) 126
  neg
    | .tap d => chain A L ((inputs A L b).neg d) 126
    | .prev i => chain A L (Y i) 253
    | .add i j => chain A L (both (Y i) (X j)) 125

def Physical (A L b : Nat) (B : Table ι) (X Y : Channels ι) : Prop :=
  ∀ i, writeFirst A L b (wires A L b X Y) (B i) = X i ∧
       writeSecond A L b (wires A L b X Y) (B i) = Y i

def copy (A L t : Nat) (V : Channels ι) : Channels ι := fun i => store A L t (V i)

private theorem pins_ext {P D : Pins ι} (hp : P.pos=D.pos) (hn : P.neg=D.neg) : P=D := by
  cases P
  cases D
  congr

theorem physical (h : Fits s β A L b) (he : Logic L B V) :
    Physical A L b B (copy A L 128 V) (copy A L 129 V) := by
  have hx : wires A L b (copy A L 128 V) (copy A L 129 V) =
      access A L V (inputs A L b) := by
    apply pins_ext
    · funext p
      cases p <;> rfl
    · funext p
      cases p <;> rfl
  intro i
  rw [hx]
  exact correct h B (fun n hn j => (he j n).trans (and_iff_right hn)) i

variable {X Y Z T : Sig}
def Past (n : Nat) (X Y : Sig) := ∀ i, i<n → (X i ↔ Y i)

private theorem neg_eq (hl : 0<L) (h : Past n X Y) :
    neg A L X n ↔ neg A L Y n := by
  apply and_congr_right
  intro _
  apply not_congr
  exact ⟨fun ⟨i,hx,hi⟩ => ⟨i,(h i (by omega)).mp hx,hi⟩,
         fun ⟨i,hy,hi⟩ => ⟨i,(h i (by omega)).mpr hy,hi⟩⟩

theorem Past.negate (hl : 0<L) (h : Past n X Y) :
    Past n (neg A L X) (neg A L Y) :=
  fun _ _ => neg_eq hl (fun j _ => h j (by omega))

theorem Past.negations (hl : 0<L) (h : Past n X Y) (k : Nat) :
    Past n (chain A L X k) (chain A L Y k) := by
  induction k with
  | zero => exact h
  | succ k ih => exact ih.negate hl

theorem Past.sums (h : Past n X Y) (h' : Past n Z T) :
    Past n (both X Z) (both Y T) := by
  intro i hi
  exact ⟨fun ⟨a,b,ha,hb,he⟩ => ⟨a,b,(h a (by omega)).mp ha,(h' b (by omega)).mp hb,he⟩,
         fun ⟨a,b,ha,hb,he⟩ => ⟨a,b,(h a (by omega)).mpr ha,(h' b (by omega)).mpr hb,he⟩⟩

private theorem masked_eq (hl : 0<L) (h : Past n X Y) (t : Nat) :
    Masked A L b t X n ↔ Masked A L b t Y n := by
  apply and_congr_left
  intro _
  apply and_congr_left
  intro _
  exact neg_eq hl (fun i hi => or_congr_right (h i hi))

def PinPast (n : Nat) (P D : Pins ι) :=
  ∀ i, Past n (P.pos i) (D.pos i) ∧ Past n (P.neg i) (D.neg i)

private theorem rows_eq {P D : Pins ι} (hl : 0<L) (h : PinPast n P D)
    (f : (ι → Prop) → Prop) : Past n (rows A L P f) (rows A L D f) := by
  have hx (r : ι → Prop) : Past n (row A L P r) (row A L D r) := by
    apply Past.negate hl
    intro m hm
    apply exists_congr
    intro i
    exact or_congr (and_congr_right (fun _ => (h i).1 m hm))
                   (and_congr_right (fun _ => (h i).2 m hm))
  intro m hm
  exact exists_congr fun r => and_congr_right (fun _ => hx r m hm)

variable {P P' D D' : Channels ι}

private theorem wired_eq (hl : 0<L)
    (hp : ∀i, Past n (P i) (P' i)) (hd : ∀i, Past n (D i) (D' i)) :
    PinPast n (wires A L b P D) (wires A L b P' D') := by
  intro p
  cases p with
  | tap d => exact ⟨fun _ _ => Iff.rfl,fun _ _ => Iff.rfl⟩
  | prev i => exact ⟨(hp i).negations hl _,(hd i).negations hl _⟩
  | add i j =>
    exact ⟨((hp i).sums (hp j)).negations hl _,((hd i).sums (hp j)).negations hl _⟩

theorem physical_unique (hl : 0<L) (h : Physical A L b B P D)
    (h' : Physical A L b B P' D') : P=P' ∧ D=D' := by
  have hx (n : Nat) (i : ι) : (P i n ↔ P' i n) ∧ (D i n ↔ D' i n) := by
    induction n using Nat.strongRecOn generalizing i with
    | ind n ih =>
      have hp : PinPast n (wires A L b P D) (wires A L b P' D') :=
        wired_eq hl (fun j t ht => (ih t ht j).1) (fun j t ht => (ih t ht j).2)
      rw [←(h i).1,←(h i).2,←(h' i).1,←(h' i).2]
      exact ⟨masked_eq hl (rows_eq hl hp _) _,masked_eq hl ((rows_eq hl hp _).negate hl) _⟩
  exact ⟨funext (fun i => funext fun n => propext (hx n i).1),
         funext (fun i => funext fun n => propext (hx n i).2)⟩

theorem solution (h : Fits s β A L b) :
    Physical A L b B P D ↔
      P=copy A L 128 (evolve L B) ∧ D=copy A L 129 (evolve L B) := by
  have hr := physical h (logical L B)
  exact ⟨fun hp => physical_unique (by have := h.hbound;omega) hp hr,
    fun ⟨e,f⟩ => e.symm ▸ f.symm ▸ hr⟩


end Moving.Frame.System
