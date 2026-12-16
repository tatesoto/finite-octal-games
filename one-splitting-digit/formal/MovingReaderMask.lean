import MovingReaderPhysical

/-! The same finite reader can be included in a larger table. The
program may stop every channel made out of grid points while keeping
the one-bit clock alive. The observation at the stop itself survives. -/
namespace Moving.Reader
open Moving.Early Moving.Frame

def Clear (H : Sig) (n : Nat) := ¬∃ i, 51≤i ∧ H i ∧ i+51≤n

theorem Clear.down {H : Sig} {n m : Nat} (h : Clear H n) (e : m≤n) : Clear H m :=
  fun ⟨i,hi,hx,hu⟩ => h ⟨i,hi,hx,Nat.le_trans hu e⟩

variable {ι : Type} {L A b s β : Nat} {B : System.Table ι} {x : Key → ι}
  {S T : ι} {V : ι → Sig}

def rename (x : Key → ι) (y : Port ι Bool → Prop) : Pins
  | .tap d => y (.tap d)
  | .prev i => y (.prev (x i))
  | .add i j => y (.add (x i) (x j))

/-- S is the stop bit. T is true at every logical time from 51 on.
This specifies rows of a Boolean table, not the trajectory they generate. -/
structure InTable (B : System.Table ι) (x : Key → ι) (S T : ι) : Prop where
  bg : ∀ y, B T y
  row : ∀ i y, B (x i) y ↔ (i=.bit ∨ ¬y (.add S T)) ∧ table i (rename x y)

theorem opened (c : InTable B x S T) (e : System.Logic L B V) (n : Nat) :
    (¬localArg L V n (.add S T)) ↔ Clear (V S) n := by
  apply not_congr
  constructor
  · rintro ⟨i,j,⟨hi,hx⟩,⟨hj,_⟩,he⟩
    exact ⟨i,hi,hx,by omega⟩
  · rintro ⟨i,hi,hx,hu⟩
    exact ⟨i,n-i,⟨hi,hx⟩,⟨by omega,(e _ _).mpr ⟨by omega,c.bg _⟩⟩,by omega⟩

theorem past {n : Nat} (eq : ∀ m, m<n → ∀ i, V (x i) m ↔ value L i m) :
    rename x (localArg L V n)=pins L n := by
  funext q
  apply propext
  cases q with
  | tap d => cases d <;> exact Iff.rfl
  | prev i =>
    exact and_congr_right (fun h => eq _ (by omega) i)
  | add i j =>
    constructor
    · rintro ⟨a,d,⟨ha,hu⟩,⟨hd,hv⟩,he⟩
      exact ⟨a,d,⟨ha,(eq a (by omega) i).mp hu⟩,⟨hd,(eq d (by omega) j).mp hv⟩,he⟩
    · rintro ⟨a,d,⟨ha,hu⟩,⟨hd,hv⟩,he⟩
      exact ⟨a,d,⟨ha,(eq a (by omega) i).mpr hu⟩,⟨hd,(eq d (by omega) j).mpr hv⟩,he⟩

theorem masked (hl : 0<L) (c : InTable B x S T) (e : System.Logic L B V)
    (n : Nat) (i : Key) :
    V (x i) n ↔ (i=.bit ∨ Clear (V S) n) ∧ value L i n := by
  induction n using Nat.strongRecOn generalizing i with
  | ind n ih =>
    rw [e,c.row,opened c e]
    by_cases hn : 51≤n
    · rw [and_iff_right hn]
      apply and_congr_right
      intro act
      rw [agrees hl hn i]
      rcases act with rfl|openNow
      · change (¬(n-51)%(256*L+1)=0 ∧ ¬Tail 51 (V (x .bit)) (n-1)) ↔
          (¬(n-51)%(256*L+1)=0 ∧ ¬Tail 51 (value L .bit) (n-1))
        simp only [Tail,ih (n-1) (by omega) .bit,true_or,true_and]
      · have eq := past (L:=L) (x:=x) (V:=V) (n:=n) (fun m hm j => by
          rw [ih m hm j,or_iff_right_iff_imp.mpr (fun _ =>
            openNow.down (Nat.le_of_lt hm)),and_iff_right (openNow.down (Nat.le_of_lt hm))])
        rw [eq]
    · exact iff_of_false (fun h => hn h.1) (fun h => hn (late i h.2))

theorem at_clock (h : Fits s β A L b) (c : InTable B x S T)
    {X Y : ι → Sig} (e : System.Physical A L b B X Y)
    (n : Nat) (hn : 51≤n) (i : Key) :
    X (x i) (atSlot L n 128) ↔
      (i=.bit ∨ Clear (System.evolve L B S) n) ∧ value L i n := by
  have hl : 0<L := by have := h.hbound;omega
  have ha : A≤4*L := by have := h.ha;have := h.hl;omega
  rw [((System.solution h).mp e).1,System.copy,store_read hl ha (by omega),
    Tail,and_iff_right hn,masked hl c (System.logical L B)]

end Moving.Reader
