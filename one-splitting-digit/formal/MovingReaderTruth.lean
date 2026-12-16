import MovingReader

/-! Exact solution of the 23-register reader, independent of the
number of bytes the downstream computation elects to inspect. -/
namespace Moving.Reader
open Moving.Early Moving.Frame Moving.PowFilter

variable {s β A L b n : Nat}

theorem bit_at (L k : Nat) :
    value L .bit (51+k) ↔ OneBit.phase (256*L) k=1 := by
  constructor
  · rintro ⟨i,hi,e⟩
    exact (show i=k by omega) ▸ hi
  · exact fun h => ⟨k,h,Nat.add_comm _ _⟩

theorem bit (hl : 0<L) (hn : 51≤n) :
    value L .bit n ↔ table .bit (pins L n) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hn
  simp only [bit_at,table,pins,localArg,Nat.add_sub_cancel_left]
  have e : OneBit.Flip (fun i => i%(256*L+1)=0) (OneBit.phase (256*L)) :=
    (OneBit.oscillator (by omega : 0<256*L) (fun _ => Iff.rfl) _).mpr rfl
  cases k with
  | zero =>
    have := e.1
    simp [this]
  | succ k =>
    rw [show 51+(k+1)-1=51+k by omega,trimmed L .bit,bit_at]
    by_cases h : (k+1)%(256*L+1)=0
    · simp [h,(e.2 k).1 h]
    · have hm : OneBit.phase (256*L) k≤1 := by unfold OneBit.phase;omega
      rw [(e.2 k).2 h]
      omega

theorem line (L n : Nat) (i : Fin 8) :
    value L (.lane i) n ↔ table (.lane i) (pins L n) := by
  rcases i with ⟨k,hk⟩
  cases k with
  | zero =>
    simp only [value,table,add,read,ite_true,shift,OneBit.lane,OneBit.H]
  | succ k =>
    simp only [value,table,add,read,Nat.succ_ne_zero,ite_false,Nat.add_sub_cancel,shift,
      OneBit.lane,OneBit.H]

theorem agrees (hl : 0<L) (hn : 51≤n) (i : Key) :
    value L i n ↔ table i (pins L n) := by
  cases i with
  | one => change n=51 ↔ ¬51<n;omega
  | two => simp only [value,table,add,singleton]
  | three => simp only [value,table,add,singleton]
  | four => simp only [value,table,add,singleton]
  | candidate => exact (pair (L:=L) (n:=n) 0).symm
  | powers => exact (gathered hn).symm
  | bit => exact bit hl hn
  | pos i => exact (positive hn i).symm
  | bad i =>
    simp only [value,table,pair,mixed_iff]
    exact (partition (by decide : 0<51) i.isLt n).2
  | lane i => exact line _ _ _

theorem solves (hl : 0<L) : System.Logic L table (value L) := by
  intro i n
  exact ⟨fun e => ⟨late i e,(agrees hl (late i e) i).mp e⟩,
    fun e => (agrees hl e.1 i).mpr e.2⟩

theorem universal (hl : 0<L) : System.evolve L table=value L :=
  (System.logical_unique (solves hl)).symm

variable {X Y : Key → Sig}

theorem signals (h : Fits s β A L b) :
    System.Physical A L b table X Y ↔
      X=System.copy A L 128 (value L) ∧ Y=System.copy A L 129 (value L) := by
  rw [System.solution h,universal (by have := h.hbound;omega)]

theorem stored (h : Fits s β A L b) (e : System.Physical A L b table X Y)
    (i : Key) (hn : 51≤n) :
    (X i (atSlot L n 128) ↔ value L i n) ∧
    (Y i (atSlot L n 129) ↔ value L i n) := by
  have hl : 0<L := by have := h.hbound;omega
  have ha : A≤4*L := by have := h.ha;have := h.hl;omega
  obtain ⟨rfl,rfl⟩ := (signals h).mp e
  exact ⟨(store_read hl ha (by omega)).trans (and_iff_right hn),
    (store_read hl ha (by omega)).trans (and_iff_right hn)⟩

end Moving.Reader
