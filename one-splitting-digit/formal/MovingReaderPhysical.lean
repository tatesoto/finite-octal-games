import MovingReaderTruth

/-! Physical storage samples, not just abstract power signals, recover
the pair on the arithmetic line from a finite prefix. -/
namespace Moving.Reader
open Moving.Early Moving.Frame

def packet (L : Nat) (X : Key → Sig) (t z : Nat) :=
  z<256 ∧ ∀ j : Fin 8, X (.lane j) (atSlot L (OneBit.boundary t) 128) ↔
    z.testBit j.val=true

def prefixOf (L : Nat) (X : Key → Sig) (a : Nat → Nat) (k : Nat) :=
  ∀ i, i<k → packet L X (i+1) (a i)

variable {s β A L b n t z : Nat} {X Y : Key → Sig}

theorem packet_eq (h : Fits s β A L b) (e : System.Physical A L b table X Y) :
    packet L X t z ↔ OneBit.Read OneBit.powers (OneBit.phase (256*L)) t z := by
  have ht : 51≤OneBit.boundary t := by rw [OneBit.boundary_time];exact Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  apply and_congr_right
  intro _
  constructor
  · intro v i hi
    exact (stored h e (.lane ⟨i,hi⟩) ht).1.symm.trans (v ⟨i,hi⟩)
  · intro v j
    exact (stored h e (.lane j) ht).1.trans (v j.val j.isLt)

theorem byte (h : Fits s β A L b) (e : System.Physical A L b table X Y)
    (ht : 1≤t) :
    packet L X t z ↔ z=Input.prefixValue (256*L+1) t%256 := by
  rw [packet_eq h e]
  exact OneBit.word (by omega) (fun _ _ => Iff.rfl) ht

theorem prefix_eq (h : Fits s β A L b) (e : System.Physical A L b table X Y)
    (a : Nat → Nat) (k : Nat) :
    prefixOf L X a k ↔
      OneBit.Reads OneBit.powers (OneBit.phase (256*L)) a k :=
  ⟨fun q i hi => (packet_eq h e).mp (q i hi),
    fun q i hi => (packet_eq h e).mpr (q i hi)⟩

theorem aligned {a : Parameters} {s : Nat}
    (hm : a.M=256) (hb : 1<a.beta) (hf : Clock.Fits a s) :
    Fits s a.beta (27*s) (Clock.widths a s) (Clock.pad a) := by
  have e := Clock.aligned (r:=0) hm hb hf
  rw [Parameters.W,Clock.width_mul,Clock.copies,hm] at e
  exact e

def Receives (G : Line) (m x L : Nat) (X : Key → Sig) :=
    (∃ a, ∀ k, prefixOf L X a k) ∧
    (∃ k, ∀ a, prefixOf L X a k → OneBit.decode? G a k=some (m,x)) ∧
    ∀ k a, prefixOf L X a k → ∀ z, OneBit.decode? G a k=some z → z=(m,x)

theorem receives {G : Line} {m x : Nat} (hm : G.a.M=256) (hb : 1<G.a.beta)
    (hf : Clock.Fits G.a (G.s (code m x)))
    (e : System.Physical (27*G.s (code m x))
      (Clock.widths G.a (G.s (code m x))) (Clock.pad G.a) table X Y) :
    Receives G m x (Clock.widths G.a (G.s (code m x))) X := by
  let s := G.s (code m x)
  have he := prefix_eq (aligned hm hb hf) e
  have hq : G.a.F s=256*Clock.widths G.a s := by rw [Clock.width_mul,hm]
  have hc := (OneBit.clock hm hb hf _).mpr (congrArg OneBit.phase hq.symm)
  obtain ⟨⟨a,ha⟩,⟨k,hk⟩,hs⟩ := OneBit.correct hm hb hf hc
  exact ⟨⟨a,fun i => (he a i).mpr (ha i)⟩,
    ⟨k,fun u hu => hk OneBit.powers u (fun _ _ => Iff.rfl) ((he _ _).mp hu)⟩,
    fun j u hu => hs j OneBit.powers u (fun _ _ => Iff.rfl) ((he _ _).mp hu)⟩

/-- The table and its register list do not depend on m or x. The
physical solution is supplied by the delayed NOR equations themselves. -/
theorem decode {G : Line} {m x : Nat} (hm : G.a.M=256) (hb : 1<G.a.beta)
    (hf : Clock.Fits G.a (G.s (code m x))) :
    ∃ X Y, System.Physical (27*G.s (code m x)) (Clock.widths G.a (G.s (code m x)))
      (Clock.pad G.a) table X Y ∧
      Receives G m x (Clock.widths G.a (G.s (code m x))) X := by
  have h := aligned hm hb hf
  have hp := System.physical h (System.logical _ table)
  exact ⟨_,_,hp,receives hm hb hf hp⟩

end Moving.Reader
