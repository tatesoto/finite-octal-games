import MovingReaderMask

/-! After a halt all the reader's grid signals are finite. Only the
one-bit clock continues. Before the halt every available prefix decodes
exactly as in the stand-alone reader. -/
namespace Moving.Reader
open Moving.Early Moving.Frame

variable {ι : Type} {L A b s β : Nat} {B : System.Table ι} {x : Key → ι}
  {S T : ι} {V : ι → Sig} {X Y : ι → Sig}

def Seen (H : Sig) := ∃ i, 51≤i ∧ H i

theorem halted (hl : 0<L) (c : InTable B x S T) (e : System.Logic L B V)
    (he : Seen (V S)) (i : Key) : Per (V (x i)) (256*L+1) := by
  obtain ⟨j,hj,hu⟩ := he
  have end_at (n : Nat) (hn : j+51≤n) : ¬Clear (V S) n := fun h => h ⟨j,hj,hu,hn⟩
  refine ⟨by omega,j+51,?_⟩
  intro n hn
  apply propext
  rw [masked hl c e n,masked hl c e (n+_)]
  by_cases bit : i=.bit
  · subst i
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (show 51≤n by omega)
    rw [Nat.add_assoc,bit_at,bit_at,OneBit.phase,OneBit.phase,Nat.add_mod_right]
    simp
  · simp [bit,end_at n hn,end_at (n+(256*L+1)) (by omega)]

theorem never (hl : 0<L) (c : InTable B x S T) (e : System.Logic L B V)
    (he : ¬Seen (V S)) : V (x (.pos 0))=fun n => ∃ r : Nat, 51*16^r=n := by
  funext n
  apply propext
  have hn : Clear (V S) n := fun ⟨i,hi,hv,_⟩ => he ⟨i,hi,hv⟩
  rw [masked hl c e n,and_iff_right (Or.inr hn),value]
  constructor
  · rintro ⟨k,hk,rfl⟩
    change k%4=0 at hk
    obtain ⟨r,rfl⟩ := Nat.dvd_of_mod_eq_zero hk
    exact ⟨r,by rw [PowFilter.atom,Nat.pow_mul]⟩
  · rintro ⟨r,rfl⟩
    exact ⟨4*r,Nat.mul_mod_right _ _,by rw [PowFilter.atom,Nat.pow_mul]⟩

theorem observed_prefix (h : Fits s β A L b) (c : InTable B x S T)
    (e : System.Physical A L b B X Y) {k : Nat}
    (hk : Clear (System.evolve L B S) (OneBit.boundary k)) (a : Nat → Nat) :
    prefixOf L (fun i => X (x i)) a k ↔
      OneBit.Reads OneBit.powers (OneBit.phase (256*L)) a k := by
  apply forall_congr'
  intro i
  apply imp_congr_right
  intro hi
  have lo : 51≤OneBit.boundary (i+1) := by
    rw [OneBit.boundary_time]
    exact Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  have le : OneBit.boundary (i+1) ≤ OneBit.boundary k := by
    rw [OneBit.boundary_time,OneBit.boundary_time]
    exact Nat.mul_le_mul_left _ (Nat.add_le_add_right
      (Nat.pow_le_pow_of_le (by decide : 1<(256:Nat)) hi) _)
  have same (j : Fin 8) : X (x (.lane j)) (atSlot L (OneBit.boundary (i+1)) 128) ↔
      value L (.lane j) (OneBit.boundary (i+1)) :=
    (at_clock h c e _ lo _).trans (and_iff_right (Or.inr (hk.down le)))
  apply and_congr_right
  intro _
  exact ⟨fun v j hj => (same ⟨j,hj⟩).symm.trans (v _),
    fun v j => (same j).trans (v _ j.isLt)⟩

theorem before_stop {G : Line} {m n : Nat} (hm : G.a.M=256) (hb : 1<G.a.beta)
    (hf : Clock.Fits G.a (G.s (code m n)))
    (c : InTable B x S T)
    (e : System.Physical (27*G.s (code m n))
      (Clock.widths G.a (G.s (code m n))) (Clock.pad G.a) B X Y) :
    let L := Clock.widths G.a (G.s (code m n))
    let ok := fun k => Clear (System.evolve L B S) (OneBit.boundary k)
    let reads := fun a k => prefixOf L (fun i => X (x i)) a k
    (∃ a, ∀ k, ok k → reads a k) ∧
    (∃ k, ok k → ∀ a, reads a k → OneBit.decode? G a k=some (m,n)) ∧
    ∀ k, ok k → ∀ a, reads a k → ∀ z, OneBit.decode? G a k=some z → z=(m,n) := by
  have h := aligned hm hb hf
  have hq := Clock.width_mul G.a (G.s (code m n))
  rw [hm] at hq
  have hc := (OneBit.clock hm hb hf _).mpr (congrArg OneBit.phase hq.symm)
  obtain ⟨⟨a,ha⟩,⟨k,hk⟩,hs⟩ := OneBit.correct hm hb hf hc
  exact ⟨⟨a,fun i hi => (observed_prefix h c e hi a).mpr (ha i)⟩,
    ⟨k,fun h1 u hu => hk OneBit.powers u (fun _ _ => Iff.rfl)
       ((observed_prefix h c e h1 _).mp hu)⟩,
    fun j h1 u hu => hs j OneBit.powers u (fun _ _ => Iff.rfl)
       ((observed_prefix h c e h1 _).mp hu)⟩

end Moving.Reader
