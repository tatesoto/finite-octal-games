import ShortRead
import XReadout

/-! Translate an aligned physical output stream into all of the heap
    statements of the readout interface, with no omitted prefix. -/
namespace FixedOctal.Board

open Octal.Binary.Short Octal.Binary.Short.Board Octal.Binary.Short.Board.Literal
open Octal.Binary.Short.Board.Timing.Numerical
open StopOctal

variable {w n k t : Nat} {S : Signals w} {O : Nat → Prop}

def outputZ (w : Nat) := (addr w (outputSite w)).toNat
def outputJ (w : Nat) := (origin w*cent (4*n₀ w+47)).toNat
def Aligned (S : Signals w) (O : Nat → Prop) :=
  ∀ k : Nat, S.on (outputSite w) k=true ↔ ∃ t : Nat, 0<t ∧ k=(origin w).toNat*(t-1) ∧ O t

theorem z_cast (w : Nat) : (outputZ w:Int)=addr w (outputSite w) := by
  have q := (base_range w (outputSite w) (siteZ_legal w)).1
  have := (frame w).scale
  exact Int.toNat_of_nonneg (by omega)

theorem j_cast (w : Nat) : ((4*outputJ w:Nat):Int)=origin w*(layout w).C := by
  have s := span_radix w
  have := (frame w).scale
  have a := origin_size w
  have p := Int.mul_nonneg (by omega : 0≤origin w) (by omega : 0≤cent (4*n₀ w+47))
  rw [outputJ,Int.natCast_mul,Int.toNat_of_nonneg p,s]
  change 4*(origin w*cent (4*n₀ w+47))=_
  ac_rfl

theorem output_constants (w : Nat) :
    0<outputZ w ∧ 0<outputJ w ∧ outputZ w<4*outputJ w := by
  have q := base_range w (outputSite w) (siteZ_legal w)
  have e : addr w (outputSite w)<origin w*(layout w).C := q.2
  have := (frame w).scale
  have := z_cast w
  have := j_cast w
  omega

theorem scaled_heap (w t : Nat) :
    (Block.heap (outputZ w) (outputJ w) t:Int)=addr w (outputSite w)+
      Direct.base w ((origin w).toNat*(t-1)) := by
  have a := origin_size w
  rw [Block.heap,Int.natCast_add,Int.natCast_mul,z_cast,j_cast,Direct.base,
      Int.natCast_mul,Int.toNat_of_nonneg (by omega : 0≤origin w)]
  ac_rfl

theorem Aligned.on_mark (h : Aligned S O) (ht : 0<t) :
    S.on (outputSite w) ((origin w).toNat*(t-1))=true ↔ O t := by
  rw [h]
  constructor
  · rintro ⟨x,hx,e,p⟩
    have a := origin_size w
    have q := Nat.eq_of_mul_eq_mul_left (by omega : 0<(origin w).toNat) e
    exact (show x=t by omega) ▸ p
  · exact fun p => ⟨t,ht,rfl,p⟩

theorem Aligned.marked (h : Aligned S O) (t : Nat) (ht : 0<t) :
    (O t → lab S (Block.heap (outputZ w) (outputJ w) t)=4) ∧
    (¬O t → lab S (Block.heap (outputZ w) (outputJ w) t)=0) ∧
    raw w (Block.heap (outputZ w) (outputJ w) t)=0 := by
  obtain ⟨a,b⟩ := output_at S (scaled_heap w t)
  rw [a]
  exact ⟨fun p => ite_eq_left ((h.on_mark ht).mpr p),
    fun p => ite_eq_right (mt (h.on_mark ht).mp p),b⟩

theorem Aligned.compare (h : Aligned S O) (n : Nat) :
    lab S n=0 ↔ raw w n=0 ∧ ¬∃ t : Nat,0<t ∧
      n=Block.heap (outputZ w) (outputJ w) t ∧ O t := by
  rw [output_comparison]
  apply and_congr_right
  intro _
  apply not_congr
  constructor
  · rintro ⟨k,e,r⟩
    obtain ⟨t,ht,q,p⟩ := (h k).mp r
    refine ⟨t,ht,Int.ofNat_inj.mp ?_,p⟩
    rw [e,q,scaled_heap]
  · rintro ⟨t,ht,e,p⟩
    exact ⟨_,by rw [e]; exact scaled_heap w t,(h.on_mark ht).mpr p⟩

def verifiedSheet {R : Rules} (f : Nat → Nat) (e : f=game R) : Edits.Sheet R where
  label := f
  misses n := by rw [e]; exact (game_spec R n).1
  fills n := by rw [e]; exact (game_spec R n).2

noncomputable def physicalPort (D : CircuitPins w) (c : Clock w) (S : Signals w)
    (O : Nat → Prop) (e : lab S=game ((D.board c true).rules true)) (h : Aligned S O) :
    FixedOctal.Port (D.edit c) (outputZ w) (outputJ w) O where
  scale_pos := (output_constants w).2.1
  main := verifiedSheet (lab S) e
  control := verifiedSheet (raw w) (raw_game (D.board c false))
  marked := h.marked
  outside n u := by
    change lab S n=0 ↔ raw w n=0
    rw [h.compare n]
    exact ⟨And.left,fun z => ⟨z,fun ⟨t,p,a,_⟩ => u ⟨t,p,a⟩⟩⟩

theorem split_deleted (D : CircuitPins w) (c : Clock w) (b : Bool) :
    game ((D.edit c).rules b false)=raw w :=
  (raw_game (D.board c b)).symm

theorem no_output (W : Wires w) (e : lab S=game (W.rules true))
    (none : ∀ k, S.on (outputSite w) k=false) (n : Nat) :
    game (W.rules true) n=0 ↔ raw w n=0 := by
  rw [←e,output_comparison]
  simp [none]

end FixedOctal.Board
