import XDFAChunk
import XDFASuffix
import XDFAControl

namespace FixedOctal.FiniteRead
open Bits StopOctal

theorem replace {L K : Word→Prop} (h : ∀w,L w↔K w) (r : Regular L) : Regular K := by
  obtain ⟨D,p⟩ := r
  exact ⟨D,fun w => (p w).trans (h w)⟩

theorem unfiltered : Regular (fun _ => True) := by
  exact ⟨{toCarrier:=fincar 1,start:=0,step:=fun q _ => q,yes:=fun _ => True},fun _ => Iff.rfl⟩

theorem framed_image_regular {L : Word→Prop} {c J : Nat} (hc : 0<c) (hj : 0<J)
    (hb : 65*J<Block.Q c) (Z : Nat) (r : Regular L) :
    Regular (fun w => ∃x,L x ∧ w=Block.encode c Z J x) := by
  have q := uniform_image r (h:=Block.block c J) (by unfold Block.width;omega)
    (fun b => padded_length _ _) (Block.distinct_blocks hj hb)
  have s := suffix_closed q (padded (Block.width c) J++padded (Block.width c) Z)
  have p := prefix_closed s (canonical (21*J))
  apply replace (r:=p)
  intro w
  constructor
  · rintro ⟨u,rfl,v,rfl,t,h,rfl⟩
    exact ⟨t,h,by simp [Block.encode,List.append_assoc]⟩
  · rintro ⟨x,h,rfl⟩
    refine ⟨_,?_,_,rfl,x,h,rfl⟩
    simp [Block.encode,List.append_assoc]

theorem encoding_regular {c J : Nat} (hc : 0<c) (hj : 0<J)
    (hb : 65*J<Block.Q c) (Z : Nat) :
    Regular (fun w => ∃x,w=Block.encode c Z J x) := by
  apply replace (r:=framed_image_regular hc hj hb Z unfiltered)
  simp

theorem control_regular {R : Rules} (h : TailPeriod (fun n=>NormalPlay.losing R [n])) :
    Regular (Wins R) := by
  apply replace (r:=boolean_closed (fun A B=>A ∧ ¬B) canonical_regular (periodic_number_regular h))
  intro w
  rfl

theorem regular_iff {e : Edits} {Z J c : Nat} {O : Nat→Prop} {L : Word→Prop}
    (p : Port e Z J O) (hc : 0<c) (hb : 65*J<Block.Q c) (hz : Z<Block.Q c)
    (h : Port.Selects c O L)
    (ctl : TailPeriod (fun n=>NormalPlay.losing (e.rules false false) [n])) :
    Regular (Wins (e.rules true true)) ↔ Regular L := by
  refine ⟨inverse_octal_win p hc hb hz h, fun r => ?_⟩
  have r' := framed_image_regular hc p.scale_pos hb Z r
  have rc := periodic_number_regular ctl
  apply replace (r:=boolean_closed (·∧·) canonical_regular (boolean_closed (fun A B=>¬(A ∧ ¬B)) rc r'))
  intro w
  unfold Wins
  rw [p.exact_words hc hb hz h]
  constructor
  · rintro ⟨v,e⟩
    exact ⟨v,by rwa [←v]⟩
  · rintro ⟨v,e⟩
    exact ⟨v,by rwa [←v] at e⟩

end FixedOctal.FiniteRead

