import XPeriodDifference

namespace FixedOctal
open StopOctal Bits

def WordBounded (L : Word → Prop) := ∃ M,∀ x,L x→x.length≤M

theorem exact_finite_words {e : Edits} {Z J c : Nat}
    {L : Word→Prop} {O : Nat→Prop} (P : Port e Z J O)
    (hc : 0<c) (hb : 65*J<Block.Q c) (hz : Z<Block.Q c) (S : Port.Selects c O L)
    (ctl : TailPeriod (fun n => NormalPlay.losing (e.rules false false) [n])) :
    TailPeriod (fun n => NormalPlay.losing (e.rules true true) [n]) ↔ WordBounded L := by
  constructor
  · intro per
    obtain ⟨B,h⟩ := selected_has_finite_difference P hc hb hz S per ctl
    refine ⟨B,?_⟩
    intro x hx
    let t := Block.index c x
    let n := Block.heap Z J t
    have p : 0<t := Block.index_pos c x
    have v := (S t p).mpr ⟨x,hx,rfl⟩
    have k := (P.marked t p).1 v
    have qr := (P.marked t p).2.2
    have diff : ¬(NormalPlay.losing (e.rules true true) [n] ↔
        NormalPlay.losing (e.rules false false) [n]) := by
      intro u
      rw [NormalPlay.single,NormalPlay.single,←P.main.correct,←P.control.correct] at u
      change P.main.label n=0 ↔ P.control.label n=0 at u
      have z : P.main.label n=0 := u.mpr qr
      change P.main.label n=4 at k
      omega
    have bn : n<B := by
      by_cases g : B≤n
      · exact False.elim (h n g diff)
      · omega
    have a := Block.encoded_heap hc P.scale_pos hb hz x
    have b : canonical n=Block.encode c Z J x := a
    have len_nat (q : Nat) : (canonical q).length≤q+1 := by
      cases q with
      | zero => decide
      | succ q =>
        unfold canonical
        simp [Nat.log2_le_self]
    have l := len_nat n
    rw [b,Block.length_encode] at l
    unfold Block.width at l
    have le := Nat.mul_le_mul_left x.length (show 1≤6*c by omega)
    rw [Nat.mul_one,Nat.mul_comm x.length] at le
    rw [Nat.mul_add] at l
    omega
  · rintro ⟨M,hm⟩
    let B := 2^((Block.encode c Z J (List.replicate M false)).length)
    have same (n : Nat) (hn : B≤n) :
        NormalPlay.losing (e.rules true true) [n] ↔ NormalPlay.losing (e.rules false false) [n] := by
      rw [P.exact_words hc hb hz S]
      refine ⟨And.left,fun h => ⟨h,?_⟩⟩
      rintro ⟨x,hx,he⟩
      have a := value_lt (Block.encode c Z J x)
      have b := congrArg value he
      rw [canonical_value] at b
      have l : (Block.encode c Z J x).length≤(Block.encode c Z J (List.replicate M false)).length := by
        rw [Block.length_encode,Block.length_encode,List.length_replicate]
        exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.add_le_add_right (hm x hx) 2)) _
      have v := Nat.pow_le_pow_right (n:=2) (by decide) l
      exact (Nat.not_lt_of_ge hn) (b ▸ Nat.lt_of_lt_of_le a v)
    obtain ⟨C,t,ht,h⟩ := ctl
    refine ⟨B+C,t,ht,?_⟩
    intro n p
    have q : B≤n := Nat.le_trans (Nat.le_add_right _ _) p
    have r : C≤n := Nat.le_trans (Nat.le_add_left _ _) p
    exact (same (n+t) (Nat.le_trans q (Nat.le_add_right _ _))).trans ((h n r).trans (same n q).symm)

end FixedOctal
