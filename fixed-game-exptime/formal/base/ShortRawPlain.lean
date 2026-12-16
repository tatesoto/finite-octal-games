import ShortRaw

/-! The control window away from retained columns, and the complete
    prelude (the long even step may not yet be legal). -/
namespace FixedOctal.Board

open Octal.Binary.Short Octal.Binary.Short.Board Octal.Binary.Short.Board.Literal
open Octal.Binary.Short.Board.Timing Numerical
open Moving.Bands (Hook Window)

variable {w n k : Nat}

def Tame (w n : Nat) : Prop := n≤Wires.long w ∨ ¬Kept w n

theorem before_long {S : Signals w} (hn : n≤Wires.long w) :
    lab S n = low w n ∧ ¬Center w n ∧ (EarlyQ w n ↔ col w n=crownCol w) := by
  have b := (frame w).scale
  have r := (layout w).rpos
  have t := split_bounds w
  have m : (Wires.long w:Int)=periodIndex w*(layout w).R := Int.toNat_of_nonneg (by omega)
  refine ⟨?_,?_,earlyQ_col,?_⟩
  · apply (paint S (low w) (low_lt w) (low_par w)).unmarked
    rintro ⟨z,hz⟩
    have := (paint S (low w) (low_lt w) (low_par w)).high_past hz
    omega
  · rintro ⟨z,i,hz,_,hi,e⟩
    have := (timed w z hz).base (frame w)
    have u := Int.mul_le_mul_of_nonneg_right hi (by omega : 0≤(layout w).C)
    rw [Int.one_mul] at u
    omega
  · intro u
    obtain ⟨i,he⟩ := crown_rail u
    refine ⟨i,?_,he⟩
    apply Int.lt_of_not_ge
    intro low
    have tmp := Int.mul_le_mul_of_nonneg_right low (Int.le_of_lt r)
    rw [←span] at tmp
    have := (crown_bounds w).1
    omega

theorem tame_formula (h : Tame w n) (p : 0<n) :
    raw w n=nominal w n ^^^ (2*(decide (col w n=crownCol w)).toNat) := by
  classical
  by_cases q : Kept w n
  · have hn := h.resolve_right (fun neg => neg q)
    let S := emptySignals w
    obtain ⟨e,nc,cc⟩ := before_long (S:=S) hn
    have eq : raw w n = low w n := by
      by_cases k : col w n=crownCol w
      · exact (raw_crown S p k).trans e
      · rw [raw_ordinary S p q k,e,Nat.min_eq_right (Nat.le_of_lt (low_lt _ _))]
    rw [eq,low,ite_eq_right (Nat.ne_of_gt p),ite_eq_right nc,cc]
    by_cases u : col w n=crownCol w <;> simp [u]
  · simp [raw_nominal p q,mt kept_crown q]

theorem tame_small (h : Tame w n) (p : 0<n) : raw w n<4 := by
  rw [tame_formula h p]
  have q := (nominal_spec w n).1
  cases decide (col w n=crownCol w)
  · simpa using q
  · exact (xor_two q).1

theorem tame_pre (h : Tame w n) (hn : 0<n) (hk : 0<k) (le : k≤n)
    (i : Int) (hi : i%2=1) (e : (k:Int)=n+i*(layout w).R) :
    raw w k=raw w n ^^^ 2 := by
  have ce : col w k=col w n := by rw [e,translate_col]
  have pre : Tame w k := Or.imp (fun x => Nat.le_trans le x) (mt (kept_col ce).mp) h
  have ne : nominal w k=nominal w n ^^^ 2 := by
    unfold nominal
    rw [e,Phase.slide (layout w).rpos (layout w).r_even,hi]
    rfl
  rw [tame_formula h hn,tame_formula pre hk,ne,ce,Nat.xor_assoc,Nat.xor_assoc]
  rw [Nat.xor_comm 2]

theorem tame_no_whole (h : Tame w n) (hn : (layout w).R<(n:Int)) : ¬Whole w n := by
  rintro (e|⟨a,ha,hw⟩)
  · omega
  obtain ⟨lo,_,j,hj⟩ := whole_offset w hw
  have u : Kept w n := by
    refine ⟨a,ha,whole_retain hw,?_⟩
    rw [show (n:Int)=addr w a+j*(layout w).R by omega,translate_col]
  have nle := h.resolve_right (fun neg => neg u)
  have := (timed w a ha).base (frame w)
  have := (frame w).scale
  have := split_bounds w
  have := (layout w).rpos
  have : (Wires.long w:Int)=periodIndex w*(layout w).R := Int.toNat_of_nonneg (by omega)
  omega

theorem raw_tame_window (W : Wires w) (hn : 2*Wires.radius w<n) (h : Tame w n) :
    Window (W.rules false) (raw w) (Wires.radius w) (Wires.long w) 0 n := by
  have hp := (layout w).rpos
  have hs := split_bounds w
  have wr : (Wires.radius w:Int)=(layout w).R := Int.toNat_of_nonneg (by omega)
  have wm : (Wires.long w:Int)=periodIndex w*(layout w).R := Int.toNat_of_nonneg (by omega)
  have p : 0<n := by omega
  have x := tame_pre h p (k:=n-Wires.radius w) (by omega) (by omega) (-1)
    (by decide) (by rw [Int.ofNat_sub (by omega),wr];simp;omega)
  have u := tame_small h p
  have t := xor_two u
  have q := raw_parity u
  refine .plain ⟨u,by rw [x];exact t.1,q,by rw [x,t.2.1];exact q,by rw [x];exact Ne.symm t.2.2⟩ ?_ ?_
  · intro l
    have := period_size w
    rw [x]
    exact tame_pre h p (by omega) (by omega) (-periodIndex w) (by omega)
      (by rw [Int.ofNat_sub (by omega),wm,Int.neg_mul];omega)
  · rintro (⟨hw,_⟩|⟨_,_,_,_,hk,_⟩)
    · exact tame_no_whole h (by omega) ((W.whole_iff false n).mp hw)
    · omega

end FixedOctal.Board
