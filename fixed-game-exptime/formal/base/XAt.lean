import XRegular
import ShortGeometry

namespace FixedOctal.Board
open Octal.Binary.Short Octal.Binary.Short.Board Octal.Binary.Short.Board.Literal
open Octal.Binary.Short.Board.Timing

theorem occurrence_col {w : Nat} {x : Site w} {n : Nat} (h :
    Occurs (layout w).R (layout w).C x.tag ((n:Int)-addr w x)) :
    col w n=col w (addr w x) := by
  obtain ⟨i,hi,_⟩ := h.rail (Numerical.even_stride w)
  rw [show (n:Int)=addr w x+i*(layout w).R by omega,translate_col]

theorem off_crown {w : Nat} {n : Nat} {x : Site w} (hx : legal x)
    (hc : col w n=col w (addr w x)) (h : col w n≠Numerical.crownCol w) :
    x.tag≠.N := by
  intro nt
  have tb : x.primary=none ∧ x.auxiliary=none := by
    rcases x with ⟨t,p,a⟩
    change t=.N at nt
    subst t
    cases p <;> cases a <;> simp_all [legal,pSlot,aSlot]
  have eq : addr w x=Numerical.crown w := by
    rcases x with ⟨t,p,a⟩
    change t=.N at nt
    obtain ⟨h1,h2⟩ := tb
    change p=none at h1
    change a=none at h2
    subst t;subst p;subst a
    rfl
  exact h (hc.trans (congrArg (col w) eq))

theorem lab_at_mark {w n : Nat} (S : Signals w) {a : Site w} (ha : legal a)
    (hcol : col w n=col w (addr w a)) (hc : col w n≠Numerical.crownCol w) :
    lab S n=(paintValue S a ((n:Int)-addr w a)).getD (low w n) := by
  let P := paint S (low w) (low_lt w) (low_par w)
  cases hv : paintValue S a ((n:Int)-addr w a) with
  | some z =>
    exact P.marked ⟨a,ha,hv⟩
  | none =>
    apply P.unmarked
    rintro ⟨z,b,hb,vb⟩
    have es := occurrence_col (paintValue_occ S vb)
    have e := column_inj w a b ha hb (off_crown ha hcol hc) (off_crown hb es hc) (hcol.symm.trans es)
    subst b
    change paintValue S a _=some _ at vb
    have bad : (none : Option Nat)=some z := hv.symm.trans vb
    cases bad

end FixedOctal.Board
