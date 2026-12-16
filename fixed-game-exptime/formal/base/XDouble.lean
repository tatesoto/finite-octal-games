import XSignal
import XHit

namespace FixedOctal.Board
open Octal.Binary.Short Octal.Binary.Short.Board Octal.Binary.Short.Board.Literal
open Octal.Binary.Short.Board.Timing

theorem paint_double {w : Nat} (S : Signals w) (l : Nat → Nat)
    (h : ∀n,l n<4) (p : ∀n,l n%2=n%2)
    {n x y d : Nat} (hd : (d:Int)=removal w) (he : x+y+d=n)
    (hn : 4≤(paint S l h p).label n) (hx : 4≤(paint S l h p).label x)
    (hy : 4≤(paint S l h p).label y) :
    (paint S l h p).label n≠((paint S l h p).label x ^^^ (paint S l h p).label y) := by
  let P := paint S l h p
  change 4≤P.label n at hn
  change 4≤P.label x at hx
  change 4≤P.label y at hy
  obtain ⟨a,ha,va⟩ := P.label_high hx
  obtain ⟨b,hb,vb⟩ := P.label_high hy
  obtain ⟨c,hc,vc⟩ := P.label_high hn
  change paintValue S a _=some _ at va
  change paintValue S b _=some _ at vb
  change paintValue S c _=some _ at vc
  obtain ⟨i,hi,_⟩ := (paintValue_occ S va).rail (Numerical.even_stride w)
  obtain ⟨j,hj,_⟩ := (paintValue_occ S vb).rail (Numerical.even_stride w)
  obtain ⟨k,hk,_⟩ := (paintValue_occ S vc).rail (Numerical.even_stride w)
  have ec : col w (addr w a+addr w b+removal w)=col w (addr w c) := by
    apply same_col w (k:=i+j) (j:=k)
    rw [Int.add_mul]
    omega
  obtain ⟨t,ht,et⟩ := ((pair_col w a b c ha hb hc).mp ec).1
  have f := target_xor ht et (pv_labels S va) (pv_labels S vb)
  exact fun q => f (q ▸ pv_labels S vc)

end FixedOctal.Board
