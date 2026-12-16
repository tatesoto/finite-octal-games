import XMarkedWindow
import ShortFlow

namespace FixedOctal.Board
open Octal.Binary.Short Octal.Binary.Short.Board Octal.Binary.Short.Board.Literal
open Octal.Binary.Short.Board.Timing Numerical

theorem Fires.join {w : Nat} {S : Signals w} {c : Site w} {u : Int} {v : Nat}
    (f : Fires S c u v) (hc : legal c) : FormalJoin f.a f.b c :=
  (pair_col w _ _ _ f.ha f.hb hc).mp (congrArg (col w) f.base)

def fire_of_pair {w : Nat} {S : Signals w} {c a b : Site w} {i j : Int} {x y v : Nat}
    (hc : legal c) (ha : legal a) (hb : legal b)
    (ht : trigger a.tag b.tag=some (c.tag,v))
    (hs : Merge a.primary b.primary c.primary) (ht' : Merge a.auxiliary b.auxiliary c.auxiliary)
    (pa : paintValue S a i=some x) (pb : paintValue S b j=some y) (p : v=(x^^^y)) :
    Fires S c (i+j) v := by
  have h₀ : target a.tag b.tag=some c.tag := by simp [target,ht]
  have e := ((exact_pair ha hb hc).mpr ⟨⟨c.tag,h₀,rfl⟩,hs,ht'⟩)
    (fun s => (layout w).address (.fixed s))
    (fun i b => (layout w).address (.prim i b))
    (fun j b => (layout w).address (.aux j b))
  change Op.pair.form a b _ _ _ = _ at e
  unfold Op.form Op.run at e
  simp only [←evalAt_combine] at e
  exact ⟨a,b,ha,hb,ht,e,i,j,rfl,x,y,pa,pb,p⟩

end FixedOctal.Board
