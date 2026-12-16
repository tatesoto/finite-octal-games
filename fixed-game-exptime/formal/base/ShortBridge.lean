import ShortReal
import XAsks

/-! Bridge to the companion FixedOctal.Phase implementation.
    Does not assume any separation, demand consistency, or phase oracle. -/
namespace Octal.Binary.Short.Board.Literal

variable (w : Nat)

def dem : FixedOctal.Phase.Demands (layout w).R (Ask w) where
  addr := amount w
  value := fun c => c.v
  below := amount_lt w
  parity := amount_parity w
  forbid2 := fun c => by
    change column (layout w).R (amount w c) ≠ 2
    have := amount_away w c
    omega
  forbid4 := fun c => Int.ne_of_gt (amount_away w c)
  equal := amount_equal w
  odd := amount_odd w

noncomputable def J (j : Int) : Bool := (dem w).choose j

theorem column_ledger :
    J w 2=false ∧ J w 4=true ∧ (∀ k,J w k=true → k%2=0) ∧
    ∀ c : Ask w, FixedOctal.Phase.background (layout w).R (J w) (amount w c) = c.v :=
  ⟨(dem w).choose2, (dem w).choose4, fun _ => (dem w).choose_even,
    (dem w).rendered (layout w).r_even⟩

theorem background_req (q : Op) (x y : Site w) (v : Nat)
    (hx : legal x) (hy : legal y) (h : Needs q x.tag y.tag v) :
    FixedOctal.Phase.background (layout w).R (J w)
      (q.run (addr w x) (addr w y) (removal w)) = v :=
  (column_ledger w).2.2.2 ⟨q,x,y,v,hx,hy,h⟩

end Octal.Binary.Short.Board.Literal
