import XSignal
import ShortBridge
import XLocal

namespace FixedOctal.Board
open Octal.Binary.Short Octal.Binary.Short.Board Octal.Binary.Short.Board.Literal
open Octal.Binary.Short.Board.Timing

theorem sameLow_mem {x y : Shape} {a b : Nat} (ha : a∈labels x) (hb : b∈labels y)
    (hl : (a^^^b)<4) (p : (a^^^b)%2=(Op.pair.point par x y%2).toNat) :
    (a^^^b)∈sameLow x y := by
  apply List.mem_flatMap.mpr
  refine ⟨a,ha,List.mem_filterMap.mpr ⟨b,hb,?_⟩⟩
  simp [hl,p]

theorem hh_suppresses {w : Nat} {x y : Site w} (hx : legal x) (hy : legal y)
    {v : Nat} (hv : v ∈ nonFiring x.tag y.tag) :
    Phase.background (layout w).R (J w) (addr w x+addr w y+removal w)
        = suppress x.tag y.tag v := by
  apply background_req w .pair x y _ hx hy
  exact Needs.hh (List.mem_append.mpr (.inr (List.mem_map.mpr ⟨v,hv,rfl⟩)))


private theorem phase_shift (R : Int) (p : 0<R) (ev : R%2=0) (J : Int→Bool) (x i : Int) :
    Phase.background R J (x+i*R)=
      Phase.background R J x ^^^ (2*(i%2).toNat) := by
  have pc : Phase.column R (x+i*R)=Phase.column R x := by
    unfold Phase.column
    rw [show x+i*R-1=x-1+i*R by omega,Int.add_mul_emod_self_right]
  have pg : Phase.page R (x+i*R)=Phase.page R x+i := by
    unfold Phase.page
    rw [show x+i*R-1=x-1+i*R by omega,Int.add_mul_ediv_right _ _ (by omega)]
  have pe : (x+i*R)%2=x%2 := by
    rw [Int.add_emod,Int.mul_emod,ev,Int.mul_zero,Int.zero_emod,Int.add_zero,Int.emod_emod]
  unfold Phase.background
  rw [pc,pg,pe]
  have b (x : Int) : (x%2).toNat=0 ∨ (x%2).toNat=1 := by omega
  have bInt (x : Int) : x%2=0 ∨ x%2=1 := by omega
  have p₁ : (Phase.page R x+i)%2=((Phase.page R x)%2+i%2)%2 := Int.add_emod _ _ _
  rw [p₁]
  rcases b x with h|h <;>
    rcases bInt (Phase.page R x) with j|j <;>
    rcases bInt i with m|m <;>
      rw [h,j,m] <;> cases J (Phase.column R x) <;> decide

private theorem shifted_suppress {a e f : Nat} (a0 : a<4)
    (e0 : e=0 ∨ e=2) (f0 : f=0 ∨ f=2)
    (h : ((2^^^a^^^e^^^f)^^^(e^^^f))=a) : False := by
  have e : a=0 ∨ a=1 ∨ a=2 ∨ a=3 := by omega
  rcases e0 with rfl|rfl <;> rcases f0 with rfl|rfl <;>
    rcases e with rfl|rfl|rfl|rfl <;> contradiction

theorem hh_nonfiring_nominal {w : Nat} {x y : Site w} (hx : legal x) (hy : legal y)
    {k j : Int} (ha : Occurs (layout w).R (layout w).C x.tag k)
    (hb : Occurs (layout w).R (layout w).C y.tag j)
    {v : Nat} (hv : v ∈ nonFiring x.tag y.tag) (v0 : v<4) :
    Phase.background (layout w).R (J w) (addr w x+k+(addr w y+j)+removal w) ≠ v := by
  obtain ⟨i,hi,ei⟩ := ha.rail (Numerical.even_stride w)
  obtain ⟨l,hl,el⟩ := hb.rail (Numerical.even_stride w)
  rw [hi,hl,show addr w x+i*(layout w).R+(addr w y+l*(layout w).R)+removal w =
    (addr w x+addr w y+removal w)+(i+l)*(layout w).R by rw [Int.add_mul];omega]
  rw [phase_shift _ (layout w).rpos (layout w).r_even,hh_suppresses hx hy hv]
  have ta : i%2=0 ∨ i%2=1 := by omega
  have tb : l%2=0 ∨ l%2=1 := by omega
  have ec : 2*((i+l)%2).toNat=eta x.tag^^^eta y.tag := by
    rw [Int.add_emod,←ei,←el]
    rcases ta with t|t <;> rcases tb with u|u <;> rw [t,u] <;> decide
  rw [ec]
  exact shifted_suppress v0 (by rw [←ei]; rcases ta with t|t <;> simp [t])
    (by rw [←el]; rcases tb with t|t <;> simp [t])

end FixedOctal.Board

