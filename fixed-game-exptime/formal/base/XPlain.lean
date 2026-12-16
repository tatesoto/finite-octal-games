import XRegular
import XSuppress
import ShortFusion
import MovingWindow

namespace FixedOctal.Board
open Octal.Binary.Short Octal.Binary.Short.Board Octal.Binary.Short.Board.Literal
open Octal.Binary.Short.Board.Timing
open Moving.Bands

theorem unmarked_pair {w : Nat} {n : Nat} {a b : Site w} (ha : legal a) (hb : legal b)
    {i j : Int} (hi : Occurs (layout w).R (layout w).C a.tag i)
    (hj : Occurs (layout w).R (layout w).C b.tag j)
    (e : (n:Int)=addr w a+i+(addr w b+j)+removal w) (u : Unmarked w n) :
    target a.tag b.tag=none := by
  cases h : target a.tag b.tag with
  | none => rfl
  | some t =>
    obtain ⟨p,q⟩ := fused_sum w a b ha hb h
    exact False.elim (u _ p (by rw [e,col_pair hi hj,q]))

theorem unmarked_double {w : Nat} (S : Signals w) {n d : Nat}
    (pn : 0<n) (u : Unmarked w n)
    (hd : (d:Int)=removal w) :
    ¬Double (lab S) d n (lab S n) := by
  rintro ⟨x,y,_,_,_,he,hx,hy,_,hxy⟩
  let P := paint S (low w) (low_lt w) (low_par w)
  obtain ⟨a,ha,pa⟩ := P.label_high hx
  obtain ⟨b,hb,pb⟩ := P.label_high hy
  change paintValue S a _=some _ at pa
  change paintValue S b _=some _ at pb
  have hi := paintValue_occ S pa
  have hj := paintValue_occ S pb
  have e : (n:Int)=addr w a+((x:Int)-addr w a)+(addr w b+((y:Int)-addr w b))+removal w := by omega
  have t := unmarked_pair ha hb hi hj e u
  have v : lab S n<4 := by rw [lab_regular S pn u];exact (Phase.background_bound _ _ _).1
  have k := P.parity v
  have q : ((lab S x^^^lab S y))%2=(Op.pair.point par a.tag b.tag%2).toNat := by
    have ra := hi.even (layout w).r_even (Numerical.even_stride w)
    have rb := hj.even (layout w).r_even (Numerical.even_stride w)
    have ma := mark_parity w a ha
    have mb := mark_parity w b hb
    have rd := (Numerical.split_bounds w).2.2.2
    rw [←hxy]
    unfold Op.point Op.run
    have du : par.fixed .d=1 := by decide
    rw [du]
    change lab S n%2=n%2 at k
    rw [k]
    change n%2=((Octal.Binary.Short.Board.paint par a.tag+Octal.Binary.Short.Board.paint par b.tag+1)%2).toNat
    omega
  have z := sameLow_mem (pv_labels S pa) (pv_labels S pb) (by omega : (lab S x^^^lab S y)<4) q
  have trig : trigger a.tag b.tag=none := by
    unfold target at t
    cases r : trigger a.tag b.tag <;> simp_all
  have b₀ : (lab S x^^^lab S y)∈nonFiring a.tag b.tag := by
    change (lab S x^^^lab S y)∈sameLow a.tag b.tag at z
    simpa [nonFiring,trig] using z
  have b₁ := hh_nonfiring_nominal ha hb hi hj b₀ (by omega)
  rw [←e] at b₁
  exact b₁ (by rw [←hxy,lab_regular S pn u];rfl)

end FixedOctal.Board
