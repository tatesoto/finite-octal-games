import MovingLocation
import MovingPrefix
import MovingMarkBounds

/-! The terminal and switch layout of Appendix A, without geometric
premises. No precision loss occurs when passing to natural addresses. -/
namespace Moving.AddressBook
open Moving.Addr Moving.Switch
variable {n : Nat} {ι : Type} {d r t : ι}

theorem geometry (h : 15≤n) : Geometry n := by
  refine ⟨h,Mark.range h,Mark.par h,Mark.close h,?_⟩
  intro z j e
  have v := (peg_ok e).1
  exact ⟨Mark.no2 h z v, Mark.noQ h z v (by rintro rfl;exact e) (by rintro rfl;exact e)⟩

def places (A : Catalogue.Index d r t) : Places ι where
  C := span A.n
  Y b i := loc A.n (.Y (A.atGate b i))
  X b i := loc A.n (.X (A.atGate b i))
  U b i := loc A.n (.U (A.atGate b i))
  T b i := loc A.n (.T (A.atGate b i))
  K i j := loc A.n (.K (A.atGate false i) (A.atGate true j))
  B i j := loc A.n (.B (A.atGate false i) (A.atGate true j))

theorem compare_loc (h : 15≤n) {z w : Mark} (hz : z.valid n) (hw : w.valid n)
    (ht : z.time n<w.time n) : loc n z<loc n w := by
  have e := gap (geometry h) hw hz ht
  rw [←loc_ok h hw,←loc_ok h hz,←radix_eq] at e
  omega

theorem move_size (n : Nat) : span n<20*move n ∧ 5*move n<span n := by
  have h := size n
  have v := unit_large n
  have a : span n/100^10≤span n/100 := Nat.div_le_div_left (by decide) (by decide)
  unfold radix at h
  unfold move
  omega

theorem across (h : 15≤n) :
    20*(loc n (.R true) : Int) < 20*(loc n (.S false) : Int)+(span n:Int) := by
  have hS : Mark.valid n (.S false) := trivial
  have hR : Mark.valid n (.R true) := trivial
  have ha := Mark.close h _ hS
  have hb := Mark.close h _ hR
  rw [(fixed_time h).2.2,Int.add_mul] at hb
  rw [loc_ok h hS,loc_ok h hR,span_eq]
  have hT := (pos (ell n)).2.2.2.2.1
  unfold C at *
  omega

def groups (n : Nat) (h : 15≤n) : Terminal.Layout where
  C := span n
  d := move n
  base b j := loc n (if b then .R j else .S j)
  wide := by have := size n;have := wide n;omega
  order := by
    obtain ⟨h₁,h₂,h₃⟩ := fixed_time h
    change loc n (.S false)<loc n (.R false) ∧ loc n (.R false)<loc n (.S true) ∧
       loc n (.S true)<loc n (.R true)
    exact ⟨compare_loc h trivial trivial (by omega), compare_loc h trivial trivial (by omega),
      compare_loc h trivial trivial (by omega)⟩
  span := by
    change loc n (.R true)<loc n (.S false)+move n
    have := across h
    have := move_size n
    omega
  room := by
    change loc n (.R true)+move n<loc n (.S false)+span n
    have := across h
    have := move_size n
    omega

end Moving.AddressBook
