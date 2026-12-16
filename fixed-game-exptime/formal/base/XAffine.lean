import ShortCompile
import XTop

namespace FixedOctal.Board
open Octal.Binary.Short Octal.Binary.Short.Board Octal.Binary.Short.Board.Literal
open Octal.Binary.Short.Board.Timing Numerical

def intercept (w : Nat) (t : Port w) := fireWire w (.key .master) t 0

theorem intercept_bounds {w : Nat} {t : Port w} (h : t≠.key .master) :
    0<intercept w t ∧ intercept w t<origin w*(layout w).C := by
  have e := fire_bounds w (.key .master) t 0 rfl h (.inl rfl)
    (by decide) (by have := origin_size w;omega)
  have el := e.1
  have p := (base_range w _ (lane_legal w .T (.key .master))).1
  have q := (base_range w _ (lane_legal w .Y t)).2
  have k := (frame w).scale
  have kp := (layout w).rpos
  unfold intercept fireWire at *
  rw [Int.zero_mul,Int.add_zero] at el ⊢
  unfold origin at *
  omega

theorem affine_terminal {w : Nat} (D : CircuitPins w) (c : Clock w) :
    (D.edit c).terminal = ((origin w*(layout w).C).toNat)*(c.tick-1)+(intercept w c.target).toNat := by
  have a := origin_span w
  have b := (frame w).scale
  have d := c.late
  have ip := (intercept_bounds c.proper).1
  rw [D.slot]
  unfold Clock.terminal selector intercept fireWire
  rw [Int.mul_assoc,Int.zero_mul,Int.add_zero]
  rw [show addr w (lane w .Y c.target)+(↑c.tick-1)*(origin w*(layout w).C)-addr w (lane w .T (.key .master))=
    (origin w*(layout w).C)*(↑c.tick-1)+(addr w (lane w .Y c.target)-addr w (lane w .T (.key .master))) by rw [Int.mul_comm];omega]
  have p : 0≤origin w*(layout w).C := by omega
  have q : 0≤(c.tick:Int)-1 := by omega
  have t : 0≤addr w (lane w .Y c.target)-addr w (lane w .T (.key .master)) := by
    unfold intercept fireWire at ip
    rw [Int.zero_mul,Int.add_zero] at ip
    omega
  rw [Int.toNat_add (Int.mul_nonneg p q) t]
  rw [Int.toNat_mul p q]
  have r : ((c.tick:Int)-1).toNat=c.tick-1 := by omega
  rw [r]

end FixedOctal.Board
