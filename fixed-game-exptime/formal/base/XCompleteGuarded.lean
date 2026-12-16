import XDPGuarded
import XFinalEXPTIME

namespace FixedOctal.Board
open StopOctal

/-- The fixed game is chosen after the precision and diagonal clock exponent,
with the actual source grammar rejecting invalid table descriptions. The
comparison game, literal one-split rule, exact maximum, polynomial-length
logspace reductions and length-by-length lower bound are all constructed. -/
theorem fixed_EXPTIME_guarded (b q : Nat) (bp : 0<b) : Nonempty (CertifiedGame q) := by
  obtain ⟨N,C,o,choose⟩ := Universal.checked_selections b
  obtain ⟨c,m,hc,s⟩ := choose (3+65*outputJ (Compile.widthOf N)+outputZ (Compile.widthOf N)+q)
  have r : 6*c<Block.Q c := Nat.lt_two_pow_self
  have hb : 65*outputJ (Compile.widthOf N)<Block.Q c := by omega
  have hz : outputZ (Compile.widthOf N)<Block.Q c := by omega
  have full := Universal.checked_full C o c hc hb hz b bp s
  exact certify b q bp C o c hc hz hb (by omega) s full.1 full.2

end FixedOctal.Board

