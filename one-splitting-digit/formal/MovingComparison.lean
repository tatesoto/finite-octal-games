import MovingColumns
import MovingLandmark
import MovingWhere

namespace Moving.AddressBook
open StopOctal Moving.Addr
variable {n : Nat} {J : Int → Prop}

theorem comparison (h : 15≤n) (b : bg (ell n) J (Mark.addr n (.X 1))=0)
    (z₀ : bg (ell n) J (Mark.addr n .Z)=0) {a : Parameters}
    (ha : a.C=span n) (hz : a.Z=loc n .Z) {s : Nat} {g : Nat → Nat}
    (ext : ∀ x, a.Z+30*s*a.C≤x → (¬∃ j, x=a.Z+j*a.C) → (Loss g x ↔ reference n J x)) :
    Switch.Background a s g (reference n J) := by
  refine ⟨ha.symm ▸ (reference_least h b).1,⟨ell n,loc n (.X 1),ha.trans (span_marker n),
    mark h b,?_⟩,?_,ext⟩
  · rw [hz];exact disjoint h
  · rw [hz,ha];exact z_always h z₀

end Moving.AddressBook
