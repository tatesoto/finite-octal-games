import MovingStrokeBands
import MovingStrokeFace

namespace Moving.AddressBook
open Moving.Addr Moving.Early Moving.Catalogue
variable {ι : Type} {d r t : ι} {A : Index d r t} {G : Int → Prop}
    {z : Mark} {i j k l n : Nat} {I : Ink}

def live : Mark → Prop
  | .Y _ | .U _ | .T _ | .K _ _ | .B _ _ | .Z => True
  | .X k => k≠1
  | _ => False

theorem named_gate (A : Index d r t) (hk : k<A.n) (hu : k≠1) :
    ∃ b u, A.atGate b u=k := by
  by_cases p : Primary A.n k
  · exact ⟨false,(A.primary _).mp p⟩
  · exact ⟨true,(A.auxiliary _).mp (by unfold Auxiliary;unfold Primary at p;omega)⟩

theorem live_mark (A : Index d r t) (hz : z.valid A.n) (p : live z) :
    Switch.Mark (places A) (loc A.n .Z) (loc A.n z) := by
  cases z <;> simp only [live,Mark.valid] at p hz <;> try contradiction
  case X i =>
    obtain ⟨b,u,rfl⟩ := named_gate A hz p
    exact .x b u
  case Y i =>
    obtain ⟨b,u,rfl⟩ := named_gate A hz.1 hz.2
    exact .y b u
  case U i =>
    obtain ⟨b,u,rfl⟩ := named_gate A hz.1 hz.2
    exact .u b u
  case T i =>
    obtain ⟨b,u,rfl⟩ := named_gate A hz.1 hz.2
    exact .t b u
  case Z => exact .z
  case K i j =>
    obtain ⟨u,rfl⟩ := (A.primary _).mp hz.1
    obtain ⟨v,rfl⟩ := (A.auxiliary _).mp hz.2
    exact .k u v
  case B i j =>
    obtain ⟨u,rfl⟩ := (A.primary _).mp hz.1
    obtain ⟨v,rfl⟩ := (A.auxiliary _).mp hz.2
    exact .b u v

def quiet (I : Ink) (z : Mark) (i : Nat) :=
  ∀ a b, z=tip a b → ¬I.record (i+10*I.s)

theorem quiet_pulse (h : ¬live z) (q : quiet I z i) : I.pulse z i l=l := by
  cases z <;> simp only [live] at h <;> try contradiction
  all_goals try rfl
  case S b => exact dropInk.false_at (q false b rfl) _ _
  case R b => exact dropInk.false_at (q true b rfl) _ _

theorem quiet_pair {u v : Nat} (p : paired z=some (u,v))
    (h : j=0 → ¬live z) (hs : 0<I.s) (a : 28*I.s≤i) (b : 28*I.s≤k) :
    I.pairInk z u v i j l=I.pairInk z u v k j l := by
  have y := Nat.mul_le_mul_right I.s (only_paired p).2
  unfold Ink.pairInk
  split
  · have hv := h (by assumption)
    rw [ite_eq_left (show u*I.s≤i by omega),ite_eq_left (show u*I.s≤k by omega)]
    split
    · rename_i w
      have eq : w=1 := Classical.byContradiction hv
      simp [eq,dropInk]
    · exact False.elim (hv trivial)
    · rfl
  · rw [ite_eq_left (show u*I.s<i by omega),ite_eq_left (show u*I.s<k by omega)]

theorem quiet_stripe (h : j=0 → ¬live z) (hs : 0<I.s) (a : 28*I.s≤i) (b : 28*I.s≤k)
    (u : j=0 → quiet I z i) (v : j=0 → quiet I z k) :
    I.stripe z i j l=I.stripe z k j l := by
  simp only [Ink.stripe]
  split
  · rename_i _ _ p
    exact quiet_pair p h hs a b
  · split
    · rename_i e _ p
      have y := Nat.mul_le_mul_right I.s (only_singles p).2
      rw [ite_eq_right (by rintro (⟨_,g⟩|⟨_,g,_⟩) <;> omega),
        ite_eq_right (by rintro (⟨_,g⟩|⟨_,g,_⟩) <;> omega)]
    · split
      · rename_i p
        rw [quiet_pulse (h p) (u p),quiet_pulse (h p) (v p)]
      · rfl

end Moving.AddressBook
