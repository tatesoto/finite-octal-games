import MovingSumTag

/-! Appendix C.2. The complete classification of sums that reach a
marked column holds for every odd n≥15. It is an equivalence for actual
integer addresses, not a table checked only on the smallest board. -/
namespace Moving.Addr
open Moving.Catalogue Moving.Addr.SumTag
variable {n i j k l : Nat} {x y z : Mark}

/-- Child order in the table may be reversed. For T+T either order is
listed inside Route, since the two coarse shapes have equal weights. -/
def Route (n : Nat) (x y : Mark) : Mark → Prop
  | .M => (x=.Q ∨ x=.N) ∧ y=.pM
  | .L e => (x=.Q ∨ x=.N) ∧ y=.pL e
  | .E0 e => (x=.M ∧ y=.L e) ∨ (x=.L e ∧ y=.M)
  | .J => x=.L .D ∧ y=.pJ
  | .I => x=.L .D ∧ y=.pI
  | .X i => x=.L .D ∧ y=.pX i
  | .phase2 b => x=.L .D ∧ y=.pPhase2 b
  | .phase b => x=.L .D ∧ y=.phase2 b
  | .O => (x=.Q ∨ x=.N) ∧ y=.phase .origin
  | .Y i => (x=.Q ∨ x=.N) ∧ y=.phase (.gate i)
  | .W => x=.pW ∧ y=.L .V
  | .WW => x=.L .H ∧ y=.W
  | .A => x=.L .V ∧ y=.WW
  | .E => x=.L .G ∧ y=.W
  | .P => x=.O ∧ y=.A
  | .T i => x=.E0 .D ∧ y=.X i
  | .U i => x=.E0 .D ∧ y=.Y i
  | .UV => x=.E0 .D ∧ y=.E0 .V
  | .RR => x=.E0 .C₀ ∧ y=.E0 .D
  | .Z => x=.J ∧ y=.Y 0
  | .K i j => (x=.T i ∧ y=.T j) ∨ (x=.T j ∧ y=.T i) ∨
                  (∃ b, x=.X i ∧ y=.S b ∧ j=chosen n b)
  | .B i j => x=.K i j ∧ y=.P
  | .S b => x=.E0 .D ∧ y=.T (chosen n b)
  | .R b => x=.UV ∧ y=.U (chosen n b)
  | _ => False

def Contact (n : Nat) (x y z : Mark) := Route n x y z ∨ Route n y x z

def Incidence (n : Nat) (x y z : Mark) :=
  ∀ f : Atom → Int, evalMark n x f + evalMark n y f + f .split = evalMark n z f

theorem Incidence.flip (h : Incidence n x y z) : Incidence n y x z := by
  intro f
  rw [Int.add_comm (evalMark n y f),h f]

theorem Incidence.coarse (h : Incidence n x y z) (hle : key n x≤key n y) :
    Coarse x y z := by
  refine Data.coarse (d:=⟨?_,hle⟩)
  have hh : code n x + code n y + 0 = code n z := h weight
  have h1 := (member n x).1.1
  have h2 := (member n y).1.1
  unfold key; omega

theorem incidence_of_mod (hn : 15≤n) (hx : x.valid n) (hy : y.valid n) (hz : z.valid n)
    (h : (x.addr n+y.addr n+split n)%R (ell n)=z.addr n%R (ell n)) : Incidence n x y z := by
  have s : (x.recipe n+y.recipe n+Term.point .split).size≤31 := by
    change (x.recipe n).size+(y.recipe n).size+1≤31
    have := x.small n;have := y.small n;omega
  have hv : (x.recipe n+y.recipe n+Term.point .split).valid n :=
    ⟨⟨x.good hn hx,y.good hn hy⟩,trivial⟩
  have hw := z.good hn hz
  have e := (Term.column hn hv hw s (Nat.le_trans (z.small n) (by decide))).mp h
  exact Term.same_eval hn hv hw e

def PairEq (k l i j : Nat) :=
  ∀ f : Atom → Int, f (.X k)+f (.X l) = f (.X i)+f (.X j)

theorem PairEq.ordered (h : PairEq k l i j) :
    (k=i ∧ l=j) ∨ (k=j ∧ l=i) := by
  have v : (k:Int)+l=(i:Int)+j := h xProbe
  by_cases he : k=i ∨ k=j
  · omega
  · have t := h (fun a => if a=.X k then 1 else 0)
    simp only [Atom.X.injEq,↓reduceIte] at t
    split at t <;> split at t <;> split at t <;> omega

theorem PairEq.fixed (h : PairEq k l i j) (hk : Primary n k)
    (hj : Auxiliary n j) : k=i ∧ l=j := by
  have hh := h.ordered
  unfold Primary at hk;unfold Auxiliary at hj;omega

theorem Incidence.tt (h : Incidence n (.T k) (.T l) (.K i j)) : PairEq k l i j := by
  intro f
  have hh := h f
  simp only [evalMark,Mark.recipe,tap,onD,Kij,Term.add_val,Term.eval] at hh
  omega

theorem Incidence.xs {b : Bool} (h : Incidence n (.X k) (.S b) (.K i j)) :
    PairEq k (chosen n b) i j := by
  intro f
  have hh := h f
  simp only [evalMark,Mark.recipe,tap,onD,Kij,Term.add_val,Term.eval] at hh
  omega

theorem Incidence.bp (h : Incidence n (.K k l) .P (.B i j)) : PairEq k l i j := by
  intro f
  have hh := h f
  simp only [evalMark,Mark.recipe,tap,onD,Kij,Term.add_val,Term.eval] at hh
  omega

set_option maxHeartbeats 1200000 in
theorem Incidence.route (hn : 15≤n) (odd : n%2=1)
    (hx : x.valid n) (hz : z.valid n) (h : Incidence n x y z)
    (hle : key n x≤key n y) : Route n x y z := by
  have hc := h.coarse hle
  cases z <;> first
    | exact hc
    | exact False.elim hc
    | skip
  case E0 b =>
    cases b <;> first | exact .inl hc | exact .inr hc
  case L b => cases b <;> exact hc
  case phase b =>
    cases b with
    | origin => exact hc
    | gate i =>
      change x=.L .D ∧ ∃ k, y=.phase2 (.gate k) at hc
      obtain ⟨rfl,k,rfl⟩ := hc
      have e : 0+(k:Int)+0=i := h yProbe
      rw [show k=i by omega];exact ⟨rfl,rfl⟩
  case phase2 b =>
    cases b with
    | origin => exact hc
    | gate i =>
      change x=.L .D ∧ ∃ k, y=.pPhase2 (.gate k) at hc
      obtain ⟨rfl,k,rfl⟩ := hc
      have e : 0+(k:Int)+0=i := h yProbe
      rw [show k=i by omega];exact ⟨rfl,rfl⟩
  case X i =>
    change x=.L .D ∧ ∃ k, y=.pX k at hc
    obtain ⟨rfl,k,rfl⟩ := hc
    have e : 0+(k:Int)+0=i := h xProbe
    rw [show k=i by omega];exact ⟨rfl,rfl⟩
  case Y i =>
    change (x=.Q ∨ x=.N) ∧ ∃ k, y=.phase (.gate k) at hc
    obtain ⟨a,k,rfl⟩ := hc
    have e : 0+(k:Int)+0=i := by rcases a with rfl|rfl <;> exact h yProbe
    rw [show k=i by omega];exact ⟨a,rfl⟩
  case U i =>
    change x=.E0 .D ∧ ∃ k, y=.Y k at hc
    obtain ⟨rfl,k,rfl⟩ := hc
    have e : 0+(k:Int)+0=i := h yProbe
    rw [show k=i by omega];exact ⟨rfl,rfl⟩
  case T i =>
    change x=.E0 .D ∧ ∃ k, y=.X k at hc
    obtain ⟨rfl,k,rfl⟩ := hc
    have e : 0+(k:Int)+0=i := h xProbe
    rw [show k=i by omega];exact ⟨rfl,rfl⟩
  case Z =>
    change x=.J ∧ ∃ k, y=.Y k at hc
    obtain ⟨rfl,k,rfl⟩ := hc
    have e : 0+(k:Int)+0=0 := h yProbe
    rw [show k=0 by omega];exact ⟨rfl,rfl⟩
  case S b =>
    change x=.E0 .D ∧ ∃ k, y=.T k at hc
    obtain ⟨rfl,k,rfl⟩ := hc
    have e : 0+(k:Int)+0=chosen n b := h xProbe
    rw [show k=chosen n b by omega];exact ⟨rfl,rfl⟩
  case R b =>
    change x=.UV ∧ ∃ k, y=.U k at hc
    obtain ⟨rfl,k,rfl⟩ := hc
    have e : 0+(k:Int)+0=chosen n b := h yProbe
    rw [show k=chosen n b by omega];exact ⟨rfl,rfl⟩
  case B i j =>
    change (∃ k l, x=.K k l) ∧ y=.P at hc
    obtain ⟨⟨k,l,rfl⟩,rfl⟩ := hc
    obtain ⟨rfl,rfl⟩ := h.bp.fixed hx.1 hz.2
    exact ⟨rfl,rfl⟩
  case K i j =>
    change ((∃ k, x=.X k) ∧ (∃ b, y=.S b)) ∨ ((∃ k, x=.T k) ∧ (∃ l, y=.T l)) at hc
    rcases hc with ⟨⟨k,rfl⟩,⟨b,rfl⟩⟩|⟨⟨k,rfl⟩,⟨l,rfl⟩⟩
    · rcases h.xs.ordered with ⟨a,c⟩|⟨_,c⟩
      · exact .inr (.inr ⟨b,congrArg Mark.X a,rfl,c.symm⟩)
      · have hp : Primary n i := hz.1
        unfold Primary at hp;unfold chosen at c
        split at c <;> omega
    · rcases h.tt.ordered with ⟨a,c⟩|⟨a,c⟩
      · exact .inl ⟨congrArg Mark.T a,congrArg Mark.T c⟩
      · exact .inr (.inl ⟨congrArg Mark.T a,congrArg Mark.T c⟩)

set_option maxHeartbeats 2000000 in
theorem Route.incidence (h : Route n x y z) : Incidence n x y z := by
  intro f
  cases z <;> simp only [Route] at h
  case' E0 => rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  case' O => rcases h with ⟨rfl|rfl,rfl⟩
  case' Y => rcases h with ⟨rfl|rfl,rfl⟩
  case' L => rcases h with ⟨rfl|rfl,rfl⟩
  case' M => rcases h with ⟨rfl|rfl,rfl⟩
  case' K => rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨b,rfl,rfl,rfl⟩
  all_goals first | contradiction | (rcases h with ⟨rfl,rfl⟩) | skip
  all_goals simp only [evalMark,Mark.recipe,Term.eval,Term.add_val,Term.sub_val,
      Kij,P1,tap,onD,gain,raiseT,precursor,third,Branch.atom]
  all_goals omega

theorem Contact.incidence (h : Contact n x y z) : Incidence n x y z :=
  h.elim Route.incidence (fun a => a.incidence.flip)

theorem Contact.eq (h : Contact n x y z) :
    x.addr n+y.addr n+split n=z.addr n := h.incidence (Atom.addr n)

theorem Incidence.contact (hn : 15≤n) (odd : n%2=1)
    (hx : x.valid n) (hy : y.valid n) (hz : z.valid n) (h : Incidence n x y z) :
    Contact n x y z := by
  rcases Nat.le_total (key n x) (key n y) with e|e
  · exact .inl (h.route hn odd hx hz e)
  · exact .inr (h.flip.route hn odd hy hz e)

theorem contact_iff (hn : 15≤n) (odd : n%2=1)
    (hx : x.valid n) (hy : y.valid n) (hz : z.valid n) :
    (x.addr n+y.addr n+split n)%R (ell n)=z.addr n%R (ell n) ↔ Contact n x y z :=
  ⟨fun h => (incidence_of_mod hn hx hy hz h).contact hn odd hx hy hz,
   fun h => congrArg (fun t => t%R (ell n)) h.eq⟩


end Moving.Addr
