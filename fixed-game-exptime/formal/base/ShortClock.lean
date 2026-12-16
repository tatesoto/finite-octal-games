import ShortPins

/-! Isolation and exact timing of the final threshold line. This also
exhibits a *single* edits record for the split, split-free and unclocked
controls. No bounds on the total duration of the computation are used. -/
namespace FixedOctal.Board.CircuitPins
open Octal.Binary.Short Octal.Binary.Short.Board Octal.Binary.Short.Board.Literal
open Octal.Binary.Short.Board.Timing Octal.Binary.Short.Board.Timing.Numerical

variable {w : Nat} (D : CircuitPins w) (c : Clock w) (b : Bool)

def clockCable (c : Clock w) : Cable w := .fire (.key .master) c.target c.delay

theorem clockValid : (clockCable c).valid := ⟨rfl,c.proper⟩

theorem clockDistance : (clockCable c).length=c.terminal := c.distance.symm

def board : Wires w := {D.wires with clock:=c, enabled:=b}

noncomputable def edit : Edits := (D.board c false).edits

theorem rule (s : Bool) : (D.board c b).rules s=(D.edit c).rules b s := rfl

theorem slot : (D.edit c).terminal = c.terminal.toNat := rfl

theorem fixed_split : (D.edit c).split = (removal w).toNat := rfl

theorem fixed_whole : (D.edit c).whole = Wires.asBit (Whole w) := rfl

theorem fixed_unary : (D.edit c).unary = Wires.asBit D.wires.Unary := rfl

theorem on_wire {x : Cable w} (h : x.valid) :
    (D.board c b).active x.length ↔ D.has x ∨ (b=true ∧ x=clockCable c) := by
  change (∃ y:Cable w,D.has y ∧ x.length=y.length) ∨
    (b=true ∧ x.length=c.terminal) ↔ _
  constructor
  · rintro (⟨y,t,u⟩|⟨f,g⟩)
    · exact .inl ((Cable.inject h (D.checks t).1 u).symm ▸ t)
    · exact .inr ⟨f,Cable.inject h (clockValid c) (g.trans (clockDistance c).symm)⟩
  · rintro (v|⟨p,rfl⟩)
    · exact .inl ⟨x,v,rfl⟩
    · exact .inr ⟨p,clockDistance c⟩

theorem on_take (s t : Port w) (a : ordinary w s=true) (h : t≠.key .master) :
    (D.board c b).active (takeWire w s t) ↔ D.take s t := by
  simpa [has,clockCable,Cable.length] using D.on_wire c b (x:=.take s t) ⟨a,h⟩

theorem on_add (s : Port w) (j : A w) (t : Port w)
    (a : isPrimary w s=true) (h : t≠.key .master) :
    (D.board c b).active (addWire w s j t) ↔ D.add s j t := by
  simpa [has,clockCable,Cable.length] using D.on_wire c b (x:=.add s j t) ⟨a,h⟩

theorem on_fire (s t : Port w) (u : Nat)
    (a : isPrimary w s=true) (h : t≠.key .master) :
    (D.board c b).active (fireWire w s t u) ↔
      D.fire s t u ∨ (b=true ∧ s=.key .master ∧ t=c.target ∧ u=c.delay) := by
  simpa [has,clockCable,Cable.length] using D.on_wire c b (x:=.fire s t u) ⟨a,h⟩

theorem clock_copies (S : Signals w) (t : Port w) (n : Nat) (h : t≠.key .master) :
    highInput (D.board c b) S t n ↔ D.copyInput S t n := by
  constructor
  · rintro ⟨s,v,k,p⟩
    exact ⟨s,(D.on_take c b s t v h).mp k,p⟩
  · rintro ⟨s,k,p⟩
    have v := (D.take_ok s t k).1
    exact ⟨s,v,(D.on_take c b s t v h).mpr k,p⟩

theorem clock_gates (S : Signals w) (t : Port w) (n : Nat) (h : t≠.key .master) :
    norInput (D.board c b) S t n ↔
      D.gateInput S t n ∨ (b=true ∧ t=c.target ∧ c.delay≤n) := by
  constructor
  · rintro (⟨s,u,i,p,k,e,v⟩|⟨s,j,i,p,k,v⟩)
    · rcases (D.on_fire c b s t u p h).mp k with d|⟨q,_,r,a⟩
      · exact .inl (.inl ⟨s,u,i,d,e,v⟩)
      · exact .inr ⟨q,r,by omega⟩
    · exact .inl (.inr ⟨s,j,i,(D.on_add c b s j t p h).mp k,v⟩)
  · rintro ((⟨s,u,i,k,v⟩|⟨s,j,i,k,v⟩)|⟨q,r,a⟩)
    · have p := (D.fire_ok s t u k).1
      exact .inl ⟨s,u,i,p,(D.on_fire c b s t u p h).mpr (.inl k),v⟩
    · have p := (D.add_ok s j t k).1
      exact .inr ⟨s,j,i,p,(D.on_add c b s j t p h).mpr k,v⟩
    · exact .inl ⟨.key .master,c.delay,n-c.delay,rfl,(D.on_fire c b _ t _ rfl h).mpr
        (.inr ⟨q,rfl,r,rfl⟩),by omega,.inl rfl⟩

theorem clock_flow {S : Signals w}
    (x : ∀ t n,t≠.key .master → (S.bit (lane w .X t) n=true ↔ D.copyInput S t n))
    (y : ∀ t n,t≠.key .master → (S.bit (lane w .Y t) n=false ↔
      D.gateInput S t n ∨ (b=true ∧ t=c.target ∧ c.delay≤n))) :
    Flow (D.board c b) S where
  master := .inl ⟨.master,trivial,rfl⟩
  twin t h := .inl ⟨.twin t,h,rfl⟩
  x t n h := (x t n h).trans (D.clock_copies c b S t n h).symm
  y t n h := (y t n h).trans (D.clock_gates c b S t n h).symm

end FixedOctal.Board.CircuitPins

