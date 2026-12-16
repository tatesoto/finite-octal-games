import MovingFace
import MovingWireBoard
/-! Capped candidate interface for a fixed uniform network. The board
hypotheses are now entirely on the explicit painting (levels 0 through
17), its contacts and positions. They do not refer to the actual game
recurrence or any actual SG word. The remaining hypotheses still require
all-time geometry and synthesis of the marks, and a correct machine. -/
namespace Moving.Uniform
open StopOctal Binary WordCode Moving.Early Moving.Serial Moving.Registry Moving.Terminal
open Moving.Assembly Moving.Frame Moving.Frame.Network Moving.Bands
open StopOctal.Second.Universal (unrank)

variable {ι : Type} {Q : Pulse} {J : Design ι} {K : Fabric J} {L : Line}
variable {e : Nat} {p : Switch.Places K.κ} {l : Layout} {r m : Nat} {V : K.κ → Sig}

structure Stencil (L : Line) (e : Nat) (K : Fabric J) (p : Switch.Places K.κ)
    (l : Layout) (r m : Nat) (V : K.κ → Sig) where
  f : Nat → Nat
  paint : Bands.Paint (parse (L.word e 4)) f r m (l.d+L.s e*l.C)
  rails : Rails l (L.s e) (V (K.raise false)) f (parse (L.word e 4))
  face : Face V p (L.s e) L.a.Z K.erase f
  isolated : Inert.Isolated f (L.pos e)
  swatches : Swatches f
  fixed : Switch.Fixed p L.a.Z (L.s e) l (V (K.raise false)) f
  background : Switch.Background L.a (L.s e) f L.reference

namespace Stencil
variable (q : Stencil L e K p l r m V)
    (h : Switch.Solves (27*L.s e) (8*(L.s e+L.a.beta)) (atBias L.a.beta K.program) V)
include q

theorem cap (n : Nat) : q.f n≤14 ∨ q.f n=16 ∨ q.f n=17 := by
  rcases (show q.f n≤14 ∨ 14<q.f n by omega) with h|h
  · exact .inl h
  obtain ⟨t,ht,a,u,rfl⟩ := q.rails.outside n h
  rw [q.rails.color t ht a u]
  cases u <;> decide

theorem shade : Shade q.f (L.G e) := q.rails.shadow q.paint

theorem labels : Face V p (L.s e) L.a.Z K.erase (L.G e) := q.face.lift q.shade

omit q in
theorem copies :
    atBias L.a.beta K.program (K.raise false)=atBias L.a.beta K.program (K.raise true) := by
  rw [atBias,atBias,K.same]

include h in
theorem slots : Switch.Slots p l (parse (L.word e 4)) (L.s e) K.raise :=
  q.rails.slots q.paint q.face h copies

include h in
theorem off : Switch.Off p L.a.Z (L.s e) l (parse (L.word e 4)) K.raise :=
  q.rails.off q.paint q.face h copies q.fixed
end Stencil

structure Palette (L : Line) (J : Design ι) (K : Fabric J) where
  r : Nat
  m : Nat
  places : Switch.Places K.κ
  groups : Layout
  scale : places.C=L.a.C
  terminal_scale : groups.C=L.a.C
  terminal_split : groups.d=L.a.d
  base : Nat → Nat
  simple : Bands.Paint (parse L.U) base r m 0
  small : ∀ n, base n≤5
  five : ∃ n, base n=5
  reference : PeriodFrom L.reference 0 L.a.C
  boards : ∀ e V, Switch.Solves (27*L.s e) (8*(L.s e+L.a.beta))
    (atBias L.a.beta K.program) V → Nonempty (Stencil L e K places groups r m V)

namespace Palette
variable (picture : Palette L J K) (h : Machine L Q J)
include picture in
theorem without_split :
    (∀ n, game (parse L.U) n≤5) ∧ ∃ n, game (parse L.U) n=5 := by
  rw [←picture.simple.bounded (fun n => by have := picture.small n;omega)]
  exact ⟨picture.small,picture.five⟩

noncomputable def tick (e : Nat) : Epoch := (Classical.choice (h e)).tick

noncomputable def board (e : Nat) :
    Stencil L e K picture.places picture.groups picture.r picture.m (K.pulse (tick h e)) :=
  Classical.choice (picture.boards e _ (K.solves (tick h e)))

noncomputable def spatial : Spatial L J K where
  places := picture.places
  groups := picture.groups
  scale := picture.scale
  terminal_scale := picture.terminal_scale
  terminal_split := picture.terminal_split
  base := picture.without_split
  reference := picture.reference
  marks := fun e => ⟨(picture.board h e).shade.transfer (picture.board h e).isolated⟩
  low := fun e => (picture.board h e).paint.rows (picture.board h e).shade (picture.board h e).swatches
  switches := fun e => (picture.board h e).labels.ledger (K.solves (tick h e))
  eraser := fun e => (picture.board h e).labels.eraser
  background := fun e => (picture.board h e).shade.background (picture.board h e).background
  slots := fun e => (picture.board h e).slots (K.solves (tick h e))
  off := fun e => (picture.board h e).off (K.solves (tick h e))

include picture h in
theorem implementation : Implementation L Q := (picture.spatial h).implementation h
end Palette

/-- The assumptions on the right of the program table now refer
to a finite set of colors and structural contacts only. -/
theorem bounded_palette :
    ∃ (Q : Pulse) (M : Binary.Program), Pulse.realizes M Q ∧ Lookup.Preserves Q ∧
      ∀ {ι : Type} (J : Design ι), ∃ K : Fabric J, ∀ L : Line,
        Machine L Q J → Nonempty (Palette L J K) →
        Classifies L ∧ L.a.floor=49 ∧ OnsetDegrees L ∧
        SlowLine L ∧ RowCounts L Q ∧ Base L := by
  obtain ⟨Q,M,hM,h,t⟩ := fixed_network
  refine ⟨Q,M,hM,h,fun J => ?_⟩
  obtain ⟨K,hK⟩ := t J
  exact ⟨K,fun L m q => hK L m ⟨(Classical.choice q).spatial m⟩⟩


end Moving.Uniform
