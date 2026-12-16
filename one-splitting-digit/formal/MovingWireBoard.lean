import MovingWeave
import MovingImplementation

/-! A single table and one derived finite network for a whole line.
The remaining hypotheses are the logical interpretation by the chosen
finite table (Machine), and the spatial incidences of the finite octal
game plus its background (Spatial). In particular neither a NOR
realization nor a trace of auxiliary gates is assumed. -/
namespace Moving.Uniform
open StopOctal Binary WordCode Moving.Early Moving.Serial Moving.Registry Moving.Terminal
open Moving.Assembly Moving.Frame Moving.Frame.Network
open StopOctal.Second.Universal (unrank)

variable {ι : Type} {a : Parameters} {Q : Pulse} {w : Bits} {s : Nat}
variable {L : Line} {R : Rules} {P : Sig}

structure Design (ι : Type) where
  keys : List ι
  allKeys : Covers keys
  B : Frame.System.Table ι
  R : ι
  D : ι
  S : ι
  T : ι
  reader : Reader.Key → ι
  front : Reader.InTable B reader S T

abbrev Fabric (J : Design ι) := Weave J.B J.keys J.D J.R

structure Logic (J : Design ι) (a : Parameters) (s : Nat) (Q : Pulse) (w : Bits) where
  mult : a.M=256
  seed : a.seed=9
  fits : Fits s a.beta (27*s) (8*(s+a.beta)) (27*a.beta+1)
  path : Path
  recs : Frame.System.evolve (8*(s+a.beta)) J.B J.R = path.logical (Q.R w)
  dels : Frame.System.evolve (8*(s+a.beta)) J.B J.D = path.logical (Q.D w)
  stop : Reader.Seen (Frame.System.evolve (8*(s+a.beta)) J.B J.S) ↔ (Q.stats w).halt
  quiet : (Q.stats w).halt → ∀ i, (∀ k, i≠J.reader k) →
    Stable (Frame.System.evolve (8*(s+a.beta)) J.B i)

variable {J : Design ι} {K : Fabric J}

namespace Logic
variable (H : Logic J a s Q w) (K : Fabric J)

def tick : Epoch := ⟨s,a.beta,H.fits⟩

def driver : Driver a s Q w where
  A := 27*s
  L := 8*(s+a.beta)
  b := 27*a.beta+1
  fits := H.fits
  mult := H.mult
  seed := H.seed
  ι := ι
  keys := J.keys
  allKeys := J.allKeys
  B := J.B
  extra := K.extra H.tick
  support := K.gate H.tick
  path := H.path
  R := J.R
  D := J.D
  S := J.S
  T := J.T
  reader := J.reader
  front := J.front
  recs := H.recs
  dels := H.dels
  stop := H.stop
  quiet := H.quiet

theorem matched (X : Sig) :
    X∈(H.driver K).circuit.wires ↔ ∃ i, X=K.pulse H.tick i :=
  K.contains H.tick J.allKeys X

theorem record :
    K.pulse H.tick (K.raise false)=(H.driver K).circuit.signals.recs :=
  congrFun K.record H.tick

theorem erase :
    K.pulse H.tick K.erase=(H.driver K).circuit.signals.del :=
  congrFun K.deletion H.tick
end Logic

structure Spatial (L : Line) (J : Design ι) (K : Fabric J) where
  places : Switch.Places K.κ
  groups : Layout
  scale : places.C=L.a.C
  terminal_scale : groups.C=L.a.C
  terminal_split : groups.d=L.a.d
  base : (∀ n, game (parse L.U) n≤5) ∧ ∃ n, game (parse L.U) n=5
  reference : PeriodFrom L.reference 0 L.a.C
  marks : ∀ e, Nonempty (Inert.Isolated (L.G e) (L.pos e))
  low : ∀ e, Rows.low (parse (L.word e 4))
  switches : ∀ e, Switch.Ledger places (parse (L.word e 4)) (L.s e)
      L.a.beta (atBias L.a.beta K.program)
  eraser : ∀ e, Switch.Eraser places (parse (L.word e 4)) (L.s e) L.a.Z K.erase
  background : ∀ e, Switch.Background L.a (L.s e) (L.G e) L.reference
  slots : ∀ e, Switch.Slots places groups (parse (L.word e 4)) (L.s e) K.raise
  off : ∀ e, Switch.Off places L.a.Z (L.s e) groups (parse (L.word e 4)) K.raise

def Machine (L : Line) (Q : Pulse) (J : Design ι) :=
  ∀ e, Nonempty (Logic J L.a (L.s e) Q (unrank e))

namespace Spatial
variable (p : Spatial L J K)

theorem contacts (e : Nat) :
    Switch.Contacts p.places L.a (L.s e) (atBias L.a.beta K.program)
      (parse (L.word e 4)) K.erase p.groups L.reference K.raise := {
  scale := p.scale
  terminal_scale := p.terminal_scale
  terminal_split := p.terminal_split
  switches := p.switches e
  eraser := p.eraser e
  background := p.background e
  slots := p.slots e
  off := p.off e
  copies := by rw [atBias,atBias,K.same]
}

def incidence {e : Nat} (H : Logic J L.a (L.s e) Q (unrank e)) :
    Incidence (H.driver K) (parse (L.word e 4)) L.reference where
  ι := K.κ
  indices := K.keys
  total := K.covers
  places := p.places
  N := atBias L.a.beta K.program
  del := K.erase
  pair := K.raise
  groups := p.groups
  hits := p.contacts e
  low := p.low e
  pulse := K.pulse H.tick
  solved := K.solves H.tick
  erase := H.erase K
  record := H.record K
  match_all := H.matched K

include p in
theorem implementation (h : Machine L Q J) : Implementation L Q := by
  refine ⟨p.base,p.reference,p.marks,fun e => ?_⟩
  obtain ⟨H⟩ := h e
  exact ⟨H.driver K,⟨p.incidence H⟩⟩

end Spatial

theorem fixed_network :
    ∃ (Q : Pulse) (M : Binary.Program), Pulse.realizes M Q ∧ Lookup.Preserves Q ∧
      ∀ {ι : Type} (J : Design ι), ∃ K : Fabric J, ∀ L : Line,
        Machine L Q J → Nonempty (Spatial L J K) →
        Classifies L ∧ L.a.floor=49 ∧ OnsetDegrees L ∧
        SlowLine L ∧ RowCounts L Q ∧ Base L := by
  obtain ⟨Q,M,hM,h,t⟩ := fixed_source
  refine ⟨Q,M,hM,h,fun J => ?_⟩
  obtain ⟨K⟩ := weave J.B J.allKeys J.D J.R
  exact ⟨K,fun L m h => t L ((Classical.choice h).implementation m)⟩


end Moving.Uniform
