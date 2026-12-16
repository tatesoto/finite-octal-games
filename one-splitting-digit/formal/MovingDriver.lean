import MovingPortMap
import MovingReaderPrefix

/-! Include the reader as concrete rows of the larger logical table.
On halting, only the non-reader state bits require a stabilization
argument. On nonhalting no independent aperiodicity premise remains. -/
namespace Moving.Assembly
open StopOctal Binary Moving.Frame Moving.Serial Moving.Early Moving.Frame.Network

def Stable (X : Sig) := ∃ t, ∀ n, t≤n → X n=X t

theorem stable_period {X : Sig} (h : Stable X) (d : Nat) : Per X (d+1) := by
  obtain ⟨t,ht⟩ := h
  exact ⟨Nat.succ_pos _,t,fun i hi => (ht i hi).trans (ht _ (by omega)).symm⟩

/-- The part still required of a program on the grid. These are
logical trace conditions, not claims about physical gates or SG. -/
structure Driver (a : Parameters) (s : Nat) (P : Pulse) (w : Bits) where
  A : Nat
  L : Nat
  b : Nat
  fits : Fits s a.beta A L b
  mult : a.M=256
  seed : a.seed=9
  ι : Type
  keys : List ι
  allKeys : Covers keys
  B : System.Table ι
  extra : List Sig
  support : ∀ X, X∈extra → Timing.Gate A L b (System.evolve L B) X
  path : Path
  R : ι
  D : ι
  S : ι
  T : ι
  reader : Reader.Key → ι
  front : Reader.InTable B reader S T
  recs : System.evolve L B R = path.logical (P.R w)
  dels : System.evolve L B D = path.logical (P.D w)
  stop : Reader.Seen (System.evolve L B S) ↔ (P.stats w).halt
  quiet : (P.stats w).halt → ∀ i, (∀ k, i≠reader k) → Stable (System.evolve L B i)

namespace Driver

variable {a : Parameters} {s : Nat} {P : Pulse} {w : Bits}
variable (d : Driver a s P w)

theorem halt (e : (P.stats w).halt) :
    ∀ i, Per (System.evolve d.L d.B i) (256*d.L+1) := by
  intro i
  by_cases hv : ∃ k, i=d.reader k
  · obtain ⟨k,rfl⟩ := hv
    have hl : 0<d.L := by have := d.fits.hbound;omega
    exact Reader.halted hl d.front (System.logical _ _) (d.stop.mpr e) k
  · exact stable_period (d.quiet e i (fun k hk => hv ⟨k,hk⟩)) _

theorem run (e : ¬(P.stats w).halt) :
    ∃ i, System.evolve d.L d.B i = fun n => ∃ r : Nat, 51*16^r=n := by
  have hl : 0<d.L := by have := d.fits.hbound;omega
  exact ⟨_,Reader.never hl d.front (System.logical _ _) (mt d.stop.mp e)⟩

def circuit : Run a s P w where
  A := d.A
  L := d.L
  b := d.b
  fits := d.fits
  mult := d.mult
  seed := d.seed
  ι := d.ι
  keys := d.keys
  allKeys := d.allKeys
  B := d.B
  x := System.copy d.A d.L 128 (System.evolve d.L d.B)
  y := System.copy d.A d.L 129 (System.evolve d.L d.B)
  physical := System.physical d.fits (System.logical _ _)
  extra := d.extra
  support := d.support
  path := d.path
  R := d.R
  D := d.D
  recs := d.recs
  dels := d.dels
  ends := d.halt
  runs := d.run

theorem programmed : Programmed a s d.circuit.signals (P.stats w) :=
  d.circuit.programmed

theorem before {k : Nat} (e : Reader.Clear (System.evolve d.L d.B d.S) (OneBit.boundary k))
    (u : Nat → Nat) :
    Reader.prefixOf d.L (fun i => d.circuit.x (d.reader i)) u k ↔
      OneBit.Reads OneBit.powers (OneBit.phase (a.F s)) u k := by
  rw [d.circuit.frame]
  exact Reader.observed_prefix d.fits d.front d.circuit.physical e u

end Driver

end Moving.Assembly
