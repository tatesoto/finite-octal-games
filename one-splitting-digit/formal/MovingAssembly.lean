import MovingStored

/-! From a logical event specification to the exact contract of the
game board. The logical tape program is a premise, not an axiom and
not constructed here. No physical count, gap or period is assumed. -/
namespace Moving.Assembly
open StopOctal Binary Moving.Early Moving.Frame Moving.Frame.Network Moving.Serial

structure Run (a : Parameters) (s : Nat) (P : Pulse) (w : Bits) where
  A : Nat
  L : Nat
  b : Nat
  fits : Fits s a.beta A L b
  mult : a.M=256
  seed : a.seed=9
  ι : Type
  keys : List ι
  allKeys : Covers keys
  B : Frame.System.Table ι
  x : ι → Sig
  y : ι → Sig
  physical : Frame.System.Physical A L b B x y
  extra : List Sig
  support : ∀ X, X∈extra → Timing.Gate A L b (Frame.System.evolve L B) X
  path : Path
  R : ι
  D : ι
  recs : Frame.System.evolve L B R = path.logical (P.R w)
  dels : Frame.System.evolve L B D = path.logical (P.D w)
  ends : (P.stats w).halt → ∀ i, Per (Frame.System.evolve L B i) (256*L+1)
  runs : ¬(P.stats w).halt → ∃ i,
    Frame.System.evolve L B i = fun n => ∃ r : Nat, 51*16^r=n

/-- This last local inequality is a board property. No time comparison
between machine steps and the game is included in it. -/
def Ceiling (a : Parameters) (s : Nat) (V : Signals) (g : Nat → Nat) :=
  ∀ n, ∃ j, (size (fun i => a.W s≤i ∧ i≤n ∧ V.recs i)).has j ∧ g n≤49+4*j

namespace Run
variable {a : Parameters} {s : Nat} {P : Pulse} {w : Bits}
variable (r : Run a s P w)

def wires := observe r.A r.L r.b r.keys r.x r.y r.extra

def signals : Signals where
  del := r.x r.D
  recs := r.x r.R
  gates := display r.wires

theorem frame : a.F s=256*r.L := by
  rw [Parameters.F,r.mult,r.fits.hl]
  omega

theorem window : a.W s=50*(256*r.L) := by rw [Parameters.W,r.frame]

theorem recorded : r.signals.recs=store r.A r.L 128 (r.path.logical (P.R w)) := by
  change r.x r.R=_
  rw [((Frame.System.solution r.fits).mp r.physical).1,Frame.System.copy,r.recs]

theorem deleted : r.signals.del=store r.A r.L 128 (r.path.logical (P.D w)) := by
  change r.x r.D=_
  rw [((Frame.System.solution r.fits).mp r.physical).1,Frame.System.copy,r.dels]

theorem contains :
    Contains r.A r.L r.b (Frame.System.evolve r.L r.B) r.wires := by
  obtain ⟨hx,hy⟩ := (Frame.System.solution r.fits).mp r.physical
  rw [wires,hx,hy]
  exact trace r.allKeys r.support

theorem programmed : Programmed a s r.signals (P.stats w) := by
  have q := verdict r.fits r.contains r.ends r.runs
  constructor
  · rw [r.window,r.deleted]
    exact r.path.measure r.fits _
  · rw [r.window,r.deleted]
    exact r.path.spread r.fits _
  · rw [r.window,r.recorded]
    exact r.path.measure r.fits _
  · rw [r.recorded,r.seed]
    exact r.path.ranks r.fits _
  · exact q.1
  · rw [r.frame]
    exact q.2

theorem raises (n k : Nat)
    (h : (size (fun i => a.W s≤i ∧ i≤n ∧ r.signals.recs i)).has k) :
    k≤hits (P.R w) (n+1) := by
  classical
  rw [r.window,r.recorded] at h
  let S := Tail (50*(256*r.L)) (store r.A r.L 128 (r.path.logical (P.R w)))
  let y (i : Nat) := decide (S i)
  have e : Lookup.Delay (r.path.cell r.L) (P.R w) y := by
    intro i
    exact decide_eq_true_eq.to_iff.trans (r.path.stored r.fits i)
  apply Nat.le_trans _ (e.early (r.path.grows (by have := r.fits.hbound;omega)) (n+1))
  apply Hits.upper
  exact packing_mono (fun i hi => ⟨Nat.lt_succ_of_le hi.2.1,
    decide_eq_true (show S i from ⟨hi.1,hi.2.2⟩)⟩) h

variable {g : Nat → Nat} {v : Nat → Prop}

theorem timed (c : Compiled a s r.signals g v) (z : Ceiling a s r.signals g) :
    Timed P w a.floor g (diff v (Loss g) (a.T s)) := by
  constructor
  · intro n
    obtain ⟨j,hj,hg⟩ := z n
    have := r.raises n j hj
    rw [a.guarded r.seed]
    omega
  · have bound (i : Nat) : 19*s≤r.path.cell r.L i := by
      have := (a.frame s).2
      rw [r.window] at this
      have := r.path.late r.L i
      omega
    have hl : 0<r.L := by have := r.fits.hbound;omega
    refine ⟨fun i => addr a.Z (19*s) a.C (r.path.cell r.L i),
      fun h => addr_lt _ a.pos (bound _) (r.path.grows hl h),?_⟩
    intro n hn
    rw [c.discrepancies,r.window,r.deleted] at hn
    obtain ⟨i,_,hi,rfl⟩ := hn
    obtain ⟨t,rfl,ht⟩ := (r.path.stored r.fits i).mp hi
    exact ⟨t,ht,rfl⟩

theorem result (c : Compiled a s r.signals g v) (z : Ceiling a s r.signals g) :
    Events a s g v (P.stats w) ∧ Timed P w 49 g (diff v (Loss g) (a.T s)) :=
  ⟨bridge c r.programmed,a.guarded r.seed ▸ r.timed c z⟩

end Run
end Moving.Assembly
