import MovingTapeTrace

/-!
An explicit logical circuit for *any* fixed byte-fed one-head machine.
The remaining programming interface is sequential I/O on that machine.
It makes no assumptions on the logical trace, the grid, the geometry
of the simulated head, silence of auxiliary bits or physical gates.
-/
namespace Moving.Lattice
open StopOctal Binary Moving.Frame Moving.Assembly Moving.Serial
open StopOctal.Second.Universal (unrank)

structure ParametersOK (L : Line) : Prop where
  mult : L.a.M=256
  seed : L.a.seed=9
  beta : 1<L.a.beta
  small : 10*(2008*(27*L.a.beta+1))<8*(L.s 0+L.a.beta)
  scale : ∃ k, ∀ e, L.s e+L.a.beta=2^k*(2*e+1)

namespace ParametersOK
variable {L : Line}

theorem fits (h : ParametersOK L) (e : Nat) :
    Fits (L.s e) L.a.beta (27*L.s e) (8*(L.s e+L.a.beta)) (27*L.a.beta+1) := by
  obtain ⟨k,w⟩ := h.scale
  have he : L.s 0+L.a.beta ≤ L.s e+L.a.beta := by
    rw [w,w]
    exact Nat.mul_le_mul_left _ (by omega)
  exact Reset.align (M:=256) (F:=256*(8*(L.s e+L.a.beta)))
    rfl rfl rfl h.beta (by decide) (by decide) rfl rfl (by have := h.small;omega)

theorem index (h : ParametersOK L) (e : Nat) :
    ∃ p, 8*(L.s e+L.a.beta)=2^p*(2*e+1) := by
  obtain ⟨k,w⟩ := h.scale
  exact ⟨3+k,by rw [w,Nat.pow_add,Nat.mul_assoc]⟩

end ParametersOK

namespace Device
variable {q a : Nat} (d : Device q a) {Q : Pulse} {u : Parameters}
  {s : Nat} {w : Bits} {L : Line}

def design : Uniform.Design (Key (Tape.Record q a)) where
  keys := keys (Tape.records q a)
  allKeys := covers Tape.records_complete
  B := table d.update d.flags
  R := .out 0
  D := .out 1
  S := .out 2
  T := .always
  reader := .src
  front := embedded _ _

def emits (ℓ : Nat) (Q : Pulse) (w : Bits) :=
  ∃ f, Expands f ∧ Lookup.Delay f (Q.R w) (d.report ℓ 0) ∧
    Lookup.Delay f (Q.D w) (d.report ℓ 1) ∧ Lookup.Delay f (Q.H w) (d.report ℓ 2)

/-- A fixed tape interpreter, not a call oracle. Input on positive cell
t is byte t of 51/(256·ℓ+1). The three output tests are on head states. -/
def Interpreter (Q : Pulse) :=
  ∀ ℓ e, (∃ p, ℓ=2^p*(2*e+1)) → d.emits ℓ Q (unrank e)

theorem logical (hm : u.M=256) (hs : u.seed=9)
    (fit : Fits s u.beta (27*s) (8*(s+u.beta)) (27*u.beta+1))
    (H : d.emits (8*(s+u.beta)) Q w) :
    Nonempty (Uniform.Logic d.design u s Q w) := by
  let ℓ := 8*(s+u.beta)
  have hp : 0<ℓ := by unfold ℓ;have := u.offset;omega
  obtain ⟨f,hf,hR,hD,hH⟩ := H
  let E := System.logical ℓ (table d.update d.flags)
  have a := d.trace ℓ 0 hf _ hR
  have b := d.trace ℓ 1 hf _ hD
  have g := d.trace ℓ 2 hf _ hH
  have stop_eq : Reader.Seen (System.evolve ℓ (table d.update d.flags) (.out 2)) ↔
      (Q.stats w).halt := by
    rw [stop hp E,g]
    exact ⟨fun ⟨_,i,_,hi⟩ => ⟨i,hi⟩,fun ⟨i,hi⟩ => ⟨_,i,rfl,hi⟩⟩
  have allR := d.first_stop ℓ hf hH hR (fun i j z hj => (Q.last w i j z hj).1)
  have allD := d.first_stop ℓ hf hH hD (fun i j z hj => (Q.last w i j z hj).2.1)
  exact ⟨⟨hm,hs,fit,⟨d.path ℓ,f,hf⟩,
    (survives hp E 0 allR).trans a,(survives hp E 1 allD).trans b,
    stop_eq,fun z => quiet E (stop_eq.mpr z)⟩⟩

theorem machine (p : ParametersOK L) (e : d.Interpreter Q) :
    Uniform.Machine L Q d.design :=
  fun i => d.logical p.mult p.seed (p.fits i) (e _ i (p.index i))

end Device

open Moving.Registry Moving.Terminal

theorem fixed_grid :
    ∃ (Q : Pulse) (M : Binary.Program), Pulse.realizes M Q ∧ Lookup.Preserves Q ∧
      ∀ {q a : Nat} (d : Device q a), ∃ K : Uniform.Fabric d.design, ∀ L : Line,
      ParametersOK L → d.Interpreter Q → Nonempty (Uniform.Spatial L d.design K) →
      Classifies L ∧ L.a.floor=49 ∧ OnsetDegrees L ∧
        SlowLine L ∧ RowCounts L Q ∧ Base L := by
  obtain ⟨Q,M,hM,h,t⟩ := Uniform.fixed_network
  refine ⟨Q,M,hM,h,fun d => ?_⟩
  obtain ⟨K,he⟩ := t d.design
  exact ⟨K,fun L p e => he L (d.machine p e)⟩

end Moving.Lattice
