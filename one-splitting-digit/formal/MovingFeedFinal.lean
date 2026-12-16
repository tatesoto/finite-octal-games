import MovingFeedRun
import MovingPalette
import MovingShell

/-!
A fixed source, a fixed one-head interpreter, one time table, one
circuit topology. Neither the absolute size of the board nor the
index being queried enters the construction of these finite objects.
The only outstanding premise below is the capped-colour board.
-/
namespace Moving.Feed
open StopOctal Binary WordCode Moving.Serial Moving.Lattice Moving.Assembly
open Moving.Registry Moving.Terminal

def stretch (a : Parameters) (k e : Nat) := 2^k*(2*e+1)-a.beta

theorem stretch_eq {a : Parameters} {k : Nat} (hk : a.beta≤2^k) (e : Nat) :
    stretch a k e+a.beta=2^k*(2*e+1) := by
  exact Nat.sub_add_cancel (Nat.le_trans hk (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)))

theorem stretch_affine {a : Parameters} {k : Nat} (hk : a.beta≤2^k) :
    Affine (stretch a k) := by
  refine ⟨2^k-a.beta,2^k*2,Nat.mul_pos (Nat.pow_pos (by decide)) (by decide),fun i => ?_⟩
  have e := stretch_eq hk i
  rw [Nat.mul_add,Nat.mul_one,←Nat.mul_assoc] at e
  omega

/-- Any demanded finite separation can be met after fixing all previous
parameters and the entire prefix. Every sufficiently large exponent works. -/
theorem prepare (a : Parameters) (U : OctalWord) (h : Clean U) (ref : Nat → Prop)
    (hm : a.M=256) (hs : a.seed=9) (hb : 1<a.beta) (B : Nat) :
    ∃ k₀, ∀ k, k₀≤k → ∃ L : Line, L.a=a ∧ L.U=U ∧ L.reference=ref ∧
      L.s=stretch a k ∧ ParametersOK L ∧ (∀ i, B<L.s i) := by
  let k₀ := B+U.length+a.beta+10*(2008*(27*a.beta+1))
  refine ⟨k₀,fun k hk => ?_⟩
  have hp : k<2^k := Nat.lt_two_pow_self
  unfold k₀ at hk
  have hb' : a.beta≤2^k := by omega
  have lo (i : Nat) : B+U.length<stretch a k i := by
    have u : 2^k≤2^k*(2*i+1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    have := stretch_eq hb' i
    omega
  have bound (i : Nat) : U.length<a.r (stretch a k i) := by
    have := lo i
    have := Nat.le_mul_of_pos_right (stretch a k i) a.pos
    unfold Parameters.r
    omega
  let L : Line := ⟨a,U,h,stretch a k,stretch_affine hb',bound,ref⟩
  refine ⟨L,rfl,rfl,rfl,rfl,⟨hm,hs,hb,?_,k,stretch_eq hb'⟩,fun i => ?_⟩
  · change 10*(2008*(27*a.beta+1))<8*(stretch a k 0+a.beta)
    rw [stretch_eq hb',Nat.mul_one]
    omega
  · change B<stretch a k i
    have := lo i
    omega

def Conclusions (Q : Pulse) (L : Line) :=
  Classifies L ∧ L.a.floor=49 ∧ OnsetDegrees L ∧ SlowLine L ∧ RowCounts L Q ∧ Base L

theorem fixed_interpreter :
    ∃ (Q : Pulse) (M : Binary.Program), Pulse.realizes M Q ∧ Lookup.Preserves Q ∧
      ∃ (q a : Nat) (d : Device q a), d.Interpreter Q ∧
      ∃ K : Uniform.Fabric d.design, ∀ L : Line,
      ParametersOK L → Nonempty (Uniform.Palette L d.design K) → Conclusions Q L := by
  obtain ⟨Q,M,hM,h,t⟩ := Uniform.bounded_palette
  obtain ⟨q,a,d,hd⟩ := interpreter Q
  obtain ⟨K,he⟩ := t d.design
  exact ⟨Q,M,hM,h,q,a,d,hd,K,fun L p => he L (d.machine p hd)⟩

/-- Realizing the finite-palette geometry for a single line suffices.
This is not an assertion that such a palette has been constructed. -/
theorem conditional :
    ∃ (Q : Pulse) (q a : Nat) (d : Device q a) (K : Uniform.Fabric d.design),
      d.Interpreter Q ∧
      ∀ (u : Parameters) (U : OctalWord) (ref : Nat → Prop) (B : Nat),
      u.M=256 → u.seed=9 → 1<u.beta → Clean U →
      ∃ k₀, ∀ k, k₀≤k → ∃ L : Line, L.a=u ∧ L.U=U ∧ L.reference=ref ∧
      L.s=stretch u k ∧ (∀ i, B<L.s i) ∧
      (Nonempty (Uniform.Palette L d.design K) → Conclusions Q L) := by
  obtain ⟨Q,_,_,_,q,a,d,hd,K,t⟩ := fixed_interpreter
  refine ⟨Q,q,a,d,K,hd,fun u U r B hm hs hb h => ?_⟩
  obtain ⟨k₀,p⟩ := prepare u U h r hm hs hb B
  refine ⟨k₀,fun k hk => ?_⟩
  obtain ⟨L,ha,hu,hr,he,hp,b⟩ := p k hk
  exact ⟨L,ha,hu,hr,he,b,t L hp⟩

end Moving.Feed
