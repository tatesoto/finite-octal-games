import MovingImages

/-! Parts of the construction used in the composition, split into two
independent contracts. Neither physical realization nor the implementation
of arbitrary programs by delayed circuits is postulated as an axiom.
The bridge theorem has both contracts as explicit hypotheses. -/
namespace Moving
open StopOctal

structure Parameters where
  seed : Nat
  installed : 0<seed
  C : Nat
  Z : Nat
  d : Nat
  M : Nat
  beta : Nat
  pos : 0<C
  multiplier : 0<M
  offset : 0<beta

namespace Parameters
def floor (a : Parameters) := 13+4*a.seed
theorem original (a : Parameters) (h : a.seed=60) : a.floor=253 := by simp [floor,h]
theorem guarded (a : Parameters) (h : a.seed=9) : a.floor=49 := by simp [floor,h]
def F (a : Parameters) (s : Nat) := 8*a.M*(s+a.beta)
def W (a : Parameters) (s : Nat) := 50*a.F s
def T (a : Parameters) (s : Nat) := addr a.Z (19*s) a.C (a.W s)
def r (a : Parameters) (s : Nat) := a.d+s*a.C
def period (a : Parameters) (s : Nat) := a.C*(a.F s*(a.F s+1))

theorem frame (a : Parameters) (s : Nat) : 0<a.F s ∧ 49*s≤a.W s := by
  have h := Nat.le_mul_of_pos_left (s+a.beta) a.multiplier
  have := a.offset
  unfold W F
  rw [Nat.mul_assoc]
  omega

theorem covered (a : Parameters) (s : Nat) : a.Z+30*s*a.C ≤ a.T s := by
  have hh := (a.frame s).2
  exact Nat.add_le_add_left (Nat.mul_le_mul_right a.C (show 30*s≤a.W s-19*s by omega)) _
end Parameters

structure Signals where
  del : Nat → Prop
  recs : Nat → Prop
  gates : Nat → Nat → Prop

structure Stats where
  halt : Prop
  u : Count
  v : Count
  stopped : halt → u.finite ∧ v.finite

def Loss (g : Nat → Nat) := fun n => g n=0

def Consecutive (g : Nat → Nat) :=
  ∀ q, 4≤q → (∃ n, g n=4*q) ∧ (∃ n, g n=4*q+1)

def Height (base : Nat) (g : Nat → Nat) (u : Count) :=
  ∀ k, (Count.sup g).has k ↔ ∃ m, u.has m ∧ k≤base+4*m

theorem Height.bounded {base : Nat} {g : Nat → Nat} {u : Count} (h : Height base g u) :
    (∃ b, ∀ n, g n≤b) ↔ u.finite := by
  rw [←Count.finite_sup]
  constructor
  · rintro ⟨k,hk⟩
    refine ⟨k,fun j hj => ?_⟩
    have := hk (base+4*j) ((h _).mpr ⟨j,hj,Nat.le_refl _⟩)
    omega
  · rintro ⟨k,hk⟩
    refine ⟨base+4*k,fun i hi => ?_⟩
    obtain ⟨j,hj,h1⟩ := (h i).mp hi
    have := hk j hj
    omega

theorem Height.exact {base : Nat} {g : Nat → Nat} {u : Count} (h : Height base g u)
    {k : Nat} (e : u=Count.of k) :
    (∀ n, g n≤base+4*k) ∧ ∃ n, g n=base+4*k := by
  subst u
  have bound (n : Nat) : g n≤base+4*k := by
    obtain ⟨m,hm,hv⟩ := (h (g n)).mp ⟨n,Nat.le_refl _⟩
    change m≤k at hm
    omega
  obtain ⟨n,hn⟩ := (h (base+4*k)).mpr ⟨k,Nat.le_refl _,Nat.le_refl _⟩
  exact ⟨bound,n,Nat.le_antisymm (bound n) hn⟩

/-- Consequences needed from Lemma 6, not its physical construction.
The erasure law is represented as a biconditional together with hit. -/
structure Compiled (a : Parameters) (s : Nat) (V : Signals)
    (g : Nat → Nat) (p : Nat → Prop) : Prop where
  reference : Least p a.C
  height : ∀ k, (Count.sup g).has k ↔ k≤14 ∨
    ∃ j, (packing s V.recs).has j ∧ k≤13+4*j
  erasure : ∀ n, a.Z+30*s*a.C ≤ n →
    (Loss g n ↔ p n ∧ ¬image a.Z (19*s) a.C V.del n)
  hit : ∀ n, a.Z+30*s*a.C ≤ n → image a.Z (19*s) a.C V.del n → p n
  pairs : ¬(size V.recs).finite → Consecutive g
  lift : ∀ h, Per g h ↔
    (size V.recs).finite ∧ a.C∣h ∧ Per V.gates (h/a.C)

/-- Consequences needed from Lemma 7, independent of the address layout. -/
structure Programmed (a : Parameters) (s : Nat) (V : Signals) (E : Stats) : Prop where
  deletions : size (Tail (a.W s) V.del) = E.v
  sparse : Sparse (Tail (a.W s) V.del)
  records : size (Tail (a.W s) V.recs) = E.u
  rank : packing s V.recs=Count.add a.seed E.u
  gates : EP V.gates ↔ E.halt
  least : E.halt → Least V.gates (a.F s*(a.F s+1))

/-- Logical and numerical content of Lemma 3 for a fixed input. -/
structure Events (a : Parameters) (s : Nat) (g : Nat → Nat)
    (p : Nat → Prop) (E : Stats) : Prop where
  sg : EP g ↔ E.halt
  least_sg : EP g → Least g (a.period s)
  height : Height a.floor g E.u
  pairs : ¬E.u.finite → Consecutive g
  reference : Least p a.C
  losses : size (diff p (Loss g) (a.T s))=E.v
  erased : ∀ n, diff p (Loss g) (a.T s) n → p n ∧ ¬Loss g n
  sparse : Sparse (diff p (Loss g) (a.T s))
  outcome : EP (Loss g) ↔ E.v.finite
  least_loss : EP (Loss g) → Least (Loss g) a.C

variable {a : Parameters} {s : Nat} {V : Signals} {E : Stats} {g : Nat → Nat}
  {p : Nat → Prop}

theorem Compiled.discrepancies (b : Compiled a s V g p) :
    diff p (Loss g) (a.T s) = image a.Z (19*s) a.C (Tail (a.W s) V.del) := by
  have hw : 19*s≤a.W s := by have := (a.frame s).2; omega
  rw [←image_cut _ a.pos hw]
  ext n
  by_cases ht : a.T s≤n
  · have hl := Nat.le_trans (a.covered s) ht
    change (_ ∧ ¬ (p n ↔ Loss g n)) ↔ a.T s≤n ∧ _
    rw [b.erasure n hl]
    constructor
    · rintro ⟨hn,h⟩
      exact ⟨hn,Classical.byContradiction fun h' => h ⟨fun e => ⟨e,h'⟩,And.left⟩⟩
    · rintro ⟨hn,h⟩
      exact ⟨hn,fun e => (e.mp (b.hit n hl h)).2 h⟩
  · exact iff_of_false (fun e => ht e.1) (fun e => ht e.1)

theorem bridge (b : Compiled a s V g p) (q : Programmed a s V E) :
    Events a s g p E := by
  have hw : 19*s≤a.W s := by have := (a.frame s).2; omega
  have hr : (size V.recs).finite ↔ E.u.finite := by
    rw [←q.records]; exact (tail_finite 0 (a.W s) V.recs).symm
  have hsg : EP g → E.halt := by
    intro he
    obtain ⟨h,hh⟩ := ep_iff.mp he
    exact q.gates.mp (ep_iff.mpr ⟨_,((b.lift h).mp hh).2.2⟩)
  have hs (h : E.halt) : Least g (a.period s) := by
    have e := q.least h
    refine ⟨(b.lift _).mpr ⟨hr.mpr (E.stopped h).1, ⟨a.F s*(a.F s+1),rfl⟩,?_⟩,?_⟩
    · rw [Parameters.period,Nat.mul_div_cancel_left _ a.pos]
      exact e.1
    · intro k hk
      obtain ⟨_,hd,hp⟩ := (b.lift _).mp hk
      have le := Nat.mul_le_mul_left a.C (e.2 _ hp)
      rw [Nat.mul_div_cancel' hd] at le
      exact le
  have hd : size (diff p (Loss g) (a.T s))=E.v := by
    rw [b.discrepancies,image_card _ _ a.pos,tail_merge hw,q.deletions]
  have hp : Sparse (diff p (Loss g) (a.T s)) := by
    rw [b.discrepancies]
    apply Sparse.image _ _ a.pos
    rw [tail_merge hw]
    exact q.sparse
  obtain ⟨e1,e2⟩ := sparse_outcome b.reference hp
  rw [hd] at e1 e2
  refine ⟨⟨hsg,fun h => ep_iff.mpr ⟨_,(hs h).1⟩⟩,fun h => hs (hsg h),?_,
    fun hu => b.pairs (mt hr.mp hu),b.reference,hd,?_,hp,e1,fun e => e2 (e1.mp e)⟩
  · intro k
    rw [b.height,q.rank,Parameters.floor]
    have := a.installed
    constructor
    · rintro (h|⟨j,hj,hk⟩)
      · exact ⟨0,E.u.zero,by omega⟩
      · exact ⟨j-a.seed,hj,by omega⟩
    · rintro ⟨m,hm,hk⟩
      exact .inr ⟨m+a.seed,by change E.u.has (m+a.seed-a.seed); rwa [Nat.add_sub_cancel],by omega⟩
  · intro n hn
    have ht := Nat.le_trans (a.covered s) hn.1
    have h1 : ¬Loss g n := fun e => hn.2 ⟨fun _ => e,fun f => ((b.erasure n ht).mp f).1⟩
    exact ⟨Classical.byContradiction fun e => hn.2 (iff_of_false e h1),h1⟩

end Moving
