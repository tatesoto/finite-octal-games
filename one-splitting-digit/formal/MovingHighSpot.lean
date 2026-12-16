import MovingStrokeStart
import MovingDemandPalette

/-! Concrete finite-colour coordinates used by both condition checks.
A virtual N stands for the high odd offsets below Q. -/
namespace Moving.AddressBook
open Moving.Addr Moving.Catalogue Moving.Early

structure Awake (I : Ink) : Prop where
  bit : ∀ k t, I.bit k t → 27*I.s≤t
  record : ∀ t, I.record t → 27*I.s≤t

structure Stamp (n : Nat) (I : Ink) (z : Mark) (i v : Nat) : Prop where
  label : Demand.labelled n z v
  time : (Demand.info (Demand.role n z)).lead*I.s≤i
  special : ∀ k, z=.X k → v=11 → 9*I.s≤i
  first : (Demand.info (Demand.role n z)).early → i≤(Demand.info (Demand.role n z)).lead*I.s+1

structure HighSpot (n : Nat) (I : Ink) (x v : Nat) (z : Mark) (i j : Nat) : Prop where
  valid : z.valid n
  coord : x+j*radix n=loc n z+i*span n
  label : Demand.labelled n z v
  time : (Demand.info (Demand.role n z)).lead*I.s≤i
  index : j=0 ∨ j=2 ∨ z=.N
  special : ∀ k, z=.X k → v=11 → 9*I.s≤i
  crown_eq : z=.Q → x=crown n
  towerQ : z=.Q → i=0 ∧ j=0 ∧ v=5
  towerN : z=.N → i=0 ∧ j%2=1 ∧ 3≤j ∧ j≤2*depth n+1 ∧ v=4
  data : z≠.Q → z≠.N → ∃ l, l<4 ∧ v=I.stripe z i j l
  first : (Demand.info (Demand.role n z)).early → i≤(Demand.info (Demand.role n z)).lead*I.s+1
  high : 4≤v

variable {n i j x y v l : Nat} {z : Mark} {G : Int → Prop} {I : Ink}

theorem awake {ι : Type} {d r t : ι} {V : ι → Sig} {N : Switch.Program ι} {s L : Nat}
    (A : Index d r t) (h : Switch.Solves (27*s) L N V) : Awake (system A s V) :=
  ⟨fun _ _ ⟨_,_,_,v⟩ => ((h _ _).mp v).1,fun _ v => ((h _ _).mp v).1⟩

theorem Awake.sum (a : Awake I) (h : both (I.bit i) (I.bit j) x) : 54*I.s≤x := by
  obtain ⟨b,c,hb,hc,e⟩ := h
  have := a.bit _ _ hb
  have := a.bit _ _ hc
  omega

theorem HighSpot.coarse (hn : 15≤n) (q : HighSpot n I x v z i j) :
    (x:Int)=z.addr n+(i:Int)*C (ell n)-(j:Int)*R (ell n) := by
  have h := congrArg (fun a : Nat => (a:Int)) q.coord
  simp only [Int.natCast_add,Int.natCast_mul,radix_eq,span_eq,loc_ok hn q.valid] at h
  omega

theorem HighSpot.column (hn : 15≤n) (q : HighSpot n I x v z i j) :
    (x:Int)%R (ell n)=z.addr n%R (ell n) := by
  rw [q.coarse hn,(formula (ell n)).2,←Int.mul_assoc,Int.sub_mul_emod_self_right,
      Int.add_mul_emod_self_right]

theorem HighSpot.normal (q : HighSpot n I x v z i j) (e : z≠.N) : j=0 ∨ j=2 :=
  q.index.imp_right (fun h => h.resolve_right e)

theorem HighSpot.light (q : HighSpot n I x v z i j) : v≤17 := by
  by_cases c : z=.Q
  · have := q.towerQ c;omega
  by_cases m : z=.N
  · have := q.towerN m;omega
  obtain ⟨l,hb,rfl⟩ := q.data c m
  rcases tag_stripe I z i j (.inl hb) with h|⟨_,b,_,_,_,h⟩
  · have := h.low;omega
  · unfold Moving.Terminal.offset at h;split at h <;> omega

end Moving.AddressBook
