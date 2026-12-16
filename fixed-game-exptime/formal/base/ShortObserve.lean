import ShortTape
import ShortWorld
import ShortValid
import ShortIndex
import ShortExtract
import XReadout

/-! Sampling the actual head of each initialized machine at one literal
positive address per word. The universal machine and threshold can be
fixed after extraction: the entire observation circuit is uniform in c. -/
namespace FixedOctal.Synthesis.Observation
open Pack Block StopOctal.Tape Tapes

variable {P : Type} {q a : Nat}

def sample (c : Nat) (x : Bits.Word) : Point :=
  ⟨observation c x,observation c x,tape c x⟩

def seen (M : Machine q a) (low high neg : Fin a) (c : Nat) (x : Bits.Word) :=
  let run := Tape.evolve M (Tape.seedBits low high neg (tape c x)) (observation c x)
  run.head=0 ∧ M.report run.state=true

def eligible (c : P → Nat) : Lang P :=
  plus (plus (fun _ t => t=1) (fun p t => ∃ k, 2≤k ∧ t=5*64^(c p*k)))
    (fun p t => ∃ r,validTape (c p) r ∧ (t:Int)=16*spread r)

theorem candidate {c : P → Nat} {p : P} (hc : 3≤c p)
    (t : Nat) (i : Point) (g : (t:Int)=grid i) :
    (eligible c p t ∧ i.r<i.i ∧ i.i≤2*i.r) ↔
      ∃ x : Bits.Word,i=sample (c p) x := by
  constructor
  · rintro ⟨⟨u,v,_,_,h,⟨u₁,u₂,_,_,e,rfl,k,hk,d⟩,r,hr,l⟩,small,big⟩
    have w : grid i=grid ⟨2^(c p*k),2^(c p*k),r⟩ := by
      have de := congrArg Int.ofNat d
      simp only [Int.ofNat_eq_natCast,Int.natCast_mul,Int.natCast_pow] at de
      rw [show ((64:Nat):Int)=64 by rfl,show ((5:Nat):Int)=5 by rfl] at de
      rw [←g]
      simp only [grid,spread_pow]
      omega
    have y := grid_inj w
    subst i
    obtain ⟨x,rfl,rfl⟩ := (valid_tape_iff hc hk).mp ⟨hr,small,big⟩
    exact ⟨x,rfl⟩
  · rintro ⟨x,rfl⟩
    have s := tape_range hc x
    refine ⟨?_,s⟩
    let k := x.length+2
    have z : 0<spread (tape (c p) x) := by
      have l := (tape_bits hc x 0 (c p-1) (by omega)).mpr ⟨by omega,.inl rfl⟩
      rw [Nat.zero_mul,Nat.add_zero] at l
      have u : tape (c p) x≠0 := by intro e;rw [e] at l;simp at l
      have eq : spread (tape (c p) x)≠0 := by
        intro h
        have m : grid ⟨0,0,tape (c p) x⟩=grid ⟨0,0,0⟩ := by simp [grid,h,spread_zero]
        exact u (congrArg Point.r (grid_inj m))
      have := spread_nonnegative (tape (c p) x)
      omega
    have d : 0<(64:Nat)^(c p*k) := Nat.pow_pos (by decide)
    refine ⟨1+5*64^(c p*k),(16*spread (tape (c p) x)).toNat,by omega,by omega,?_,
      ⟨1,5*64^(c p*k),by decide,by omega,rfl,rfl,k,by unfold k;omega,rfl⟩,
      tape (c p) x,tape_ok hc x,by omega⟩
    have a : ((64^(c p*k):Nat):Int)=64^(c p*k) := by rw [Int.natCast_pow];rfl
    simp only [sample,observation,grid,spread_pow] at g
    unfold k at a ⊢
    omega

theorem reports (M : Machine q a) (low high neg : Fin a)
    (c : Nat) (x : Bits.Word) :
    reportSet M low high neg (sample c x) ↔ seen M low high neg c x :=
  diagonal M low high neg _ _

theorem supports (M : Machine q a) (low high neg : Fin a)
    {c : P → Nat} (hc : ∀ p,3≤c p)
    (diag : Built (fun p => threshold (c p)) (fun p t => ∃ k, 2≤k ∧ t=5*64^(c p*k)))
    (filt : Built (fun p => threshold (c p)) (fun p t => ∃ r,validTape (c p) r ∧ (t:Int)=16*spread r)) :
    Built (fun p => threshold (c p))
      (fun p t => ∃ x : Bits.Word,seen M low high neg (c p) x ∧ t=index (c p) x) := by
  have H := world (fun p => threshold (c p))
  have pr := Region.and (readCircuit M low high neg H) (Region.diagonalTests H)
  have ok : Built (fun p => threshold (c p)) (eligible c) :=
    (Ready.unit.plus diag).plus filt
  apply (Ready.and pr ok).congr
  intro p t _
  constructor
  · rintro ⟨⟨i,⟨a,b⟩,g⟩,d⟩
    obtain ⟨x,rfl⟩ := (candidate (hc p) t i g).mp ⟨d,b⟩
    exact ⟨x,(reports ..).mp a,Int.ofNat_inj.mp (g.trans (grid_index (hc p) x))⟩
  · rintro ⟨x,u,rfl⟩
    have g : (index (c p) x:Int)=grid (sample (c p) x) := (grid_index (hc p) x).symm
    have b := (candidate (hc p) _ _ g).mpr ⟨x,rfl⟩
    exact ⟨⟨_,⟨(reports ..).mpr u,b.2⟩,g⟩,b.1⟩

theorem select (M : Machine q a) (low high neg : Fin a)
    {c : P → Nat} (hc : ∀ p,3≤c p)
    (diag : Built (fun p => threshold (c p)) (fun p t => ∃ k, 2≤k ∧ t=5*64^(c p*k)))
    (filt : Built (fun p => threshold (c p)) (fun p t => ∃ r,validTape (c p) r ∧ (t:Int)=16*spread r)) :
    ∃ (N : Nat) (C : Circuit.Design N) (i : Fin N),∀ p,
      Port.Selects (c p) (fun t => threshold (c p)≤t ∧ Circuit.run C (threshold (c p)) t i)
        (seen M low high neg (c p)) := by
  obtain ⟨N,C,i,h⟩ := (supports M low high neg hc diag filt).design
  refine ⟨N,C,i,fun p t ht => ?_⟩
  change (_ ∧ Circuit.run C (threshold (c p)) t i) ↔ _
  rw [h p t ht]
  constructor
  · exact And.right
  · rintro z
    refine ⟨?_,z⟩
    obtain ⟨x,_,rfl⟩ := z
    exact Nat.le_of_lt (index_above _ _)

end FixedOctal.Synthesis.Observation

