import ShortAbsorb
import ShortUniform

/-! Uniform selection by a partial program that returns to its origin.
    Outside the timed instances no correctness hypothesis is used. -/
set_option autoImplicit false
namespace FixedOctal.Absorb
open StopOctal Steps FixedOctal.Synthesis.Observation

variable {Q A : Type} [Listed Q] [DecidableEq Q] [Listed A] [DecidableEq A]

def ink (low high neg : A) (r : Nat) (z : Int) : A :=
  if z<0 then neg else if r.testBit z.toNat then high else low

theorem coded_ink (low high neg : A) (r : Nat) :
    Tape.seedBits (Listed.code low) (Listed.code high) (Listed.code neg) r =
      (fun z=>Listed.code (ink low high neg r z)) := by
  funext z
  by_cases h : z<0
  · simp [Tape.seedBits,ink,h]
  · cases e:r.testBit z.toNat <;> simp [Tape.seedBits,ink,h,e]

def decides (M : Single.CPU Q A) (label:Q→Bool) (low high neg:A)
    (c:Nat) (x:Bits.Word) (b:Bool) : Prop :=
  ∃ n, n<Block.observation c x ∧ ∃ u:Single.Conf Q A,
    iter (Single.step M) ⟨M.start,0,ink low high neg (Block.tape c x)⟩ n=some u ∧
    Single.step M u=none ∧ u.pos=0 ∧ label u.pc=b

omit [Listed Q] [DecidableEq Q] [Listed A] [DecidableEq A] in
theorem accepts_from (M : Single.CPU Q A) (label:Q→Bool) (low high neg:A)
    (u:Int→A) {c:Nat} {x:Bits.Word} {b:Bool} {n:Nat} {v:Single.Conf Q A}
    (init : ∀z, u z=if z<0 then neg else if (Block.tape c x).testBit z.toNat then high else low)
    (h : iter (Single.step M) ⟨M.start,0,u⟩ n=some v)
    (halt : Single.step M v=none) (here : v.pos=0) (answer : label v.pc=b)
    (time : n<Block.observation c x) :
    decides M label low high neg c x b := by
  have e : u=ink low high neg (Block.tape c x) := funext init
  exact ⟨n,time,v,by rw [←e];exact h,halt,here,answer⟩

theorem seen_iff (M : Single.CPU Q A) (label:Q→Bool) (low high neg:A)
    {c:Nat} {x:Bits.Word} {b:Bool}
    (s:decides M label low high neg c x b) :
    seen (compiled M label) (Listed.code low) (Listed.code high) (Listed.code neg) c x
      ↔ b=true := by
  obtain ⟨n,time,u,h,halt,here,l⟩ := s
  unfold seen
  rw [coded_ink]
  have r := reported M label _ h halt here time
  exact ⟨fun g=>l ▸ r.2.symm.trans g.2,fun g=>⟨r.1,r.2.trans (l.trans g)⟩⟩

theorem selection (M : Single.CPU Q A) (label:Q→Bool) (low high neg:A) :
    ∃ (N : Nat) (C : Circuit.Design N) (i : Fin N),∀ c,3≤c → ∀ f:Bits.Word→Bool,
      (∀x,decides M label low high neg c x (f x)) →
      Port.Selects c (fun t => Block.threshold c≤t ∧ Circuit.run C (Block.threshold c) t i)
        (fun x=>f x=true) := by
  obtain ⟨N,C,i,h⟩ := uniform (compiled M label) (Listed.code low)
    (Listed.code high) (Listed.code neg)
  refine ⟨N,C,i,fun c hc f a t ht=>?_⟩
  rw [h c hc t ht]
  exact exists_congr (fun x=>and_congr (seen_iff _ _ _ _ _ (a x)) Iff.rfl)

end FixedOctal.Absorb

