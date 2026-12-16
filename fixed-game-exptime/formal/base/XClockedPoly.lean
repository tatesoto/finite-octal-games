import XStackOrigin
import XUniversalMachine
import XMargin
import XDPUniversal
import ShortCPUJoin
import ShortParseTime

set_option autoImplicit false
namespace FixedOctal.ClockedPoly
open StopOctal Steps Listed FixedOctal Bits Cost Effective
open FixedOctal.Synthesis.Observation

theorem polynomial_clock (A p d m : Nat) :
    ∃ c,m≤c ∧ 3≤c ∧ ∀ n,
       A*(c*(n+3)+2^(d*(n+1)))^p<Block.observation c (List.replicate n false) := by
  obtain ⟨c,a,b,_,h⟩ := ClockMargin.uniform_clock A p d 0 m
  exact ⟨c,a,b,fun n=>by simpa [Block.observation] using h n⟩

def parserCost (K : Nat) := (10*(K+1))*(2*(10*(K+1))+5)

theorem parser_cost_bound (K T : Nat) (hK : 1≤K) :
    parserCost K+T+2≤1000*(K+T)^2 := by
  let z := K+T
  have hz : 1≤z := by dsimp [z];omega
  have ha : 10*(K+1)≤20*z := by dsimp [z];omega
  have hb : 2*(10*(K+1))+5≤45*z := by omega
  have hab := Nat.mul_le_mul ha hb
  have hp : 20*z*(45*z)=900*z^2 := by rw [Nat.pow_succ,Nat.pow_one];ac_rfl
  rw [hp] at hab
  have hy : z≤z^2 := by
    rw [Nat.pow_succ,Nat.pow_one]
    exact Nat.le_mul_of_pos_right _ (by omega)
  have ht : T≤z := Nat.le_add_left _ _
  change parserCost K+T+2≤1000*z^2
  unfold parserCost
  omega

/-- For a *fixed* finite-control interpreter, select an arbitrarily
large input scale whose explicit clock dominates both the binary-block
unpacking time and all source computations. -/
theorem reusable {f : Word → Bool}
    (h : PolyB (inputCtx (id : Word → Word)) (fun x => 2^(x.length+1)) f) :
    ∃ (B : Assembler.Block) (_d : Nat), ∀ lower,∃ c,lower≤c ∧ 3≤c ∧ ∀ x,
      Absorb.decides (Join.cpu (Parse.parser (StackOrigin.regs B)) (StackOrigin.N B))
        (Join.label (Q:=Parse.Q) (StackOrigin.label B)) (Join.cell false)
        (Join.cell true) (Join.cell false) c x (f x) := by
  obtain ⟨B,d,hd⟩ := StackOrigin.bounded h
  refine ⟨B,d,fun lower=>?_⟩
  obtain ⟨c,cl,hc,_,bound⟩ := ClockMargin.uniform_clock 1000 2 d 0 lower
  refine ⟨c,cl,hc,fun x=>?_⟩
  let K := c*(x.length+3)
  let L := 10*(K+1)
  have r := Parse.parser_ok (StackOrigin.regs B) hc x
  have t := hd x
  have j : L*(2*L+5)+2^(d*(x.length+1))+2 < Block.observation c x := by
    apply Nat.lt_of_le_of_lt (parser_cost_bound K _ ?_)
    · simpa [Block.observation,K] using bound x.length
    · exact Nat.succ_le_of_lt (Nat.mul_pos (show 0<c by omega) (show 0<x.length+3 by omega))
  exact Join.correct (Parse.parser (StackOrigin.regs B)) (StackOrigin.N B)
    (StackOrigin.label B) c x x .done (Parse.halted _) K L r _ (f x) t j

/-- The actual game circuit implementing the chosen E-language is
fixed *before* a suitable radix is chosen. -/
theorem selections {f : Word → Bool}
    (h : PolyB (inputCtx (id : Word → Word)) (fun x => 2^(x.length+1)) f) :
    ∃ (N : Nat) (C : Circuit.Design N) (i : Fin N),∀ lower,∃ c,lower≤c ∧ 3≤c ∧
      Port.Selects c (fun t => Block.threshold c≤t ∧ Circuit.run C (Block.threshold c) t i)
        (fun x=>f x=true) := by
  classical
  obtain ⟨B,d,hd⟩ := reusable h
  obtain ⟨N,C,i,g⟩ := Absorb.selection (Join.cpu (Parse.parser (StackOrigin.regs B)) (StackOrigin.N B))
    (Join.label (Q:=Parse.Q) (StackOrigin.label B))
      (Join.cell false) (Join.cell true) (Join.cell false)
  refine ⟨N,C,i,fun lower=>?_⟩
  obtain ⟨c,hc,h3,w⟩ := hd lower
  exact ⟨c,hc,h3,g c h3 f w⟩

theorem standard_selections (b : Nat) :
    ∃ (N : Nat) (C : Circuit.Design N) (i : Fin N),∀ lower,∃ c,lower≤c ∧ 3≤c ∧
      Port.Selects c (fun t => Block.threshold c≤t ∧ Circuit.run C (Block.threshold c) t i)
        (Mass.Language Universal.universal b) :=
  selections (Universal.mass_poly_exp _ Universal.universal_poly b)

end FixedOctal.ClockedPoly

