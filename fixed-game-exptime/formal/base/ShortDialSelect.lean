import ShortDialTime
import ShortCPUJoin
import XStackOrigin
import XUniversalCorrect

set_option autoImplicit false
set_option maxHeartbeats 1200000

/-! One finite device, selected by the two-adic valuation of the
stride, covers the entire deterministic linear-exponent class. -/
namespace FixedOctal.Dial
open StopOctal Bits Cost ClockMargin
open FixedOctal Standard Universal StackOrigin

def selects {n : Nat} (C : Circuit.Design n) (i : Fin n) (c : Nat) (f : Word → Bool) : Prop :=
  Port.Selects c (fun t => Block.threshold c≤t ∧ Circuit.run C (Block.threshold c) t i)
    (fun x => f x=true)

theorem interpreter :
    ∃ (N : Nat) (C : Circuit.Design N) (i : Fin N) (A b : Nat),
    ∀ (name : Word) (d c : Nat), 3≤c → exactTwo (selector name d) c →
      (∀ m,A*(c*(m+3)+2^(d*(m+1)))^b<2^(c*(m+2))) →
      selects C i c (fun x => universal name x (2^(d*(x.length+1)))) := by
  have hw : Growth size (fun w : Word => w.length) :=
    (Growth.base size).bound (fun w => Nat.le_add_right _ _)
  obtain ⟨B,T,g,p⟩ := origin_of_poly execute_poly hw
  obtain ⟨A,b,ha⟩ := allowance g
  let M := Parse.wide (regs B)
  classical
  obtain ⟨n,C,i,h⟩ := Absorb.selection (Join.cpu M (StackOrigin.N B))
    (Join.label (StackOrigin.label B)) (Join.cell false) (Join.cell true) (Join.cell false)
  refine ⟨n,C,i,A,b,fun name d c hc he ok => h c hc _ ?_⟩
  intro x
  rw [←(packet_exact name x d hc he).1]
  exact Join.correct M (StackOrigin.N B) (StackOrigin.label B) c x (Parse.packet c x)
    (.inl .done) (Parse.wide_halted (regs B)) _ _
    (Parse.wide_ok (regs B) hc x) _ _ (p (Parse.packet c x))
    (Nat.lt_of_le_of_lt (ha name x d c hc he) (ok x.length))

theorem universal_threshold :
    ∃ (N : Nat) (C : Circuit.Design N) (i : Fin N) (A b : Nat),
    ∀ (f : Word → Bool), E f → ∃ e d, ∀ c, 3≤c → exactTwo e c →
      (∀ m,A*(c*(m+3)+2^(d*(m+1)))^b<2^(c*(m+2))) → selects C i c f := by
  obtain ⟨N,C,i,A,b,H⟩ := interpreter
  refine ⟨N,C,i,A,b,?_⟩
  rintro f ⟨d,D,hD⟩
  let name := Binary.encode (accepting D)
  have e : (fun x : Word => universal name x (2^(d*(x.length+1))))=f := by
    funext x
    rw [show name=Binary.encode (accepting D) by rfl,universal_coded]
    exact strict_correct _ _ _ (hD x)
  exact ⟨selector name d,d,fun c hc he ht => e ▸ H name d c hc he ht⟩

theorem all_large :
    ∃ (N : Nat) (C : Circuit.Design N) (i : Fin N),
    ∀ (f : Word → Bool), E f → ∃ e L, 3≤L ∧ ∀ c,L≤c → exactTwo e c → selects C i c f := by
  obtain ⟨N,C,i,A,b,H⟩ := universal_threshold
  refine ⟨N,C,i,fun f hf => ?_⟩
  obtain ⟨e,d,h⟩ := H f hf
  refine ⟨e,3+(2:Nat)^(A+4*b+d+8),Nat.le_add_right _ _,fun c hc he => ?_⟩
  exact h c (Nat.le_trans (Nat.le_add_right _ _) hc) he (ample A b d (Nat.le_trans (Nat.le_add_left _ _) hc))

theorem all_E :
    ∃ (N : Nat) (C : Circuit.Design N) (i : Fin N),
    ∀ (f : Word → Bool), E f → ∀ lower, ∃ c, lower≤c ∧ 3≤c ∧
      Port.Selects c (fun t => Block.threshold c≤t ∧ Circuit.run C (Block.threshold c) t i)
        (fun x => f x=true) := by
  obtain ⟨N,C,i,H⟩ := all_large
  refine ⟨N,C,i,fun f hf lower => ?_⟩
  obtain ⟨e,L,_,h⟩ := H f hf
  obtain ⟨c,hc,h3,he,_⟩ := uniform_clock 1 1 1 e (L+lower)
  exact ⟨c,by omega,h3,h c (by omega) he⟩

#print axioms interpreter
#print axioms universal_threshold
#print axioms all_large
#print axioms all_E

end FixedOctal.Dial

