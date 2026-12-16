import Ticker

/-! Compress the registers of the two versions to the same finite set.
Both versions are simulated by the single-head machine, with a positive
number of microsteps for each stack instruction. -/
namespace StopOctal.Second
open Binary Effective Assembler Steps Listed

abbrev Physical (B : Block) := Stack.Reg (flow B true)
abbrev State (B : Block) := Stack.State (Label B) (Physical B)
abbrev Cfg (B : Block) := Stack.CellState (Label B) (Physical B)

def finite (B : Block) (live : Bool) : Stack.Program (Label B) (Physical B) where
  start := (flow B true).start
  code i := ((flow B live).code i).mapReg (Stack.register (flow B true))
  input := Stack.register (flow B true) 0

def cpu (B : Block) (live : Bool) := Stack.cpu (finite B live)
def micro (B : Block) (live : Bool) := Single.step (cpu B live)
def start (B : Block) (w : Bits) := Single.initial (cpu B true) w
def flagged (B : Block) : Stack.Control (Label B) := (.scan,flag B)

def Models (B : Block) (x : Stack.State (Label B) Nat) (s : State B) :=
  Stack.Rel (flow B true) x s

variable {B : Block} {w : Bits} {f : Nat → Bool} {x y : Stack.State (Label B) Nat}
    {s : State B} {live : Bool}

theorem finite_code (B : Block) (live : Bool) (i : Label B) :
    (finite B live).code i =
      if ¬live=true ∧ i=flag B then .halt else (finite B true).code i := by
  cases live with
  | true => simp
  | false =>
    change ((flow B false).code i).mapReg _ = _
    rw [confined]
    by_cases h : i=flag B <;> simp [h,finite,Stack.Command.mapReg]

theorem compress_step (h : Models B x s) (he : Stack.step (flow B live) x=some y) :
    ∃ u : State B, Stack.step (finite B live) s=some u ∧ Models B y u := by
  have ht : Stack.step (flow B true) x=some y := by
    cases live with
    | true => exact he
    | false =>
      unfold Stack.step at he
      rw [confined] at he
      split at he
      · cases he
      · exact he
  obtain ⟨u,hu,hr⟩ := Stack.compress_some (flow B true) x y s h ht
  refine ⟨u,?_,hr⟩
  unfold Stack.step
  rw [finite_code]
  split
  · rename_i bad
    obtain ⟨h1,h2⟩ := bad
    have hz : live=false := Bool.eq_false_iff.mpr h1
    have hq : x.1=flag B := h.1.trans h2
    rw [hz,Stack.step,confined,ite_eq_left hq] at he
    cases he
  · exact hu

theorem iter_lift {n : Nat} (h : Models B x s)
    (he : iter (Stack.step (flow B live)) x n=some y) :
    ∃ u : State B, Models B y u ∧ ∃ k, n≤k ∧
      iter (micro B live) (Stack.represent s) k=some (Stack.represent u) := by
  induction n generalizing y with
  | zero =>
    cases he
    exact ⟨s,h,0,Nat.le_refl _,rfl⟩
  | succ n ih =>
    rw [iter] at he
    cases hh : iter (Stack.step (flow B live)) x n with
    | none => rw [hh] at he;cases he
    | some x' =>
      rw [hh] at he
      obtain ⟨s',hs',k,hk,hk'⟩ := ih hh
      obtain ⟨u,hu,hr⟩ := compress_step (live:=live) hs' he
      obtain ⟨t,ht,ht'⟩ := Stack.macro_step (finite B live) _ _ hu
      exact ⟨u,hr,k+t,by omega,(iter_prefix hk' t).trans ht'⟩

theorem lift_jump (h : Models B x s) (he : Jump (Stack.step (flow B live)) x y) :
    ∃ u : State B, Models B y u ∧ Jump (micro B live) (Stack.represent s) (Stack.represent u) := by
  obtain ⟨n,hn,he'⟩ := he
  obtain ⟨u,hu,k,hk,he⟩ := iter_lift h he'
  exact ⟨u,hu,k,by omega,he⟩

/-- Arbitrarily late genuine stage starts, not estimates of running time. -/
theorem late_stage (h : Ready B w f) (n : Nat) :
    ∃ u : State B, Models B (atStage B w n) u ∧
      ∃ k, n≤k ∧ iter (micro B true) (start B w) k=some (Stack.represent u) := by
  induction n with
  | zero =>
    refine ⟨Stack.initial (finite B true) w,?_,1,by omega,Stack.initialize_step (finite B true) w⟩
    rw [←starts]
    exact Stack.rel_initial (flow B true) w
  | succ n ih =>
    obtain ⟨s,hs,k,hk,hk'⟩ := ih
    obtain ⟨u,hu,t,ht,ht'⟩ := lift_jump hs (live_step h n)
    exact ⟨u,hu,k+t,by omega,(iter_prefix hk' t).trans ht'⟩

theorem later_signal (h : Ready B w f) (n : Nat) (hn : f n=true) :
    ∃ t, n≤t ∧ ∃ c : Cfg B, iter (micro B true) (start B w) t=some c ∧ c.pc=flagged B := by
  obtain ⟨s,hs,k,hk,hk'⟩ := late_stage h n
  obtain ⟨u,hu,t,ht,ht'⟩ := lift_jump hs (report h n hn)
  refine ⟨k+t,by omega,Stack.represent u,(iter_prefix hk' t).trans ht',?_⟩
  exact congrArg (fun q => (Stack.Phase.scan,q)) hu.1.symm

end StopOctal.Second
