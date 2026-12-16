import Quantifier

/-! A loop evaluating a total finite stage predicate. Every successful
stage passes through one distinguished control state; the only change
in the blocked copy is to halt there. This copy is a proof device for
ruling out stray reports on microsteps of the compiled loop. -/
namespace StopOctal.Second
open Binary Effective Assembler Steps Listed

def ticker (B : Block) (live : Bool) : Block where
  Label := Sum B.Label (Option Bool)
  first := .inl B.first
  cmd
    | .inl q => (B.cmd q).mapPC (link Sum.inl (some (.inr none)))
    | .inr none => .pop 2 none (some (.inr (some false))) (some (.inr (some true)))
    | .inr (some true) =>
      if live then .goto (some (.inr (some false))) else .halt
    | .inr (some false) => .push 1 true (some (.inl B.first))

abbrev Label (B : Block) := Option (Sum B.Label (Option Bool))
def flag (B : Block) : Label B := some (.inr (some true))
def tick (B : Block) : Label B := some (.inr (some false))
def flow (B : Block) (live : Bool) : Stack.Program (Label B) Nat := (ticker B live).flow

def atStage (B : Block) (w : Bits) (s : Nat) : Stack.State (Label B) Nat :=
  (some (.inl B.first),memory w s)

variable {B : Block} {w : Bits} {f : Nat → Bool}

theorem starts (B : Block) (w : Bits) :
    Stack.initial (flow B true) w=atStage B w 0 := by
  unfold atStage
  rw [memory_zero]
  rfl

theorem to_test (h : Ready B w f) (s : Nat) (live : Bool) :
    Reach (Stack.step (flow B live)) (atStage B w s)
      (some (.inr none),put (memory w s) 2 (bit (f s))) :=
  (h s).embed (ticker B live) Sum.inl (some (.inr none)) (fun _ => rfl)

theorem pop_test (h : Ready B w f) (s : Nat) (live : Bool) :
    Jump (Stack.step (flow B live)) (atStage B w s)
      (some (.inr (some (f s))),memory w s) := by
  apply (to_test h s live).jump
  apply Jump.one
  change Stack.act (put (memory w s) 2 (bit (f s))) (.pop 2 none (tick B) (flag B))=_
  simp only [Stack.act,set_here,bit,overwrite]
  rw [restore (show memory w s 2=[] by rfl)]
  cases f s <;> rfl

theorem next_step (B : Block) (w : Bits) (s : Nat) (live : Bool) :
    Stack.step (flow B live) (tick B,memory w s)=some (atStage B w (s+1)) := by
  change some (((some (.inl B.first)) : Label B),put (memory w s) 1 (true::memory w s 1))=_
  rw [memory_succ]
  rfl

theorem report (h : Ready B w f) (s : Nat) (hs : f s=true) :
    Jump (Stack.step (flow B true)) (atStage B w s) (flag B,memory w s) := by
  have hk := pop_test h s true
  rw [hs] at hk
  exact hk

theorem live_step (h : Ready B w f) (s : Nat) :
    Jump (Stack.step (flow B true)) (atStage B w s) (atStage B w (s+1)) := by
  apply (pop_test h s true).trans
  have hh := (Jump.one (next_step B w s true)).reach
  cases f s with
  | false => exact hh
  | true =>
    apply Reach.trans (y:=(tick B,memory w s)) _ hh
    exact ⟨1,rfl⟩

theorem quiet_step (h : Ready B w f) (s : Nat) (hs : f s=false) :
    Jump (Stack.step (flow B false)) (atStage B w s) (atStage B w (s+1)) := by
  apply (pop_test h s false).trans
  rw [hs]
  exact (Jump.one (next_step B w s false)).reach

theorem confined (B : Block) (i : Label B) :
    (flow B false).code i =
      if i=flag B then .halt else (flow B true).code i := by
  rcases i with _ | (q|(_|b))
  · rfl
  · simp [flag,flow,ticker,Block.flow]
  · rfl
  · cases b <;> rfl

end StopOctal.Second
