import One17LinkedDigit

namespace StopOctal.One17

/-- The physical selector theorem, phrased with normal-play losing
positions defined directly on finite lists of heaps. -/
structure Selects (G : Rules) (L W : Nat → Prop) : Prop where
  split : ∀ n, allow G 2 n ↔ n=77225
  take : ∀ n, allow G 0 n ↔ Take n
  ceiling : (∀ n, game G n≤529) ∧ ∃ n, game G n=529
  signal : ∀ k, 1≤k → (game G (R+(k-1)*C+13*D)=525 ↔ L k)
  readout : ∀ k, (game G (k*C+O)=512 ↔ W k) ∧ (game G (k*C+O)=0 ↔ ¬W k)
  periods : ∀ p, HasPeriod (fun n => NormalPlay.losing G [n]) p ↔
    ∃ k, p=k*C ∧ HasPeriod W k
  outcome : EventuallyPeriodic (fun n => NormalPlay.losing G [n]) ↔ EventuallyPeriodic W

theorem one_heap (G : Rules) :
    (fun n => NormalPlay.losing G [n])=(fun n => game G n=0) :=
  funext fun n => propext (NormalPlay.single G n)

namespace Delays
variable {e : Delays} {u t : Nat}

theorem Solution.Wiring.selects {x : e.Solution} {ws : List Wire} (h : x.Wiring ws) :
    Selects (rules ws) x.L x.W where
  split := split_iff ws
  take := take_iff ws
  ceiling := h.maximum
  signal _ hk := h.signal hk
  readout := h.output
  periods p := by rw [one_heap];exact h.periods p
  outcome := by rw [one_heap];exact h.ep

theorem standard (x : e.Solution) : Selects (rules e.full) x.L x.W :=
  (direct x).selects

theorem optional (x : (e.augmented t).Solution) (hf : ∃ j, x.L j ∧ t=j+u) :
    Selects (rules (e.moving u t)) x.L x.W := (one_digit x hf).selects

/-- Every choice beyond a fixed prefix uses the same fixed prefix,
zero padding, and one terminal digit 2. -/
theorem single (x : (e.augmented t).Solution) (hf : ∃ j, x.L j ∧ t=j+u)
    (h : span (e.extra u)<(t+1)*C-599487) :
    let G := addSeed (e.extra u) t
    G.width=(t+1)*C-599487 ∧
    (∀ n, G.digit n=if n=G.width then 2 else
                  if n≤span (e.extra u) then digit (e.extra u) n else 0) ∧
    Selects G x.L x.W := by
  have hw : amount (.seed t 0)=(t+1)*C-599487 := One17.moving (t+1) (by omega)
  have hh : span (e.extra u)<amount (.seed t 0) := by rw [hw];exact h
  let G := addSeed (e.extra u) t
  have hg : G.width=(t+1)*C-599487 := hw
  refine ⟨hg,fun n => ?_,?_⟩
  · rw [hg];exact final_digit hh n
  have ho := optional x hf
  have hs : game G=game (rules (e.moving u t)) := same_game hh
  have hp : (fun n => NormalPlay.losing G [n])=
      (fun n => NormalPlay.losing (rules (e.moving u t)) [n]) := by
    rw [one_heap,one_heap,hs]
  change Selects G x.L x.W
  exact {
    split := fun n => (same_allow hh 2 n).trans (ho.split n)
    take := fun n => (same_allow hh 0 n).trans (ho.take n)
    ceiling := by rw [hs];exact ho.ceiling
    signal := by rw [hs];exact ho.signal
    readout := by rw [hs];exact ho.readout
    periods := by rw [hp];exact ho.periods
    outcome := by rw [hp];exact ho.outcome
  }

end Delays
end StopOctal.One17
