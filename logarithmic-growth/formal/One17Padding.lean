import One17Physical
import NormalPlay

/-! Actual one-digit variation, not a change in an entire family of
moves. Every allowed size beyond a fixed prefix pads that prefix with
zeroes and places a single digit 2 at the final index. -/
namespace StopOctal.One17
variable {ws : List Wire} {n t : Nat}

def span (ws : List Wire) := (ws.map amount).foldr max 3000000

theorem span_bound (ws : List Wire) :
    3000000≤span ws ∧ ∀ w∈ws, amount w≤span ws := by
  induction ws with
  | nil => simp [span]
  | cons w ws ih =>
    have he : span (w::ws)=max (amount w) (span ws) := rfl
    rw [he]
    refine ⟨by omega,?_⟩
    intro u hu
    rcases List.mem_cons.mp hu with rfl|hu
    · omega
    · have := ih.2 u hu;omega

theorem blank (h : span ws<n) :
    ¬Take n ∧ ¬One ws n ∧ n≠d ∧ digit ws n=0 := by
  have hu := span_bound ws
  have ht : ¬Take n := by unfold Take;omega
  have hi : ¬One ws n := by
    rintro (hb|hf|hw)
    · have := base_bounds hb;omega
    · have := of_decide_eq_true (List.all_eq_true.mp fixed_check.2 n hf);omega
    · obtain ⟨w,hw',rfl⟩ := List.mem_map.mp hw
      have := hu.2 w hw';omega
  have hd : n≠d := by unfold d;omega
  exact ⟨ht,hi,hd,by simp [digit,ht,hi,hd]⟩

def addSeed (ws : List Wire) (t : Nat) : Rules where
  width := amount (.seed t 0)
  digit := digit (.seed t 0 :: ws)

theorem final_digit (h : span ws<amount (.seed t 0)) (n : Nat) :
    (addSeed ws t).digit n =
    if n=(t+1)*C-599487 then 2 else if n≤span ws then digit ws n else 0 := by
  have hm : amount (.seed t 0)=(t+1)*C-599487 := moving (t+1) (by omega)
  rw [←hm]
  change digit _ n=_
  by_cases he : n=amount (.seed t 0)
  · subst n
    have hb := blank h
    have hi : One (.seed t 0 :: ws) (amount (.seed t 0)) := .inr (.inr (.head _))
    simp [digit,hb.1,hi,hb.2.2.1]
  rw [ite_eq_right he]
  have hi : One (.seed t 0 :: ws) n ↔ One ws n := by simp [One,he]
  have hg : digit (.seed t 0 :: ws) n=digit ws n := by simp only [digit,hi]
  rw [hg]
  split
  · rfl
  · exact (blank (by omega : span ws<n)).2.2.2


end StopOctal.One17
