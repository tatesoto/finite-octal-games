import PortWords

namespace StopOctal.One17.Port
open Geo Atom Lane Listed
variable {I : Type} {w : States I} {F : Table I} {v n : Nat} {r : I}

theorem delay (b : I) (d : Fin 15) :
    correct F w v n (norm (.delay b d)) := by
  have he : RouteIn F w v n (norm (.delay b d)) ↔ observe w v n (.lag b d) := by
    constructor
    · rintro ⟨y,j,l,h,hi,hk,hy⟩
      obtain ⟨rfl,rfl⟩ := h
      exact ⟨j,hi,hk,hy⟩
    · rintro ⟨j,hi,hk,hy⟩
      exact ⟨norm (.state b),j,d.val+1,⟨rfl,rfl⟩,hi,hk,hy⟩
  unfold correct
  rw [he]
  simp [norm,lines,noPair]

theorem sum_gate (t : I×I) : correct F w v n (.twin t) := by
  have hp : Net.PairIn (lines w v) (.twin t) n ↔ observe w v n (.pair t) := by
    constructor
    · rintro ⟨b,j,k,he,hj,hk,hs,hu,hv⟩
      cases he
      exact ⟨j,k,hj,hk,hs,hu,hv⟩
    · rintro ⟨j,k,hj,hk,hs,hu,hv⟩
      exact ⟨t,j,k,rfl,hj,hk,hs,hu,hv⟩
  have he : ¬RouteIn F w v n (.twin t) := by rintro ⟨_,_,_,h,_⟩;contradiction
  unfold correct
  rw [hp]
  simp [lines,norm,he]

theorem compile (h : Law F v w) (hn : 0<n) (x : Cell I) :
    correct F w v n x := by
  cases x with
  | twin t => exact sum_gate t
  | single x =>
    cases x with
    | pin t s =>
      exact invert hn (by simp) (norm (.neg (which t s))) (fun _ _ => Iff.rfl)
        (by simp [lines])
    | point x =>
      cases x with
      | fill _ | input => simp [correct,lines,norm,RouteIn,edge,noPair]
      | delay b d => exact delay b d
      | pos s =>
        exact invert hn (by simp) (negPort s) (fun _ _ => Iff.rfl)
          (by rw [dark];simp [lines])
      | test q =>
        exact combinational hn (by simp) (fun y => ∃ s, y=mismatch q s)
          (fun _ _ => Iff.rfl) test_row
      | neg b =>
        exact combinational hn (by simp)
          (fun y => ∃ q, y=norm (.test q) ∧ F (fromBits q) b)
          (fun _ _ => Iff.rfl) (test_output h hn b)
      | state b =>
        exact invert hn (by simp) (norm (.neg b)) (fun _ _ => Iff.rfl)
          (by simp [lines])

variable [Listed I] [DecidableEq I]

def run (report : I) (h : Law F v w) : (network F report).Run v where
  val := lines w v
  fillers := by
    rintro x (rfl|rfl|rfl) i _ <;> exact True.intro
  law x i hi := compile h hi x

theorem events (report : I) (h : Law F v w) : (run report h).events=w report := rfl

theorem realization (report : I) (h : Law F v w) (hv : 32≤v)
    (hs : ∀ i, w report i → Grid.full i) :
    EventuallyPeriodic (fun n => NormalPlay.losing ((network F report).G v) [n]) ↔
    Geo.FiniteEvents (w report) := (run report h).iff_game hv hs

theorem least (report : I) (h : Law F v w) (hv : 32≤v)
    (hf : Geo.FiniteEvents (w report)) :
    HasPeriod (fun n => NormalPlay.losing ((network F report).G v) [n]) ((space I).M*C) ∧
    ∀ p, HasPeriod (fun n => NormalPlay.losing ((network F report).G v) [n]) p →
      (space I).M*C∣p := (run report h).least_game hv hf

end StopOctal.One17.Port
