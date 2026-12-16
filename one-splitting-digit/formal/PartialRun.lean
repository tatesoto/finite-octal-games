import PartialLoad

/-!
Transition-by-transition simulation for the partial source model.
Undefined transitions are detected one step after they are queried;
the report state then persists and tape and head no longer change.
-/
namespace StopOctal.Partial
open StopOctal.Tape

variable {q a : Nat}

def Represents (L : Nat) (source : Option (Config q a))
    (target : Config (count q L) a) : Prop :=
  match source with
  | none => target.state=code .stopped
  | some c => target=embedded L c

theorem stopped_fixed (P : Spec q a) (u : List (Fin a)) (d : Config (count q u.length) a)
    (hd : d.state=code .stopped) : advance (compile P u) d=d := by
  simp only [advance,action,hd,transition_code,command,delta,unchanged,Int.add_zero]
  rw [← hd]

theorem sim_tick (P : Spec q a) (u : List (Fin a)) (src : Option (Config q a))
    (d : Config (count q u.length) a) (hr : Represents u.length src d) :
    Represents u.length (src.bind (tick P)) (advance (compile P u) d) := by
  cases src with
  | none =>
    rw [stopped_fixed P u d hr]
    exact hr
  | some c =>
    change d=embedded u.length c at hr
    subst d
    cases h : P.transition c.state (c.tape c.head) <;>
      simp only [Option.bind_some,tick,instruction,h,Option.map_none,Option.map_some,
        Represents,advance,action,embedded,transition_code,command,encodeAction,execute]

theorem sim_run (P : Spec q a) (u : List (Fin a)) (t : Nat) :
    Represents u.length (run P u t) (Tape.run (compile P u) (2*u.length+t)) := by
  induction t with
  | zero => exact initialized P u
  | succ t ih =>
    rw [run,← Nat.add_assoc,Tape.run]
    exact sim_tick P u _ _ ih

theorem report_at (P : Spec q a) (u : List (Fin a)) (t : Nat) :
    (compile P u).report (Tape.run (compile P u) (2*u.length+t)).state=true ↔
    run P u t=none := by
  have h := sim_run P u t
  cases he : run P u t with
  | none =>
    rw [he] at h
    exact iff_of_true ((report_unique P u _).mpr h) rfl
  | some c =>
    rw [he] at h
    change _ = embedded u.length c at h
    rw [h]
    simp [embedded,report_code,isStopped]

/-- An exact timing statement: the transition from non-reporting to
reporting occurs at the first undefined instruction, shifted by 2L. -/
theorem report_edge (P : Spec q a) (u : List (Fin a)) (t : Nat) :
    ((compile P u).report (Tape.run (compile P u) (2*u.length+t)).state=false ∧
     (compile P u).report (Tape.run (compile P u) (2*u.length+(t+1))).state=true) ↔
    (∃ c, run P u t=some c ∧ instruction P c=none) := by
  rw [← Bool.not_eq_true,report_at,report_at,run]
  cases h : run P u t <;> simp [tick]

theorem reports_iff_halts (P : Spec q a) (u : List (Fin a)) :
    Reports (compile P u) ↔ Halts P u := by
  rw [halts_iff]
  constructor
  · rintro ⟨t,h⟩
    have hle : 2*u.length≤t := by
      apply Nat.le_of_not_lt
      intro hlt
      rw [no_initial_report P u t (by omega)] at h
      cases h
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hle
    exact ⟨k,(report_at _ _ _).mp h⟩
  · rintro ⟨t,h⟩
    exact ⟨2*u.length+t,(report_at _ _ _).mpr h⟩

theorem table_simulation (t : Table q a) (u : List (Fin a)) :
    Reports (compile t.spec u) ↔ Halts t.spec u :=
  reports_iff_halts t.spec u

end StopOctal.Partial


