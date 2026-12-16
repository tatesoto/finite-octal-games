import PortCompile
import ClockBoard

/-! A fixed-depth finite truth table implementing two clocks and a
synchronous positive-sum grid. The marker is a single-time input.
No stopping test is needed for the win/loss reduction. -/
namespace StopOctal.One17.Port
open ClockPhase Clocks Grid Listed

inductive Role where
  | first | second | pulse
  deriving DecidableEq

instance : Listed Role where
  all := [.first,.second,.pulse]
  mem b := by cases b <;> simp

instance : Listed ClockPhase where
  all := [.p0,.p1,.p2,.p3]
  mem b := by cases b <;> simp

inductive Bit (I : Type) where
  | all
  | clock (s : Bool) (p : ClockPhase) (r : Role)
  | data (b : I)
  deriving DecidableEq

variable {I : Type}

instance [Listed I] : Listed (Bit I) where
  all := [.all] ++ Listed.all.map (fun z : Bool × ClockPhase × Role =>
    Bit.clock z.1 z.2.1 z.2.2) ++ Listed.all.map Bit.data
  mem x := by cases x <;> simp [mem]

abbrev LocalRule (I : Type) := Prop → Bits I → Bits I → Bits I
abbrev Plane (I : Type) := Nat → Nat → Bits I

def amp : Bool → Nat
  | false => 1
  | true => 15

def singleton (a : Values (Bit I)) : Bool → Prop
  | false => ¬a (.lag .all 0)
  | true => a (.lag .all 13) ∧ ¬a (.lag .all 14)

def tap (a : Values (Bit I)) (s : Bool) (p : ClockPhase) :=
  a (.pair (.clock s (prev p) .first,.clock s (prev p) .first))

def enabled (a : Values (Bit I)) (s : Bool) (p : ClockPhase) :=
  tap a s p ∨ (p=p0 ∧ singleton a s)

def stop (a : Values (Bit I)) (s : Bool) (p : ClockPhase) :=
  a (.pair (.clock s (prev p) .second,.clock s (prev p) .pulse)) ∨
  (p=p1 ∧ a (.lag (.clock s p0 .pulse) (if s then 14 else 0)))

def hex (a : Values (Bit I)) := a (.pair (.clock false p0 .first,.clock false p2 .first))
def pull (a : Values (Bit I)) (p : ClockPhase) : Bits I :=
  fun b => a (.pair (.data b,.clock true p .first))

def circuit (R : LocalRule I) (a : Values (Bit I)) : Bit I → Prop
  | .all => True
  | .clock s p .first => enabled a s p ∧ ¬stop a s p
  | .clock s p .second => enabled a s p ∧ stop a s p
  | .clock s p .pulse => tap a s p
  | .data b => hex a ∧ R (a .mark) (pull a p0) (pull a p2) b

def gridword (f : Plane I) (b : I) (n : Nat) := ∃ i j, n=site i j ∧ f i j b

def source (f : Plane I) : States (Bit I)
  | .all => fun _ => True
  | .clock s p .first => First (amp s) allOn p
  | .clock s p .second => Clocks.Second (amp s) allOn p
  | .clock s p .pulse => Pulse (amp s) allOn p
  | .data b => gridword f b

variable {f : Plane I} {v n : Nat} {s : Bool} {p : ClockPhase}

theorem singleton_spec (hn : 0<n) :
    singleton (observe (source f) v n) s ↔ n=amp s := by
  have hl (d : Fin 15) : observe (source f) v n (.lag .all d) ↔ d.val+1<n := by
    constructor
    · rintro ⟨j,hj,he,_⟩;omega
    · intro h;exact ⟨n-(d.val+1),by omega,by omega,True.intro⟩
  cases s <;> simp only [singleton,amp,hl] <;> omega

theorem amp_pos (s : Bool) : 0<amp s := by cases s <;> decide
theorem amp_odd (s : Bool) : amp s%2=1 := by cases s <;> decide

theorem tap_spec :
    tap (observe (source f) v n) s p ↔ Pulse (amp s) allOn p n :=
  (Clocks.pulse_iff (amp_pos s)).symm

theorem active_spec (hn : 0<n) :
    enabled (observe (source f) v n) s p ↔ Active (amp s) allOn p n := by
  rw [enabled,tap_spec,singleton_spec hn];rfl

theorem stop_spec :
    stop (observe (source f) v n) s p ↔ Clocks.Forced (amp s) allOn p n := by
  have hu : (if s then (14 : Fin 15) else 0).val+1=amp s := by cases s <;>rfl
  simp only [stop,observe,source,Clocks.Forced,allOn,hu,not_true_eq_false,and_false,or_false]
  simp only [Nat.add_comm]

theorem clock_law (R : LocalRule I) (hn : 0<n) (r : Role) :
    source f (.clock s p r) n ↔ circuit R (observe (source f) v n) (.clock s p r) := by
  cases r with
  | first =>
    rw [circuit,active_spec hn,stop_spec]
    exact first_iff (amp_pos s) (amp_odd s) down_allOn
  | second =>
    rw [circuit,active_spec hn,stop_spec]
    exact second_iff (amp_pos s) (amp_odd s) down_allOn
  | pulse => exact tap_spec.symm

end StopOctal.One17.Port
