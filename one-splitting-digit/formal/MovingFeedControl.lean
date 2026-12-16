import MovingFeedSchedule

/-! Finite sequential controller with three tracks. A persistent home
marker and byte track are untouched by CPU steps. Used-byte bits locate
the next input square. A single short cycle of length 24 remembers both
the bit position in a byte and the output colour. -/
namespace Moving.Feed
open StopOctal Binary Listed Tape Moving.Lattice Moving.Serial

abbrev Eight := Fin 8 → Bool
abbrev Tag := Bool × Bool × Eight

def data (L t : Nat) : Eight :=
  fun u => (Input.prefixValue (den L) t % 256).testBit u.val

def dark : Tag := (false,false,fun _ => false)
def home : Tag := (true,true,fun _ => false)
def mark (L n : Nat) (x : Int) : Tag :=
  if x=0 then home else if x<0 then dark else
    (false,decide (x<(page n:Int)),data L x.toNat)

def clock (n : Nat) : Fin 24 := ⟨n%24,Nat.mod_lt _ (by decide)⟩

theorem clock_colour (n : Nat) : colour (clock n).val=colour n := by
  apply Fin.ext
  simp only [colour,clock]
  omega

theorem clock_slot (n : Nat) : slot (clock n).val=slot n := by
  apply Fin.ext
  simp only [slot,clock]
  omega

theorem clock_succ (n : Nat) : clock ((clock n).val+1)=clock (n+1) := by
  apply Fin.ext
  simp only [clock]
  omega

inductive Mode (q : Nat) where
  | seek
  | back : Bool → Mode q
  | cpu : Fin q → Mode q
  | tell : Bool → Mode q
deriving DecidableEq

instance (q : Nat) : Listed (Mode q) where
  all := [.seek,.back false,.back true,.tell false,.tell true] ++
    (List.finRange q).map .cpu
  mem i := by
    cases i with
    | seek | cpu _ => simp
    | back b | tell b => cases b <;> simp

abbrev State (T : Program) := Fin 24 × Mode T.q
abbrev Symbol (T : Program) := Fin T.a × Tag
abbrev Config (T : Program) := Single.Conf (State T) (Symbol T)
abbrev Action (T : Program) := State T × Symbol T × Tape.Move

def signal (T : Program) (j : Fin 3) : State T → Bool
  | (k,.tell v) => decide (colour k.val=j) && v
  | _ => false

def instruction (T : Program) : State T → Symbol T → Action T
  | (k,.seek),(z,h,b,u) =>
    if b then ((k,.seek),(z,h,b,u),.right) else
      ((k,.back (u (slot k.val))),(z,h,decide (k.val%8=7),u),.left)
  | (k,.back v),(z,h,b,u) =>
    if h then ((k,.cpu T.control.spec.start),(Transducer.symbol T v,h,b,u),.stay)
    else ((k,.back v),(z,h,b,u),.left)
  | (k,.cpu r),(z,t) =>
    match T.control.spec.transition r z with
    | some d => ((k,.cpu d.state),(d.write,t),d.move)
    | none => ((k,.tell (decide (z=T.high))),(z,t),.stay)
  | (k,.tell _),x => ((clock (k.val+1),.seek),x,.stay)

def step (T : Program) (c : Config T) : Config T :=
  Single.act c (instruction T c.pc (c.tape c.pos))

def run (T : Program) (c : Config T) : Nat → Config T
  | 0 => c
  | t+1 => step T (run T c t)

def packed (T : Program) : Tape.Machine (Listed.size (State T)) (Listed.size (Symbol T)) where
  start := Listed.code ((clock 0,.seek) : State T)
  blank := Listed.code ((T.control.spec.blank,dark) : Symbol T)
  transition r a := Single.actionCode (instruction T (Listed.decode r) (Listed.decode a))
  report _ := false

noncomputable def present (w : Byte) : Eight := by
  classical
  exact fun i => decide (w i)

noncomputable def device (T : Program) :
    Device (Listed.size (State T)) (Listed.size (Symbol T)) where
  M := packed T
  origin := Listed.code ((T.control.spec.blank,home) : Symbol T)
  decode w := Listed.code ((T.control.spec.blank,false,false,present w) : Symbol T)
  signals j r := signal T j (Listed.decode r)

theorem present_eq (L i : Nat) : present (Device.stream L i)=data L i := by
  funext u
  have a (w : Byte) (j : Fin 8) : present w j=true ↔ w j := by
    classical
    exact decide_eq_true_eq.to_iff
  exact Bool.eq_iff_iff.mpr (a (Device.stream L i) u)

def start (T : Program) (L : Nat) : Config T :=
  ⟨(clock 0,.seek),0,fun x => (T.control.spec.blank,mark L 0 x)⟩

theorem init (T : Program) (L : Nat) :
    (device T).run L 0=Single.pack (start T L) := by
  have eq : (device T).tape L = fun x => Listed.code ((start T L).tape x) := by
    funext x
    by_cases e : x=0
    · subst x;rfl
    by_cases a : x<0
    · simp only [Device.tape,start,mark,e,a,ite_true,ite_false]
      rfl
    · have q : ¬x<(page 0:Int) := by unfold page;omega
      simp only [Device.tape,device,start,mark,e,a,ite_false,present_eq,decide_eq_false q]
  rw [Device.run,eq]
  rfl

theorem next (T : Program) (c : Config T) :
    Tape.advance (packed T) (Single.pack c)=Single.pack (step T c) := by
  rw [step,←Single.packed_act]
  have eq : Tape.action (packed T) (Single.pack c) =
      Single.actionCode (instruction T c.pc (c.tape c.pos)) := by
    simp only [Tape.action,packed,Single.pack,decode_code]
  rw [Tape.advance,eq]
  rfl

theorem simulated (T : Program) (L t : Nat) :
    (device T).run L t=Single.pack (run T (start T L) t) := by
  induction t with
  | zero => exact init T L
  | succ t ih =>
    rw [Device.run,ih,run,←next];rfl

theorem decoded (T : Program) (L t : Nat) (j : Fin 3) :
    (device T).report L j t=signal T j (run T (start T L) t).pc := by
  rw [Device.report,simulated]
  exact congrArg (signal T j) (Listed.decode_code _)

end Moving.Feed
