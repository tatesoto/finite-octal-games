import ShortScale
/-! A constant number of rows per logical gate. The delayed join rows
are allowed to refer to later seats; the direct rows are acyclic. -/
namespace FixedOctal.Board.Compile
open Octal.Binary.Short.Board.Literal Octal.Binary.Short.Board.Timing.Numerical
open FixedOctal.Circuit

inductive Node (N : Nat) where
  | zero | one | deny | domain | clock
  | raw (i : Fin N) | out (i : Fin N)
  | flip | clip | inverse

def widthOf (N : Nat) := 4+2*N
def speed (N : Nat) := (origin (widthOf N)).toNat

theorem positive (N : Nat) : 0<speed N := by
  have := origin_size (widthOf N)
  unfold speed
  omega

variable {N : Nat}

def code : Node N → Nat
  | .zero => 0 | .one => 1 | .deny => 2 | .domain => 3 | .clock => 4
  | .raw i => 5+2*i.val | .out i => 6+2*i.val
  | .flip => 5+2*N | .clip => 6+2*N | .inverse => 7+2*N

def seat (i : Node N) : P (widthOf N) :=
  ⟨code i,by cases i <;> simp only [code,widthOf] <;> omega⟩

theorem distinct (i j : Node N) (h : seat i=seat j) : i=j := by
  have e : code i=code j := congrArg Fin.val h
  cases i <;> cases j <;> simp only [code] at e <;> first | rfl | (congr 1; omega) | omega

variable (C : Design N) (o : Fin N)

def pulse (u : Nat) : Node N → Prop
  | .zero => u=0
  | .one => u=1
  | .out i => match C.gate i with
    | .singleton => u=1
    | _ => False
  | _ => False

def arrow (j : Node N) : Node N → Prop
  | .deny => j=.one
  | .domain => j=.deny
  | .out i => match C.gate i with
    | .singleton => False
    | .threshold => j=.deny ∨ j=.clock
    | .nor js => j=.deny ∨ ∃ k∈js,j=.out (inc i k)
    | .sum _ _ => j=.raw i
  | .flip => j=.out o
  | .clip => j=.flip ∨ j=.clock
  | .inverse => j=.clip
  | _ => False

def join (j k : Node N) : Node N → Prop
  | .deny => j=.one ∧ k=.domain
  | .raw i => match C.gate i with
    | .sum x y => j=.out x ∧ k=.out y
    | _ => False
  | _ => False

theorem order (i j : Node N) (e : arrow C o i j) : code i < code j := by
  cases j with
  | deny | domain | flip | inverse =>
    simp only [arrow] at e
    subst i
    simp only [code];omega
  | clip =>
    rcases e with rfl|rfl <;> simp only [code] <;> omega
  | out k =>
    rw [arrow] at e
    generalize C.gate k = g at e
    cases g <;> simp only [] at e
    case threshold => rcases e with rfl|rfl <;> simp only [code] <;> omega
    case nor js =>
      rcases e with rfl|⟨l,_,rfl⟩
      · simp only [code]; omega
      · simp only [code,inc];omega
    case sum x y =>
      subst i
      simp only [code];omega
  | _ => cases e

theorem small_pulse (u : Nat) (i : Node N) (e : pulse C u i) : u≤1 := by
  cases i with
  | zero | one => simp only [pulse] at e;omega
  | out k =>
    rw [pulse] at e
    cases h : C.gate k <;> rw [h] at e <;> simp at e <;> omega
  | _ => cases e

def rack : Rack (widthOf N) (Node N) where
  seat := seat
  inj := distinct
  zero := .zero
  switch := .clock
  inverted := .inverse
  pulse := pulse C
  arrow := arrow C o
  join := join C
  order := order C o
  bounded := small_pulse C

variable (τ : Nat) (b : Bool) (a : Nat)

def selected (n : Nat) : Prop := high C τ b a o n ∧ b=true ∧ (τ-1)*a≤n

def value : Node N → Nat → Prop
  | .zero,_ => False
  | .one,n => n=0
  | .deny,n => ¬domain a n
  | .domain,n => domain a n
  | .clock,n => ¬(b=true ∧ (τ-1)*a≤n)
  | .raw i,n => match C.gate i with
    | .sum _ _ => ¬high C τ b a i n
    | _ => True
  | .out i,n => high C τ b a i n
  | .flip,n => ¬high C τ b a o n
  | .clip,n => selected C o τ b a n
  | .inverse,n => ¬selected C o τ b a n


private theorem select_pair {α : Type} (x y : α) (f : α → α → Prop) :
    (∃ j k,(j=x ∧ k=y) ∧ f j k) ↔ f x y := by
  constructor
  · rintro ⟨_,_,⟨rfl,rfl⟩,h⟩;exact h
  · exact fun h => ⟨x,y,⟨rfl,rfl⟩,h⟩

theorem rack_law (hτ : 0<τ) :
    (rack C o).Law (value C o τ b (speed N)) τ b := by
  intro i n
  change ¬value C o τ b (speed N) i n ↔
    ((∃ u,pulse C u i ∧ u≤n) ∨
      (∃ j,arrow C o j i ∧ value C o τ b (speed N) j n) ∨
      (∃ j k,join C j k i ∧ Rack.Sum (speed N) (value C o τ b (speed N) j)
        (value C o τ b (speed N) k) n)) ∨
      (b=true ∧ i=Node.clock ∧ (τ-1)*speed N≤n)
  have ha := positive N
  cases i with
  | zero | one | domain | clock | flip | clip | inverse =>
    simp [pulse,arrow,join,value,selected]
    all_goals first | omega | grind
  | deny =>
    simp [pulse,arrow,join,value]
    rw [select_pair]
    exact domain_step (speed N) ha n
  | raw i =>
    cases h : C.gate i with
    | singleton | threshold | nor => simp [pulse,arrow,join,value,h]
    | sum x y =>
      simp [pulse,arrow,join,value,h]
      rw [select_pair]
      exact high_sum C τ b (speed N) ha h n
  | out i =>
    cases h : C.gate i with
    | singleton =>
      simp [pulse,arrow,join,value,h,high_singleton C τ b (speed N) h]
      omega
    | threshold =>
      simp [pulse,arrow,join,value,h,high_clock C τ b (speed N) ha hτ h]
      grind
    | nor js =>
      simp [pulse,arrow,join,value,h,high_nor C τ b (speed N) ha h]
      grind
    | sum x y => simp [pulse,arrow,join,value,h]

/-- The placed circuit and all of its fixed distances are independent of τ. -/
def designPins : CircuitPins (widthOf N) := (rack C o).pins

def designClock (N τ : Nat) (hτ : 32≤τ) : Clock (widthOf N) :=
  ⟨.prim (seat (Node.clock (N:=N))),τ,(by intro h;cases h),hτ⟩

noncomputable def signal : FixedOctal.Board.Signals (widthOf N) :=
  (rack C o).signals (value C o τ b (speed N))

theorem run : Run (signal C o τ b) :=
  (rack C o).run _ (by intro n h;exact h)

theorem flow (hτ : 32≤τ) :
    Flow ((designPins C o).board (designClock N τ hτ) b) (signal C o τ b) :=
  (rack C o).flow _ τ hτ b (rack_law C o τ b (by omega))

theorem read (n : Nat) :
    (signal C o τ b).on (outputSite (widthOf N)) n=true ↔ selected C o τ b (speed N) n := by
  rw [signal,Rack.output]
  change (¬¬selected C o τ b (speed N) n) ↔ _
  exact Classical.not_not

theorem separated (n : Nat) : (signal C o τ false).on (outputSite (widthOf N)) n=false := by
  apply Bool.eq_false_iff.mpr
  intro e
  have := ((read C o τ false n).mp e).2.1
  cases this

theorem aligned (hτ : 0<τ) (n : Nat) :
    (signal C o τ true).on (outputSite (widthOf N)) n=true ↔
      ∃ t : Nat,0<t ∧ n=(origin (widthOf N)).toNat*(t-1) ∧
        (τ≤t ∧ Circuit.run C τ t o) := by
  have hs := positive N
  have off (t : Nat) (p : 0<t) : speed N*(t-1)+speed N=speed N*t := by
    rw [←Nat.mul_succ, Nat.succ_eq_add_one,Nat.sub_add_cancel (by omega)]
  rw [read]
  constructor
  · rintro ⟨⟨t,f,e⟩,_,g⟩
    have p := eval_pos C τ true o t f
    have := off t p
    exact ⟨t,p,by change n=speed N*(t-1);omega,
      (old_enough τ (speed N) hs hτ e).mpr g,(enabled C τ t o).mp f⟩
  · rintro ⟨t,p,h,tau,g⟩
    change n=speed N*(t-1) at h
    have e : speed N+n=speed N*t := by have := off t p;omega
    exact ⟨⟨t,(enabled C τ t o).mpr g,e⟩,rfl,(old_enough τ (speed N) hs hτ e).mp tau⟩

theorem compile (hτ : 32≤τ) :
    let D := designPins C o
    let c := designClock N τ hτ
    let S := signal C o τ true
    Run S ∧ Flow (D.board c true) S ∧
      (∀ n, S.on (outputSite (widthOf N)) n=true ↔
        ∃ t : Nat,0<t ∧ n=(origin (widthOf N)).toNat*(t-1) ∧
          (τ≤t ∧ Circuit.run C τ t o)) :=
  ⟨run C o τ true,flow C o τ true hτ,aligned C o τ (by omega)⟩

end FixedOctal.Board.Compile


