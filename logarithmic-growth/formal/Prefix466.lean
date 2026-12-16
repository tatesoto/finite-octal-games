import Octal

/-! The concrete 466-place rules and the complete ordinary initial segment.
    This file uses only the Lean kernel for the finite certificates. -/
namespace Small466
open StopOctal
set_option maxHeartbeats 2000000
set_option maxRecDepth 30000

def allOut : List Nat := [1,2,3,6,7,10,16,24,26,34,38,42,68,194,198,202,460,462,466]
def one : List Nat := [1,7,13,32,33,45,96]
def shift : List Nat := [0,4]
def two : List Nat := shift.map (fun k => k+199)
def encode (x y z : Bool) := x.toNat + 2*y.toNat + 4*z.toNat
def rules : Rules := ⟨466, fun n => encode (decide (n ∈ allOut)) (decide (n ∈ one)) (decide (n ∈ two))⟩

theorem validDigits : ∀ n, rules.digit n < 8 := by
  have r : ∀ x y z, encode x y z < 8 := by decide +kernel
  intro n; apply r

theorem bit0 (n : Nat) : allow rules 0 n ↔ n ∈ allOut := by
  have e : ∀ x y z, (encode x y z).testBit 0 = x := by decide +kernel
  have b : ∀ d ∈ allOut, 0 < d ∧ d ≤ 466 := by decide +kernel
  simp only [allow, rules, e, decide_eq_true_eq]
  exact ⟨fun h => h.2.2, fun h => ⟨(b n h).1, (b n h).2, h⟩⟩

theorem bit1 (n : Nat) : allow rules 1 n ↔ n ∈ one := by
  have e : ∀ x y z, (encode x y z).testBit 1 = y := by decide +kernel
  have b : ∀ d ∈ one, 0 < d ∧ d ≤ 466 := by decide +kernel
  simp only [allow, rules, e, decide_eq_true_eq]
  exact ⟨fun h => h.2.2, fun h => ⟨(b n h).1, (b n h).2, h⟩⟩

theorem bit2 (n : Nat) : allow rules 2 n ↔ n ∈ two := by
  have e : ∀ x y z, (encode x y z).testBit 2 = z := by decide +kernel
  have b : ∀ d ∈ two, 0 < d ∧ d ≤ 466 := by decide +kernel
  simp only [allow, rules, e, decide_eq_true_eq]
  exact ⟨fun h => h.2.2, fun h => ⟨(b n h).1, (b n h).2, h⟩⟩

def B0 (k : Nat) : Nat :=
  let r:=k%32 + 1
  (r%2 + (if r ∈ [16,24,26] then 2 else 0)) ^^^ (2*(k/32))
def B (m : Nat) := B0 ((m+56)%64)
def low (m : Nat) := if m=201 ∨ m=205 ∨ m=209 then 2 else B m
def U : List Nat := [233,237,241,267,297,301,305,393,397,401]
def u (m : Nat) := if m>305 then 1 else 0
def initial (n : Nat) : Nat :=
  if n=0 then 0 else
  if n+199 ∈ U then 4 + u (n+199) else low (n+199)

def fastOptions (n : Nat) : List Nat :=
  oneIf (n ∈ allOut) (fun _ => 0) ++
  (one.flatMap fun h => oneIf (h < n) (fun _ => initial (n-h))) ++
  (two.flatMap fun h => (List.range (n-h)).flatMap fun x =>
    oneIf (0 < x) (fun _ => initial x ^^^ initial (n-h-x)))

theorem fast_correct (n z : Nat) :
    z ∈ fastOptions n ↔ MoveValue rules initial n z := by
  simp only [fastOptions,List.mem_append,mem_oneIf,List.mem_flatMap,List.mem_range,
             MoveValue,bit0,bit1,bit2]
  constructor
  · rintro ((a | b) | ⟨d,hd,x,lt,hx,e⟩)
    · exact .inl a
    · exact .inr (.inl b)
    · exact .inr (.inr ⟨d,x,n-d-x,hd,hx,by omega,by omega,e⟩)
  · rintro (a | b | ⟨d,x,y,hd,hx,hy,eq,e⟩)
    · exact .inl (.inl a)
    · exact .inl (.inr b)
    · exact .inr ⟨d,hd,x,by omega,hx,by rw [show n-d-x=y by omega]; exact e⟩

theorem finite_initial : ∀ n ∈ List.range 226, mex (fastOptions n) = initial n := by
  decide +kernel

theorem verified (n : Nat) (hn : n ≤ 225) : game rules n = initial n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    have H := (mex_correct (fastOptions n)).convert (fast_correct n)
    rw [finite_initial n (List.mem_range.mpr (by omega))] at H
    exact (game_spec rules n).unique
      (H.convert (move_congr rules initial (game rules) n (by intro j hj; exact (ih j hj (by omega)).symm)))

end Small466

