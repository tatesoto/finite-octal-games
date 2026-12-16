import MovingLatticeStop

/-! A finite machine has an origin marker, a blank negative half and a
byte on every strictly positive tape square. Its transition reads the
current square, not the square to which it is about to move. -/
namespace Moving.Lattice
open StopOctal.Tape

structure Device (q a : Nat) where
  M : Machine q a
  origin : Fin a
  decode : Byte → Fin a
  signals : Fin 3 → Fin q → Bool

namespace Device

variable {q a : Nat} (d : Device q a) (L : Nat)

def stream (L t : Nat) : Byte :=
  fun u => (Input.prefixValue (256*L+1) t % 256).testBit u.val=true

def tape (x : Int) :=
  if x=0 then d.origin else if x<0 then d.M.blank else d.decode (stream L x.toNat)

def run : Nat → Config q a
  | 0 => ⟨d.M.start,0,d.tape L⟩
  | t+1 => advance d.M (run t)

def update : Rule (Record q a)
  | none,none,_ => .single (d.origin,some d.M.start)
  | some (.single l),some (.single r),_ => .pair l r
  | none,some (.single r),_ => .pair (emptyCell d.M) r
  | some (.single l),none,_ => .pair l (emptyCell d.M)
  | some (.pair l c),some (.pair _ r),_ => .single (localStep d.M l c r)
  | none,some (.pair c r),_ => .single (localStep d.M (emptyCell d.M) c r)
  | some (.pair l _),none,z =>
      .single (localStep d.M l (d.decode z,none) (emptyCell d.M))
  | _,_,_ => .single (emptyCell d.M)

def flags : Flags (Record q a)
  | j,.single (_,some p) => d.signals j p=true
  | _,_ => False

def report (j : Fin 3) (t : Nat) : Bool := d.signals j (d.run L t).state

theorem head (t : Nat) :
    -(t:Int)≤(d.run L t).head ∧ (d.run L t).head≤(t:Int) := by
  induction t with
  | zero => simp [run]
  | succ t ih =>
    have hs := step_bound (action d.M (d.run L t)).move
    simp only [run,advance]
    omega

theorem untouched (t : Nat) (x : Int) (h : x< -(t:Int) ∨ (t:Int)<x) :
    cell (d.run L t) x=(d.tape L x,none) := by
  have now := d.head L t
  have a : (d.run L t).tape x=d.tape L x := by
    clear now
    induction t with
    | zero => rfl
    | succ t ih =>
      have := d.head L t
      simp only [run,advance,ite_eq_right (show x≠(d.run L t).head by omega)]
      exact ih (by omega)
  rw [cell,a,ite_eq_right (by omega)]

theorem empty_left (t : Nat) (x : Int) (h : x< -(t:Int)) :
    cell (d.run L t) x=emptyCell d.M := by
  rw [d.untouched L t x (.inl h)]
  simp only [tape,ite_eq_right (show x≠0 by omega),ite_eq_left (show x<0 by omega)]
  rfl

theorem fresh (t : Nat) :
    cell (d.run L t) ((t:Int)+1)=(d.decode (byte L (site (2*(t+1)) 0)),none) := by
  have e : byte L (site (2*(t+1)) 0)=stream L (t+1) :=
    funext fun u => propext (boundary _ (by omega) u)
  rw [e,d.untouched L t _ (.inr (by omega))]
  simp [tape,show (t:Int)+1≠0 by omega,show ¬(t:Int)+1<0 by omega]

theorem right_blank (t : Nat) (l c : Cell q a) (x : Int) (h : (t:Int)<x) :
    localStep d.M l c (emptyCell d.M) = localStep d.M l c (cell (d.run L t) x) := by
  rw [d.untouched L t x (.inr h)]
  rfl

theorem flag_cell (t : Nat) (j : Fin 3) (x : Int) :
    d.flags j (.single (cell (d.run L t) x)) ↔
      x=(d.run L t).head ∧ d.report L j t=true := by
  by_cases h : x=(d.run L t).head <;> simp [cell,h,flags,report]

end Device
end Moving.Lattice
