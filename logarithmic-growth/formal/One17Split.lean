import One17Base

/-!
A decidable overapproximation of high stamps. All 69² ordered pairs,
including pairs whose row states cannot coexist, are ruled on in the
kernel. Since both the sum and the missing-summand tests only depend
on residues, the resulting statements hold for arbitrary heap sizes.
-/
namespace StopOctal.One17

abbrev Stamp := Nat × Nat

def choices : Nat → List Nat
  | 10 | 12 => [10,12]
  | 13 => [13,14,15]
  | 14 => [14,15]
  | 15 => [15,16,17]
  | 16 => [13,16]
  | i => [i]

def fixedRow (r : Nat) : List Stamp :=
  (List.range 17).map fun i => ((r+i*D)%C,i)

def movingRow : List Stamp :=
  (List.range 17).flatMap fun i => (choices i).map fun f => ((R+i*D)%C,f)

def heads : List Stamp := [(X,0),(Xf,0)]
def singles : List Stamp := [
  (C-587955,13), (264017,13), (C-161969,13),
  (1115971,10), (1115971,12), (1541957%C,13), (2819897%C,13), (O,0)]

def highs : List Stamp := heads ++ fixedRow Rf ++ fixedRow T ++ movingRow ++ singles
def High (n f : Nat) := (n%C,f) ∈ highs

def slot (i : Nat) (a : Stamp) : Bool :=
  a.2==i && (a.1==(Rf+i*D)%C || a.1==(T+i*D)%C || a.1==(R+i*D)%C)

def trigger (a b : Stamp) : Bool :=
  (slot 13 a && slot 16 b) || (a==(Rf+10*D,10) && b==(1115971,10))

def hit (a b : Stamp) := trigger a b || trigger b a

def change (x p v : Nat) : Bool :=
  let i := (p-x)/D
  (x+i*D==p) && (0<i && i≤17) && (v==30*(i-1))

def shifted (p z : Nat) := change Xf p z || change X p z

def Low (n z : Nat) : Prop := z=bg n ∨ shifted (n%C) z=true

def checkPair (a b : Stamp) : Bool :=
  let plus := (a.1+b.1+d)%C
  let minus := (a.1+2*C-b.1-d)%C
  let z := a.2 ^^^ b.2
  ((z==bg plus) == hit a b) && !(shifted plus z) &&
    !(z==bg minus) && !(shifted minus z)

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

theorem count : highs.length=69 := by decide +kernel
theorem bounded : highs.all (fun a => decide (a.2≤17))=true := by decide +kernel

theorem rows_pass : highs.all (fun a => highs.all (checkPair a))=true := by
  decide +kernel

variable {m n x y f g z : Nat}

theorem High.bound (h : High n f) : f≤17 :=
  of_decide_eq_true (List.all_eq_true.mp bounded _ h)

theorem High.checked (ha : High x f) (hb : High y g) :
    checkPair (x%C,f) (y%C,g)=true :=
  List.all_eq_true.mp (List.all_eq_true.mp rows_pass _ ha) _ hb

theorem High.sum (ha : High x f) (hb : High y g) (he : x+y+d=n) :
    ((f ^^^ g)=bg n ↔ hit (x%C,f) (y%C,g)=true) ∧
    shifted (n%C) (f ^^^ g)=false := by
  have hh := ha.checked hb
  simp only [checkPair,Bool.and_eq_true,Bool.not_eq_true',beq_iff_eq] at hh
  have hp : (x%C+y%C+d)%C=n%C := by unfold C d at *;omega
  rw [hp,bg_wrap n] at hh
  exact ⟨by rw [←hh.1.1.1,beq_iff_eq],hh.1.1.2⟩

theorem High.mixed (ha : High x f) (hb : High y g) (he : y+n+d=x) :
    ¬Low n (f ^^^ g) := by
  have hh := ha.checked hb
  simp only [checkPair,Bool.and_eq_true,Bool.not_eq_true',beq_iff_eq] at hh
  have hp : (x%C+2*C-y%C-d)%C=n%C := by unfold C d at *;omega
  rw [hp,bg_wrap n] at hh
  rintro (hz|hz)
  · have := hh.1.2
    rw [hz] at this
    simp at this
  · exact Bool.false_ne_true (hh.2.symm.trans hz)

theorem top_bit {x : Nat} (hx : 512≤x) (hx' : x<1024) : x.testBit 9=true := by
  rw [Nat.testBit_eq_decide_div_mod_eq]
  apply decide_eq_true
  change x/512%2=1
  omega

theorem High.xor (ha : High x f) (hb : High y g) :
    ((512+f) ^^^ (512+g)) = (f ^^^ g) := by
  have hf := ha.bound
  have hg := hb.bound
  have hu : (512+f ^^^ 512+g)<1024 :=
    Nat.xor_lt_two_pow (n:=10) (by change 512+f<1024;omega) (by change 512+g<1024;omega)
  have hl : (512+f ^^^ 512+g)<512 := by
    apply Nat.lt_of_not_ge
    intro h
    have := top_bit h hu
    rw [Nat.testBit_xor,top_bit (by omega) (by omega),top_bit (by omega) (by omega)] at this
    contradiction
  rw [←Nat.mod_eq_of_lt hl,show (512+f ^^^ 512+g)%512 =
     ((512+f)%512 ^^^ (512+g)%512) from Nat.xor_mod_two_pow (n:=9)]
  rw [show (512+f)%512=f by omega,show (512+g)%512=g by omega]

theorem High.no_self (ha : High x f) (hb : High y g) (he : y+n+d=x)
    (hz : Low n z) : (512+g ^^^ z) ≠ 512+f := by
  intro e
  have h := congrArg (fun a : Nat => a ^^^ (512+g)) e
  change ((512+g ^^^ z) ^^^ (512+g))=((512+f) ^^^ (512+g)) at h
  rw [Nat.xor_comm (512+g) z,Nat.xor_assoc,Nat.xor_self,Nat.xor_zero,ha.xor hb] at h
  exact ha.mixed hb he (h ▸ hz)

theorem Low.parity (h : Low n z) : z%2=n%2 := by
  rcases h with rfl|h
  · exact bg_parity _
  · simp only [shifted,change,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,
      decide_eq_true_eq,C,D,Xf,X] at h
    omega

theorem Low.bound (h : Low n z) : z<512 := by
  rcases h with rfl|h
  · exact bg_bound _
  · simp only [shifted,change,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,
      decide_eq_true_eq] at h
    omega

theorem Low.no_self (hx : Low x f) (hy : Low y g) (hz : Low n z)
    (he : x+y+d=n) : (f ^^^ g) ≠ z := by
  intro e
  have h := congrArg (fun u : Nat => u.testBit 0) e
  change (f ^^^ g).testBit 0 = z.testBit 0 at h
  rw [Nat.testBit_xor] at h
  simp only [Nat.testBit_zero,hx.parity,hy.parity,hz.parity] at h
  unfold d at he
  by_cases h1 : x%2=1 <;> by_cases h2 : y%2=1 <;> simp [h1,h2] at h <;> omega

end StopOctal.One17
