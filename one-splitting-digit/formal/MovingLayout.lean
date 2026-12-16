import MovingMarks

/-! Realization of mark recipes in the signed coordinate model. -/
namespace Moving.Addr
open Moving.Catalogue
variable {n m i j : Nat} {v w : List Int} {x y : Term}

def Atom.valid (n : Nat) : Atom → Prop
  | .X i => i<n
  | .Y i => i<n ∧ i≠1
  | _ => True

def Term.valid (n : Nat) : Term → Prop
  | .point a => a.valid n
  | .plus x y | .minus x y => x.valid n ∧ y.valid n

def Atom.fixed : Nat → Atom
  | 0 => .E0 .C₀
  | 1 => .O
  | 2 => .W
  | 3 => .E0 .V
  | 4 => .split
  | 5 => .Q
  | 6 => .M
  | 7 => .E0 .D
  | 8 => .E0 .H
  | 9 => .E0 .G
  | 10 => .J
  | _ => .I

def decode (n i : Nat) : Atom :=
  if i<12 then Atom.fixed i else
  if i<12+n then .X (i-12) else
  .Y (if i=12+n then 0 else i-(12+n)+1)

theorem Atom.pos_lt (hn : 15≤n) (a : Atom) (ha : a.valid n) :
    a.position n < ell n := by
  unfold ell
  cases a <;> try solve | simp only [Atom.position,Atom.valid] at ha ⊢; omega
  case E0 e => cases e <;> simp only [Atom.position] <;> omega

theorem Atom.decode_pos (a : Atom) (ha : a.valid n) : decode n (a.position n) = a := by
  cases a <;> try rfl
  case E0 e => cases e <;> rfl
  case X i =>
    change i<n at ha
    simp [position,decode,show 12+i<12+n by omega]
    intro e;omega
  case Y i =>
    change i<n ∧ i≠1 at ha
    by_cases h : i=0
    · simp [position,decode,h]
      intro e;omega
    · have : 1<i := by omega
      simp [position,decode,show i-1≠0 by omega,show ¬12+n+(i-1)<12 by omega,
        show ¬12+n+(i-1)<12+n by omega,show i-1+1=i by omega]

def deck (n : Nat) (f : Atom → Int) :=
  (List.range (ell n)).map (fun i => f (decode n i))

theorem deck_norm (n : Nat) (f : Atom → Int) (k : Nat)
    (h : ∀ a, (f a).natAbs≤k) : norm (deck n f) k := by
  intro x hx
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp hx
  exact h _

theorem at_deck (hn : 15≤n) (a : Atom) (ha : a.valid n) (f : Atom → Int) :
    (deck n f)[a.position n]?.getD 0 = f a := by
  have hp := a.pos_lt hn ha
  simp [deck,hp,a.decode_pos ha]

def board (n : Nat) : Row where
  time := deck n (Atom.time n)
  phase := deck n (Atom.phase n)
  parity := deck n Atom.parity
  ph := by
    apply deck_norm
    intro a
    cases a <;> try exact of_decide_eq_true rfl
    case E0 e => cases e <;> exact of_decide_eq_true rfl
    case X i => simp only [Atom.phase]; split <;> decide
    case Y i => simp only [Atom.phase]; split <;> decide
  bit := by
    apply deck_norm
    intro a
    cases a <;> exact of_decide_eq_true rfl

def zero (k : Nat) := List.replicate k (0:Int)

theorem zero_length (k : Nat) : (zero k).length=k := List.length_replicate

theorem zero_mass (k : Nat) : mass (zero k)=0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change mass (0::zero k)=_
    rw [mass,ih];rfl

theorem basis_mass (i j : Nat) : mass (basis i j)=1 := by
  induction i with
  | zero => change mass (1::zero j)=_;rw [mass,zero_mass];rfl
  | succ i ih =>
    have he : basis (i+1) j=0::basis i j := by simp [basis,List.replicate_succ]
    rw [he,mass,ih];rfl

theorem zero_val (r : Row) (k : Nat) : r.value (zero k)=0 := by
  simp [Row.value,Row.residue,Row.fine,zero,digit_zeros,dot_zeros]

def coords (n : Nat) : Term → List Int
  | .point a => basis (a.position n) (ell n - (a.position n + 1))
  | .plus u v => diff (coords n u) (diff (zero (ell n)) (coords n v))
  | .minus u v => diff (coords n u) (coords n v)

theorem Term.coords_bound (hn : 15≤n) (hx : x.valid n) :
    (coords n x).length=ell n ∧ mass (coords n x) ≤ x.size := by
  induction x with
  | point a =>
    have hh := Atom.pos_lt hn a hx
    rw [coords,basis_mass,basis_length,Term.size]
    omega
  | plus u v hu hv =>
    obtain ⟨a,b⟩ := hu hx.1
    obtain ⟨c,d⟩ := hv hx.2
    have e := difference (v:=zero (ell n)) (w:=coords n v) ((zero_length _).trans c.symm)
    have f := difference (a.trans ((zero_length _).symm.trans e.1.symm))
    rw [zero_mass,zero_length] at e
    rw [coords,Term.size]
    omega
  | minus u v hu hv =>
    obtain ⟨a,b⟩ := hu hx.1
    obtain ⟨c,d⟩ := hv hx.2
    have e := difference (a.trans c.symm)
    rw [coords,Term.size]
    omega

theorem Term.dot_eval (hn : 15≤n) (hx : x.valid n) (f : Atom → Int) :
    dot (coords n x) (deck n f) = x.eval f := by
  induction x with
  | point a => rw [coords,dot_basis,Term.eval,at_deck hn a hx]
  | plus u v hu hv =>
    have a := Term.coords_bound hn (x:=u) hx.1
    have c := Term.coords_bound hn (x:=v) hx.2
    have e := (zero_length (ell n)).trans c.1.symm
    have h₀ := a.1.trans ((zero_length _).symm.trans (difference e).1.symm)
    rw [coords,dot_difference h₀,dot_difference e,hu hx.1,hv hx.2,Term.eval]
    unfold zero; rw [dot_zeros];omega
  | minus u v hu hv =>
    have a := Term.coords_bound hn (x:=u) hx.1
    have c := Term.coords_bound hn (x:=v) hx.2
    rw [coords,dot_difference (a.1.trans c.1.symm),hu hx.1,hv hx.2,Term.eval]

theorem Atom.value_eq (hn : 15≤n) (a : Atom) (ha : a.valid n) :
    (board n).value (coords n (.point a)) = a.addr n := by
  have ht := Atom.pos_lt hn a ha
  have hp := primitive (board n) (a.position n) (ell n - (a.position n + 1))
  dsimp only at hp
  have hi : a.position n + (ell n - (a.position n + 1)) + 1 = ell n := by omega
  rw [hi] at hp
  rw [coords,hp]
  change (deck n (Atom.time n))[a.position n]?.getD 0 * (C (ell n)/100) +
    C (ell n)/100^(a.position n+6) +
    (deck n (Atom.phase n))[a.position n]?.getD 0 * (R (ell n)/10000) +
    2*100^(a.position n+1) + (deck n Atom.parity)[a.position n]?.getD 0 = _
  rw [at_deck hn a ha,at_deck hn a ha,at_deck hn a ha]
  rfl

theorem Term.value_eq (hn : 15≤n) (hx : x.valid n) :
    (board n).value (coords n x) = x.eval (Atom.addr n) := by
  induction x with
  | point a => exact Atom.value_eq hn a hx
  | plus u v hu hv =>
    have a := Term.coords_bound hn (x:=u) hx.1
    have c := Term.coords_bound hn (x:=v) hx.2
    have e := (zero_length (ell n)).trans c.1.symm
    have h₀ := a.1.trans ((zero_length _).symm.trans (difference e).1.symm)
    rw [coords,Row.subtract _ h₀,Row.subtract _ e,hu hx.1,hv hx.2,Term.eval,zero_val]
    omega
  | minus u v hu hv =>
    have a := Term.coords_bound hn (x:=u) hx.1
    have c := Term.coords_bound hn (x:=v) hx.2
    rw [coords,Row.subtract _ (a.1.trans c.1.symm),hu hx.1,hv hx.2,Term.eval]

theorem Term.parity_eq (hn : 15≤n) (hx : x.valid n) :
    x.eval (Atom.addr n) % 2 = x.eval Atom.parity % 2 := by
  rw [←Term.value_eq hn hx,←Term.dot_eval hn hx Atom.parity]
  unfold Row.value Row.residue Row.fine
  have e : (board n).parity=deck n Atom.parity := rfl
  rw [e]
  unfold T H R U
  simp only [Int.mul_assoc]
  simp [Int.mul_emod,Int.add_emod]


end Moving.Addr
