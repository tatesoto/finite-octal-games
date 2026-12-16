import XCarryValue

/-! Lemma 4 (Carry): no false contact on the all-input, three-coordinate integer grid. -/
namespace FixedOctal.Pack

structure Point where
  i : Nat
  j : Nat
  r : Nat
  deriving DecidableEq

def digits (p : Point) (k : Nat) : Int :=
  bit p.i k+4*bit p.j k+16*bit p.r k

def grid (p : Point) : Int := 1+spread p.i+4*spread p.j+16*spread p.r

theorem grid_pos (p : Point) : 0<grid p := by
  unfold grid
  have a := spread_nonnegative p.i
  have b := spread_nonnegative p.j
  have c := spread_nonnegative p.r
  omega

def Bdd (p : Point) (n : Nat) := p.i<2^n ∧ p.j<2^n ∧ p.r<2^n

theorem grid_eq {p : Point} {n : Nat} (h : Bdd p n) :
    grid p=1+eval 64 n (digits p) := by
  unfold digits
  rw [grid,eval_add,eval_add,eval_mul,eval_mul,
    eval_sixtyfour h.1,eval_sixtyfour h.2.1,eval_sixtyfour h.2.2]
  omega

inductive Axis where
  | i | j | r
  deriving DecidableEq

def Axis.wei : Axis → Int
  | .i => 1
  | .j => 4
  | .r => 16

def bump (a : Axis) (v : Nat → Int) : Axis → Nat → Int :=
  fun ax j => if ax=a then v j else 0

def Point.next (p : Point) : Axis → Point
  | .i => ⟨p.i+1,p.j,p.r⟩
  | .j => ⟨p.i,p.j+1,p.r⟩
  | .r => ⟨p.i,p.j,p.r+1⟩

theorem expanded (p : Point) (ax : Axis) (v : Nat → Int) (k : Nat) :
    digits p k + ax.wei * v k =
      (bit p.i k+bump ax v .i k)+4*(bit p.j k+bump ax v .j k)+16*(bit p.r k+bump ax v .r k) := by
  cases ax <;> simp [digits,Axis.wei,bump] <;> omega

theorem seperate3 {x y z : Int} (a : -2≤x ∧ x≤2) (b : -2≤y ∧ y≤2)
    (_c : -2≤z ∧ z≤2) (h : x+4*y+16*z=0) : x=0 ∧ y=0 ∧ z=0 := by
  omega

theorem solve {p q : Point} {n k : Nat} {ax : Axis}
    (u : Bdd p n) (w : Bdd q n) (h : k<n) (e : grid q=grid p+ax.wei*delta 64 k) :
    ∀ j,j<n →
      bit q.i j=bit p.i j+bump ax (coefficient k) .i j ∧
      bit q.j j=bit p.j j+bump ax (coefficient k) .j j ∧
      bit q.r j=bit p.r j+bump ax (coefficient k) .r j := by
  rw [grid_eq u,grid_eq w,←eval_coef 64 h] at e
  have h' : eval 64 n (digits q)=eval 64 n (fun j => digits p j+ax.wei*coefficient k j) := by
    rw [eval_add,eval_mul];omega
  have v (g : Nat) : -64<digits q g-(digits p g+ax.wei*coefficient k g) ∧
      digits q g-(digits p g+ax.wei*coefficient k g)<64 := by
    have a := bit_bound q.i g
    have b := bit_bound q.j g
    have c := bit_bound q.r g
    have d := bit_bound p.i g
    have e' := bit_bound p.j g
    have f := bit_bound p.r g
    have l := coef_bdd k g
    cases ax <;> simp only [digits,Axis.wei] <;> omega
  intro j hj
  have t := eval_inj (by decide) (fun g _ => v g) h' j hj
  rw [expanded] at t
  let x := bit q.i j - (bit p.i j+bump ax (coefficient k) .i j)
  let y := bit q.j j - (bit p.j j+bump ax (coefficient k) .j j)
  let z := bit q.r j - (bit p.r j+bump ax (coefficient k) .r j)
  have coeff (a : Axis) : -1≤bump ax (coefficient k) a j ∧ bump ax (coefficient k) a j≤1 := by
    unfold bump
    split <;> simp [coef_bdd]
  have a := bit_bound q.i j
  have b := bit_bound q.j j
  have c := bit_bound q.r j
  have d := bit_bound p.i j
  have e := bit_bound p.j j
  have f := bit_bound p.r j
  have cr := seperate3
    (x:=x) (y:=y) (z:=z)
    (by have := coeff Axis.i;unfold x;omega)
    (by have := coeff Axis.j;unfold y;omega)
    (by have := coeff Axis.r;unfold z;omega)
    (by unfold x y z;unfold digits at t;omega)
  unfold x y z at cr
  omega

theorem liftBdd (p q : Point) (k : Nat) :
    ∃ n, Bdd p n ∧ Bdd q n ∧ k<n := by
  let n := p.i+p.j+p.r+q.i+q.j+q.r+k+1
  have h := Nat.lt_two_pow_self (n:=n)
  exact ⟨n,by unfold Bdd n at *;omega⟩

theorem carry_sound {p q : Point} {ax : Axis} {k : Nat}
    (h : grid q=grid p+ax.wei*delta 64 k) : q=p.next ax := by
  obtain ⟨n,l,r,pn⟩ := liftBdd p q k
  have z := solve l r pn h
  have g (a : Axis) (x : Nat) :
      eval 2 n (fun j => bit x j+bump ax (coefficient k) a j)
        = eval 2 n (bit x)+(if ax=a then 1 else 0) := by
    rw [eval_add]
    by_cases t : ax=a
    · subst ax
      rw [ite_eq_left rfl]
      have u : bump a (coefficient k) a=coefficient k := by funext x;simp [bump]
      rw [u,eval_coef 2 pn,delta_two]
    · rw [ite_eq_right t]
      have u : bump ax (coefficient k) a=(fun _ => 0) := by
        funext x;simp [bump,Ne.symm t]
      rw [u,eval_const0]
  have i := eval_eq 2 n (fun j h => (z j h).1)
  have j := eval_eq 2 n (fun j h => (z j h).2.1)
  have r' := eval_eq 2 n (fun j h => (z j h).2.2)
  rw [g,eval_two r.1,eval_two l.1] at i
  rw [g,eval_two r.2.1,eval_two l.2.1] at j
  rw [g,eval_two r.2.2,eval_two l.2.2] at r'
  cases p;cases q;cases ax <;> simp [Point.next] at * <;> omega

theorem local_bits (p : Point) (ax : Axis) :
    ∃ k, ∀ j, digits (p.next ax) j = digits p j+ax.wei*coefficient k j := by
  cases ax with
  | i =>
    obtain ⟨k,h⟩ := change_bit p.i
    exact ⟨k,fun j => by simp [Point.next,digits,Axis.wei,h j];omega⟩
  | j =>
    obtain ⟨k,h⟩ := change_bit p.j
    exact ⟨k,fun j => by simp [Point.next,digits,Axis.wei,h j];omega⟩
  | r =>
    obtain ⟨k,h⟩ := change_bit p.r
    exact ⟨k,fun j => by simp [Point.next,digits,Axis.wei,h j];omega⟩

theorem carry_complete (p : Point) (ax : Axis) :
    ∃ k,grid (p.next ax)=grid p+ax.wei*delta 64 k := by
  obtain ⟨k,h⟩ := local_bits p ax
  obtain ⟨n,l,r,kb⟩ := liftBdd p (p.next ax) k
  have u := eval_eq 64 n (fun j _ => h j)
  refine ⟨k,?_⟩
  rw [grid_eq l,grid_eq r,u,eval_add,eval_mul,eval_coef 64 kb]
  omega

theorem carry (p q : Point) (ax : Axis) :
    (∃ k,grid q=grid p+ax.wei*delta 64 k) ↔ q=p.next ax := by
  constructor
  · rintro ⟨k,h⟩;exact carry_sound h
  · rintro rfl;exact carry_complete p ax

def support (X : Point → Prop) (n : Int) := ∃ p,X p ∧ n=grid p

theorem sumset (X : Point → Prop) (ax : Axis) (q : Point) :
    (∃ n d, support X n ∧ (∃ k,d=ax.wei*delta 64 k) ∧ grid q=n+d) ↔
     ∃ p,X p ∧ q=p.next ax := by
  constructor
  · rintro ⟨n,d,⟨p,h,rfl⟩,⟨k,rfl⟩,z⟩
    exact ⟨p,h,carry_sound z⟩
  · rintro ⟨p,h,rfl⟩
    obtain ⟨k,e⟩ := carry_complete p ax
    exact ⟨grid p,ax.wei*delta 64 k,⟨p,h,rfl⟩,⟨k,rfl⟩,e⟩

end FixedOctal.Pack

