import ShortWide
import XUniversalMachine
import XMargin

set_option autoImplicit false

/-! The stride as a finite program selector. All input transformations
below have uniform Boolean-stack code and explicit polynomial costs.
The polynomial measuring input conversion is independent of the choice
of stride. -/
namespace FixedOctal.Dial
open StopOctal Effective Assembler Timed Listed
open FixedOctal Bits Cost Decode Standard Universal ClockMargin

def bump : Word → Word
  | [] => [true]
  | false::v => true::v
  | true::v => false::bump v

def bits : Nat → Word
  | 0 => []
  | i+1 => bump (bits i)

theorem bump_form (w : Word) : bump w =
    List.replicate (onesPrefix w) false ++ true::tailU w := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    cases b
    · rfl
    · simp [bump,ih,tailU,onesPrefix,Nat.add_comm 1,List.replicate_succ]

theorem bump_bound (w : Word) : (bump w).length≤w.length+1 := by
  induction w with
  | nil => decide
  | cons b v ih => cases b <;> simp [bump] <;> omega

theorem bits_bound (i : Nat) : (bits i).length≤i := by
  induction i with
  | zero => decide
  | succ i ih => exact Nat.le_trans (bump_bound _) (Nat.succ_le_succ ih)

theorem twice (i : Nat) : bits (2*i+1)=true::bits i ∧ bits (2*i+2)=false::bits (i+1) := by
  induction i with
  | zero => exact ⟨rfl,rfl⟩
  | succ i ih =>
    rw [Nat.mul_add,Nat.mul_one]
    have f : bits (2*i+2+1)=true::bits (i+1) := by rw [bits,ih.2,bump]
    exact ⟨f,by rw [show 2*i+2+2=2*i+2+1+1 by omega,bits,f,bump];rfl⟩

def ordinal : Word → Nat
  | [] => 1
  | b::w => 2*ordinal w + if b then 1 else 0

theorem ordinal_spec (w : Word) : 0<ordinal w ∧ bits (ordinal w)=w++[true] := by
  induction w with
  | nil => exact ⟨by decide,rfl⟩
  | cons b w ih =>
    have s : bits (2*ordinal w)=false::bits (ordinal w) := by
      have t := (twice (ordinal w-1)).2
      rwa [Nat.sub_add_cancel ih.1,show 2*(ordinal w-1)+2=2*ordinal w by omega] at t
    cases b
    · simp [ordinal,s,ih.2];omega
    · simp [ordinal,(twice _).1,ih.2]

def val (c : Nat) : Nat := onesPrefix ((bits c).map Bool.not)

theorem val_spec {e c : Nat} (h : exactTwo e c) : val c=e := by
  induction e generalizing c with
  | zero =>
    have d : ¬2∣c := h.2
    have a : c=2*(c/2)+1 := by omega
    unfold val
    rw [a,(twice _).1]
    rfl
  | succ e ih =>
    have d : 2∣c := Nat.dvd_trans (Nat.dvd_mul_right _ (2^e)) (by
      rw [Nat.mul_comm];exact h.1)
    obtain ⟨t,eq⟩ := d
    subst c
    have f : exactTwo e t := by
      unfold exactTwo at *
      have f : ∀ u, 2^(u+1)∣2*t ↔ 2^u∣t := fun u => by
        rw [Nat.pow_succ',Nat.mul_dvd_mul_iff_left (by decide : 0<2)]
      exact ⟨(f e).mp h.1,fun d => h.2 ((f _).mpr d)⟩
    have n : 0<t := Nat.pos_of_ne_zero (fun eq => f.2 (eq ▸ Nat.dvd_zero _))
    have w : bits (2*t)=false::bits t := by
      have y := (twice (t-1)).2
      rwa [Nat.sub_add_cancel n,show 2*(t-1)+2=2*t by omega] at y
    have u := ih f
    unfold val at *
    rw [w,List.map_cons]
    simp only [Bool.not_false,onesPrefix,u,Nat.add_comm 1]


section Costs
variable {X : Type} {C : Context X} {u : X → Word} {s p : X → Nat}

theorem zeros_poly (hc : Local C) (h : PolyN C s p) :
    Poly C s (fun x => List.replicate (p x) false) := by
  have B := (Poly.current (C:=C) s (id : Word → Word) C.size).cons false
  exact Poly.iterate_spec (step:=fun _ w => false::w) (repr:=id) hc h
    (fun _ i => List.replicate i false) (Poly.constant C s []) B p h.as_num
    (fun _ _ => List.replicate_succ) (by intro x i e;simpa using e)

theorem bump_poly (hc : Local C) (h : Poly C s u) :
    Poly C s (fun x => bump (u x)) :=
  ((zeros_poly hc h.onesPrefix).append ((tailU_poly h).cons true)).eq
    (fun _ => (bump_form _).symm)

theorem bits_poly (hc : Local C) (h : PolyN C s p) :
    Poly C s (fun x => bits (p x)) := by
  have B := bump_poly (hc.extends _ _) (Poly.current (C:=C) s (id : Word → Word) C.size)
  exact Poly.iterate_spec (step:=fun _ => bump) (repr:=id) hc h
    (fun _ => bits) (Poly.constant C s []) B p h.as_num
    (fun _ _ => rfl) (fun _ i e => Nat.le_trans (bits_bound i) e)

theorem flip_poly (hc : Local C) (h : Poly C s u) :
    Poly C s (fun x => (u x).map Bool.not) := by
  let F := fun (_ : X) (w : Word) (b : Bool) => (!b)::w
  have body (b : Bool) : Poly (C.extend (id : Word → Word) C.size) (wt s id)
      (fun y => F y.1 y.2 b) := (Poly.current (C:=C) s id C.size).cons (!b)
  have eq (x : X) (w : Word) : w.reverse.foldl (F x) []=w.map Bool.not := by
    induction w with
    | nil => rfl
    | cons b w ih => simp [List.reverse_cons,List.foldl_append,ih,F]
  have P := Poly.fold (repr:=id) (step:=F) (init:=fun _ => []) hc h.reverse
    (Poly.constant C s []) body _ h.1 (by
      intro x a v e
      have g := congrArg List.length e
      simp only [List.length_reverse,List.length_append] at g
      change (a.foldl (F x) []).length≤(u x).length
      rw [←List.reverse_reverse a,eq x,List.length_map,List.length_reverse]
      omega)
  exact P.eq (fun x => eq x (u x))

theorem val_poly (hc : Local C) (h : PolyN C s p) :
    PolyN C s (fun x => val (p x)) := (flip_poly hc (bits_poly hc h)).onesPrefix

end Costs

/-- Choose one valuation for the finite description and the linear exponent. -/
def selector (name : Word) (d : Nat) : Nat :=
  ordinal (Binary.unary.encode name.length ++ name ++ Binary.unary.encode d)

def header (w : Word) := bits (val (onesPrefix w+2))
def exponent (w : Word) := onesPrefix (recRest (header w))
def budget (w : Word) := 2^(exponent w*((tailU w).length+1))
def size (w : Word) := w.length+budget w
def execute (w : Word) := universal (recName (header w)) (tailU w) (budget w)

theorem execute_poly : PolyB (inputCtx (id : Word → Word)) size execute := by
  let C := inputCtx (id : Word → Word)
  have hc := input_local (id : Word → Word)
  have h : Poly C size id := Poly.rawInput.scale (fun w => Nat.le_add_right _ _)
  have m : Poly C size header := bits_poly hc (val_poly hc (h.onesPrefix.plus (Poly.numeral _ _ 2)))
  have d : PolyN C size exponent := (rest_poly m).onesPrefix
  have z := tailU_poly h
  have a := d.times hc ((z.wordLen hc).plus (Poly.numeral _ _ 1))
  have B : PolyN C size budget := Poly.twoPower hc a
    ((Growth.base size).bound (fun _ => Nat.le_add_left _ _))
  exact universal_poly hc (name_poly hc m) z B

theorem packet_fields (x : Word) {c : Nat} (hc : 3≤c) :
    onesPrefix (Parse.packet c x)+2=c ∧ tailU (Parse.packet c x)=x ∧
    (Parse.packet c x).length=c-1+x.length := by
  have p : Parse.packet c x=Binary.unary.encode (c-2)++x :=
    by simp [Binary.unary,Parse.packet,Parse.count]
  rw [p]
  have u := unary_bits (c-2) x
  exact ⟨by rw [u.1];omega,u.2.1,by simp [Binary.unary];omega⟩

theorem meta_fields (name x : Word) (d : Nat) {c : Nat} (hc : 3≤c)
    (he : exactTwo (selector name d) c) :
    recName (header (Parse.packet c x))=name ∧ exponent (Parse.packet c x)=d := by
  let V := Binary.unary.encode d++[true]
  have s : header (Parse.packet c x)=Binary.unary.encode name.length++(name++V) := by
    rw [header,(packet_fields x hc).1,val_spec he,selector,(ordinal_spec _).2]
    simp [List.append_assoc,V]
  rw [exponent,s,recRest,recName]
  have u := unary_bits name.length (name++V)
  rw [u.1,u.2.1,List.take_left,List.drop_left]
  exact ⟨rfl,(unary_bits d _).1⟩

theorem packet_exact (name x : Word) (d : Nat) {c : Nat} (hc : 3≤c)
    (he : exactTwo (selector name d) c) :
    execute (Parse.packet c x)=universal name x (2^(d*(x.length+1))) ∧
    size (Parse.packet c x)=c-1+x.length+2^(d*(x.length+1)) := by
  have v := meta_fields name x d hc he
  have p := packet_fields x hc
  simp only [execute,size,budget,v.1,v.2,p.2.1,p.2.2,and_self,eq_self]

#print axioms execute_poly
#print axioms packet_exact

end FixedOctal.Dial

