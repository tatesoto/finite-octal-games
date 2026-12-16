import XCodecTimed

set_option autoImplicit false
namespace FixedOctal.Universal
open StopOctal Effective Assembler Timed Listed
open FixedOctal Bits Cost Decode Standard

def recName (w : Word) := (tailU w).take (onesPrefix w)
def recRest (w : Word) := (tailU w).drop (onesPrefix w)
def recOK (w : Word) := presentU w && decide (onesPrefix w≤(tailU w).length)

theorem extraction (w : Word) : Mass.extract w =
    if recOK w then some (recName w,recRest w) else none := by
  have e : Mass.fields w=Binary.getNat w := by
    induction w with
    | nil => rfl
    | cons b w ih => cases b <;> simp [Mass.fields,Binary.getNat,ih]
  unfold Mass.extract
  rw [e,parsedU]
  unfold recOK recName recRest
  by_cases t : presentU w = true
  · simp [t]
  · simp [t]

variable {X : Type} {C : Context X} {u : X → Word} {s : X → Nat}

theorem name_poly (hc : Local C) (h : Poly C s u) :
    Poly C s (fun x => recName (u x)) := (tailU_poly h).wordTake hc h.onesPrefix

theorem rest_poly (h : Poly C s u) :
    Poly C s (fun x => recRest (u x)) := (tailU_poly h).drop h.onesPrefix

theorem rec_poly (hc : Local C) (h : Poly C s u) :
    PolyB C s (fun x => recOK (u x)) :=
  (presentU_poly hc h).and (h.onesPrefix.le ((tailU_poly h).wordLen hc))

theorem all_poly (hc : Local C) (h : Poly C s u) :
    PolyB C s (fun x => (u x).all id) :=
  (h.onesPrefix.equals (h.wordLen hc)).eq (fun x => by
    apply congrArg Effective.bit
    change decide (onesPrefix (u x)=(u x).length)=(u x).all id
    generalize u x=w
    induction w with
    | nil => rfl
    | cons b w ih =>
      cases b with
      | false => simp [onesPrefix]
      | true =>
        simp only [onesPrefix,List.length_cons,List.all_cons,id,Bool.true_and,←ih]
        simp only [show (1+onesPrefix w=w.length+1) ↔ onesPrefix w=w.length by omega])

def SimulatorPoly (sim : Mass.Simulator) := ∀ {X : Type} {C : Context X} {s : X → Nat}
    {n w : X → Word} {t : X → Nat}, Local C → Poly C s n → Poly C s w → PolyN C s t →
    PolyB C s (fun x => sim (n x) (w x) (t x))

def unpack0 (u : Word) := u.drop 2
def unpack1 (u : Word) := recRest (unpack0 u)
def unpack2 (u : Word) := recRest (unpack1 u)
def scale (b : Nat) (x : Word) := 2^((b+1)*(x.length+1))

theorem mass_explicit (sim : Mass.Simulator) (B : Nat) (x : Word) :
    Mass.lang sim B x =
    (if 2≤x.length then
      if x.headD false then
        if x.tail.headD false then
          recOK (unpack0 x) && !(sim (recName (unpack0 x)) x (2^(B*x.length)))
        else
          recOK (unpack0 x) && recOK (unpack1 x) && (unpack2 x).all id &&
            sim (recName (unpack0 x)) (recName (unpack1 x)) (2^(unpack2 x).length)
      else !(x.tail.headD false)
    else false) := by
  cases x with
  | nil => rfl
  | cons b x =>
    cases x with
    | nil => cases b <;> rfl
    | cons c w =>
      cases b <;> cases c <;> simp [Mass.lang,unpack0,unpack1,unpack2,extraction] <;>
        repeat' (split <;> simp_all)

theorem unpack2_bound (x : Word) : (unpack2 x).length≤x.length := by
  unfold unpack2 unpack1 recRest unpack0
  simp [tailU]

theorem mass_poly (sim : Mass.Simulator) (hS : SimulatorPoly sim) (B : Nat) :
    PolyB (inputCtx (id : Word → Word)) (scale B) (Mass.lang sim B) := by
  let C := inputCtx (id : Word → Word)
  let k := scale B
  have hc := input_local (id : Word → Word)
  have pow_len (x : Word) : x.length+1≤k x := by
    refine Nat.le_trans (m:=2^(x.length+1)) (Nat.le_of_lt (Nat.lt_two_pow_self (n:=x.length+1))) ?_
    apply Nat.pow_le_pow_right (by decide)
    change x.length+1≤(B+1)*(x.length+1)
    rw [Nat.add_mul,Nat.one_mul]
    omega
  have h := Poly.rawInput.scale (fun x => Nat.le_trans (by omega) (pow_len x))
  have l := h.wordLen hc
  have u0 : Poly C k unpack0 := by
    apply h.tail.tail.eq
    intro x
    cases x with
    | nil => rfl
    | cons b x => cases x <;> rfl
  have u1 := rest_poly u0
  have u2 := rest_poly u1
  have n0 := name_poly hc u0
  have n1 := name_poly hc u1
  have U := u2.wordLen hc
  have e0 : Growth k (fun x => 2^(B*x.length)) := (Growth.base k).bound fun x => by
    apply Nat.pow_le_pow_right (by decide)
    change B*x.length≤(B+1)*(x.length+1)
    rw [Nat.add_mul,Nat.mul_add,Nat.one_mul]
    omega
  have e1 : Growth k (fun x => 2^(unpack2 x).length) := (Growth.base k).bound fun x => by
    apply Nat.le_trans (Nat.pow_le_pow_right (by decide) (unpack2_bound x))
    apply Nat.pow_le_pow_right (by decide)
    change x.length≤(B+1)*(x.length+1)
    rw [Nat.add_mul,Nat.one_mul]
    omega
  have s0 := hS hc n0 h (Poly.twoPower hc (l.fixed_num_mul B) e0)
  have s1 := hS hc n0 n1 (Poly.twoPower hc U e1)
  have r0 := rec_poly hc u0
  have r1 := rec_poly hc u1
  have f0 := r0.and s0.not
  have f1 := (((r0.and r1).and (all_poly hc u2))).and s1
  have dec := ((Poly.numeral C k 2).le l).bIf
    (h.head.bIf (h.tail.head.bIf f0 f1) h.tail.head.not) (Poly.flag C k false)
  apply dec.eq
  intro x
  apply congrArg Effective.bit
  simp only [id,decide_eq_true_eq]
  exact (mass_explicit sim B x).symm

theorem mass_poly_exp (sim : Mass.Simulator) (h : SimulatorPoly sim) (b : Nat) :
    PolyB (inputCtx (id : Word → Word)) (fun x => 2^(x.length+1)) (Mass.lang sim b) := by
  obtain ⟨lg,T,p,g⟩ := mass_poly sim h b
  have e : Growth (fun x : Word => 2^(x.length+1)) (scale b) := by
    refine ⟨1,b+1,fun x => ?_⟩
    rw [Nat.one_mul,scale,Nat.mul_comm (b+1),Nat.pow_mul]
    apply Nat.pow_le_pow_left
    exact Nat.le_succ _
  exact ⟨lg.comp id e,T,p,g.comp id e⟩

theorem mass_E (sim : Mass.Simulator) (h : SimulatorPoly sim) (b : Nat) :
    Standard.E (Mass.lang sim b) := Poly.closedE (mass_poly_exp sim h b)

end FixedOctal.Universal

