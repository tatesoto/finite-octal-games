import RawTransfer
import DataList
/-! Uniform raw emission of a literal octal word, even for empty or
duplicate-permitting move lists. The short table is a *fixed* finite
function; we prove the lookup lemma abstractly, not by reducing it. -/
namespace StopOctal.Effective
open StopOctal.Binary

namespace Emit
variable {X : Type} {C : Context X} {u b : X → List Nat} {d : X → Nat}

theorem contains (hu : Gets C u) (hd : Number C d) :
    Boolean C (fun x => (u x).contains (d x)) :=
  (hu.contains (a:=d) hd).bool

/-- Any fixed finite prefix of any function is a table lookup. -/
theorem finite_table (f : Nat → Bits) (N : Nat) (hd : Number C d) :
    Computes C (fun x => if d x<N then f (d x) else []) := by
  induction N with
  | zero => simpa using empty C
  | succ N ih =>
    apply ((hd.equals (numer C N)).cond (constant C (f N)) ih).eq
    intro x
    by_cases hh : d x=N
    · simp [hh]
    · have h' : d x<N+1 ↔ d x<N := by omega
      simp [hh,h']

def digit (n : Nat) : Bits :=
  Raw.triple ⟨n%8,Nat.mod_lt _ (by decide)⟩

theorem long_digit (hu : Gets C u) (hb : Gets C b) (hd : Number C d) :
    Computes C (fun x => digit
      ((if (u x).contains (d x) then 2 else 0) +
       (if (b x).contains (d x) then 4 else 0))) := by
  have t := contains hb hd
  apply ((contains hu hd).cond
    (t.cond (constant C (digit 6)) (constant C (digit 2)))
    (t.cond (constant C (digit 4)) (constant C (digit 0)))).eq
  intro x
  cases (u x).contains (d x) <;> cases (b x).contains (d x) <;> rfl

theorem read (hu : Gets C u) (hb : Gets C b) (hd : Number C d) :
    Computes C (fun x => digit ((Short.extend (u x) (b x)).digit (d x))) := by
  have s := finite_table (fun n => digit (Short.shortRules.digit n)) (3*P) hd
  apply ((hd.lt (numer C (3*P))).cond s (long_digit hu hb hd)).eq
  intro x
  simp only [Short.extend,decide_eq_true_eq]
  split <;> rfl

def step (u b : List Nat) (i : Nat) (t : Bits) :=
  t ++ digit ((Short.extend u b).digit (i+1))

theorem emitted (u b : List Nat) (n : Nat) :
    recur [] (step u b) n =
      (List.range n).flatMap (fun i => digit ((Short.extend u b).digit (i+1))) := by
  induction n with
  | zero => simp [recur]
  | succ n ih =>
    rw [recur,ih,List.range_succ,List.flatMap_append,step]
    simp

theorem as_range (R : Rules) :
    Raw.emit (WordCode.digits R) =
     (List.range R.width).flatMap (fun i => digit (R.digit (i+1))) := by
  let f := fun i : Nat => (⟨R.digit (i+1)%8,Nat.mod_lt _ (by decide)⟩ : Fin 8)
  have hw : WordCode.digits R=(List.range R.width).map f := by
    apply List.ext_getElem
    · simp [WordCode.digits]
    · intro i hi hj
      simp [WordCode.digits,f]
  rw [Raw.emit,hw,List.flatMap_map]
  rfl

end Emit

theorem emit_ready {X : Type} {C : Context X} {u b : X → List Nat}
    (hu : Gets C u) (hb : Gets C b) :
    Computes C (fun x => Raw.emit (WordCode.digits (Short.extend (u x) (b x)))) := by
  have hw : Number C (fun x => (Short.extend (u x) (b x)).width) :=
    ((numer C (3*P)).add (hu.sum.nat)).add (hb.sum.nat)
  have h := primitive (id : Bits → Bits) (z:=fun _ => []) (s:=fun x => Emit.step (u x) (b x))
    hw (empty C) (fun n _ =>
      (current_value C id n).append
        (Emit.read (hu.weaken (extends_old _ _ _)) (hb.weaken (extends_old _ _ _))
          (current_count C id n).inc))
  apply h.eq
  intro x
  rw [Emit.as_range]
  exact Emit.emitted _ _ _

end StopOctal.Effective

