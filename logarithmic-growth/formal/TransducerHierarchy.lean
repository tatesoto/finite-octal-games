import TransducerTotal

/-!
Literal arithmetical quantifiers: a *single total one-head table*
computes the Boolean matrix on every binary input, including malformed
codes. Witness numbers use unary and the same self-delimiting pairing
as the source languages. Appending two false bits guarantees a delimiter.
-/
namespace StopOctal.Transducer
open Binary Steps Listed Assembler

open Effective

def Decides (p : Bits → Bool) := Computes (fun w => [p w])

def SigmaOne (A : Bits → Prop) :=
  ∃ p : Bits → Bool, Decides p ∧
    ∀ w, A w ↔ ∃ n, p (pair w (num n))=true

def SigmaTwo (A : Bits → Prop) :=
  ∃ p : Bits → Bool, Decides p ∧
    ∀ w, A w ↔ ∃ k, ∀ n, p (pair (pair w (num k)) (num n))=true

def separate : Bits → Bits × Bits
  | [] => ([],[false])
  | [true] => ([false],[])
  | false::w => ([],w++[false,false])
  | true::b::w => (b::(separate w).1,(separate w).2)

theorem separate_spec (w : Bits) : pair (separate w).1 (separate w).2 = w++[false,false] := by
  match w with
  | [] => rfl
  | [true] => rfl
  | false::w => rfl
  | true::b::w =>
    simp only [separate,pair_cons,List.cons_append]
    exact congrArg (fun s => true::b::s) (separate_spec w)

theorem pair_append (w v u : Bits) : pair w (v++u)=pair w v++u := by
  induction w with
  | nil => rfl
  | cons a w ih => simp [pair_cons,ih]

theorem separate_pair (w v : Bits) :
    (separate (pair w v)).1=w ∧ (separate (pair w v)).2=v++[false,false] :=
  (pair_inj _ _ _ _).mp ((separate_spec _).trans (pair_append _ _ _).symm)

def base (w : Bits) := (separate w).1
def stageNo (w : Bits) := (separate w).2.length-2

theorem decode_arg (w : Bits) (n : Nat) :
    base (pair w (num n))=w ∧ stageNo (pair w (num n))=n := by
  have h := separate_pair w (num n)
  exact ⟨h.1,by rw [stageNo,h.2]; simp [num]⟩

variable {X : Type} {C : Context X} {u : X → Bits}

theorem bits_size (h : Effective.Computes C u) :
    Number C (fun x => (u x).length) := by
  have h' : Gets C (fun x => (u x).map id) := bitMap h bit id
  simpa using h'.length.nat

theorem fields (h : Effective.Computes C u) :
    Effective.Computes C (fun x => base (u x)) ∧ Number C (fun x => stageNo (u x)) := by
  have hh : Effective.Computes C (fun x => pair (separate (u x)).1 (separate (u x)).2) :=
    (h.append (constant C [false,false])).eq (fun x => (separate_spec (u x)).symm)
  obtain ⟨h1,h2⟩ := pair_iff.mp hh
  exact ⟨h1,(bits_size h2).sub (numer C 2)⟩

def matrix (T : Binary.Program) (b : Bits) := halted T (base b) (stageNo b)

theorem matrix_total (T : Binary.Program) : Decides (matrix T) := by
  have ht := fields (input_value (id : Bits → Bits))
  exact of_effective ((ZipTape.bounded ht.1 ht.2 T).halted T.control.spec)

theorem matrix_correct (T : Binary.Program) (w : Bits) :
    Accepts T w ↔ ∃ n, matrix T (pair w (num n))=true := by
  have he (k : Nat) : matrix T (pair w (num k))=halted T w k := by
    rw [matrix,(decode_arg w k).1,(decode_arg w k).2]
  simp only [he]
  exact ZipTape.halts _ _

theorem Decides.neg {p : Bits → Bool} (h : Decides p) : Decides (fun x => !p x) := by
  have ht : Boolean (inputCtx id) p := (equivalence _).mp h
  exact of_effective ht.neg

theorem sigma_one (A : Bits → Prop) : SigmaOne A ↔
    ∃ T : Binary.Program, ∀ w, Accepts T w ↔ A w := by
  constructor
  · rintro ⟨p,hp,hh⟩
    have hw : Effective.Computes (stageCtx (id : Bits → Bits)) Prod.fst :=
      (input_value (id : Bits → Bits)).lift num 1
    have hn : Number (stageCtx (id : Bits → Bits)) Prod.snd := current _ _ _
    have hs : Boolean (stageCtx (id : Bits → Bits)) (fun x => p (pair x.1 (num x.2))) :=
      Computes.apply hp (hw.pair hn)
    obtain ⟨T,hT⟩ := search id (fun w n => p (pair w (num n))) hs
    exact ⟨T,fun w => (hT w).trans (hh w).symm⟩
  · rintro ⟨T,hT⟩
    exact ⟨matrix T,matrix_total T,fun w => (hT w).symm.trans (matrix_correct T w)⟩

theorem universally (p : Bits → Bool) (w : Bits) :
    (∀ n, p (pair w (num n))=true) ↔ ¬∃ n, (!p (pair w (num n)))=true := by
  simp

theorem sigma_two (A : Bits → Prop) : SigmaTwo A ↔
    ∃ T : Binary.Program, ∀ w, A w ↔ ∃ k, ¬Accepts T (pair w (num k)) := by
  constructor
  · rintro ⟨p,hp,hh⟩
    let B := fun v => ∃ n, (!p (pair v (num n)))=true
    obtain ⟨T,hT⟩ := (sigma_one B).mp ⟨_,hp.neg,fun _ => Iff.rfl⟩
    refine ⟨T,fun w => (hh w).trans ?_⟩
    exact exists_congr (fun k => (universally p _).trans (not_congr (hT _).symm))
  · rintro ⟨T,hT⟩
    refine ⟨_,(matrix_total T).neg,fun w => (hT w).trans ?_⟩
    refine exists_congr fun k => ?_
    rw [matrix_correct]
    simp

theorem reduction_iff (A B : Bits → Prop) :
    ReducesTo A B ↔ ∃ f : Bits → Bits, Effective.Computes (inputCtx id) f ∧ ∀ w, A w ↔ B (f w) :=
  exists_congr fun f => and_congr_left' (equivalence f)

end StopOctal.Transducer

