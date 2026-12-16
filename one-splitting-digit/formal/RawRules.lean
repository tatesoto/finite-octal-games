import RawArithmetic
import SourceLookup

/-! Exact parsing of a stream of octal digits. A partial final triple is
dropped here; the language recognizer rejects such words separately. -/
namespace StopOctal.Raw
open Binary WordCode

def fromBits (a b c : Bool) : Fin 8 :=
  ⟨(if a then 4 else 0)+(if b then 2 else 0)+(if c then 1 else 0),by
    cases a <;> cases b <;> cases c <;> decide⟩

def unemit : Bits → OctalWord
  | a::b::c::t => fromBits a b c :: unemit t
  | _ => []

theorem fromBits_triple (a b c : Bool) : triple (fromBits a b c)=[a,b,c] := by
  cases a <;> cases b <;> cases c <;> rfl

theorem take_valid (s : Bits) : emit (unemit s)=s.take (3*(s.length/3)) := by
  match s with
  | [] | [_] | [_,_] => simp [unemit,emit]
  | a::b::c::t =>
    rw [unemit,emit,List.flatMap_cons,fromBits_triple]
    have hn : 3*((a::b::c::t).length/3) = 3*(t.length/3)+1+1+1 := by
      simp only [List.length_cons]; omega
    rw [hn,List.take_succ_cons,List.take_succ_cons,List.take_succ_cons]
    change a::b::c::emit (unemit t)=_
    rw [take_valid t]

theorem roundtrip (w : OctalWord) : unemit (emit w)=w := by
  apply emit_injective
  rw [take_valid,List.take_of_length_le]
  rw [emit_len]
  omega

theorem raw_bit (w : OctalWord) (i k : Nat) (hk : k<3) :
    ((emit w)[3*i+(2-k)]?).getD false = ((w[i]?).getD 0).val.testBit k := by
  induction w generalizing i with
  | nil => simp [emit,Nat.zero_testBit]
  | cons d t ih =>
    cases i with
    | zero =>
      have hc : k=0 ∨ k=1 ∨ k=2 := by omega
      rcases hc with rfl | rfl | rfl <;> rfl
    | succ i =>
      rw [show 3*(i+1)+(2-k) = 3*i+(2-k)+1+1+1 by omega]
      change ((d.val.testBit 2 :: d.val.testBit 1 :: d.val.testBit 0 :: emit t)[3*i+(2-k)+1+1+1]?).getD false = _
      simp only [List.getElem?_cons_succ,ih]

end StopOctal.Raw

namespace StopOctal.Effective.Ground
open Binary WordCode
variable {X : Type} {C : Context X} {w : X → OctalWord} {b : X → Bits}
    {d : X → Nat}

theorem usable (h : Computes C b) : Computes C (fun x => Raw.emit (Raw.unemit (b x))) := by
  have hl := Source.length_bits h
  have ht := hl.sub ((numer C 3).mul (third hl))
  apply (Source.skip_bits h.reverse ht).reverse.eq
  intro x
  rw [Raw.take_valid,List.drop_reverse,List.reverse_reverse]
  congr 1
  omega

theorem width (h : Computes C (fun x => Raw.emit (w x))) :
    Number C (fun x => (parse (w x)).width) := by
  apply (third (Source.length_bits h)).eq
  intro x
  dsimp only [parse]
  rw [Raw.emit_len]
  apply congrArg num
  omega

theorem allowed (h : Computes C (fun x => Raw.emit (w x))) (hd : Number C d)
    (k : Nat) (hk : k<3) : Boolean C (fun x => decide (allow (parse (w x)) k (d x))) := by
  have hb := Source.read_bit h (((numer C 3).mul hd.pred).add (numer C (2-k)))
  apply (hd.positive.conj ((hd.le (width h)).conj hb)).eq
  intro x
  dsimp only
  rw [Raw.raw_bit _ _ _ hk]
  apply congrArg bit
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true,decide_eq_true_eq,allow,parse]
  by_cases h0 : d x=0
  · simp [h0]
  · simp [h0]
    intro _ _
    exact ⟨of_decide_eq_true,decide_eq_true⟩

end StopOctal.Effective.Ground
