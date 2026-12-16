import RawRules
/-! Register realizability of mex and of the exact legal option list. -/
namespace StopOctal.Effective.Ground
open Binary WordCode

theorem fold_mex (xs : List Nat) (k fuel : Nat) :
    (List.range' k fuel).foldr (fun i z => if xs.contains i then z else i)
      (k+fuel) = mexAt xs k fuel := by
  induction fuel generalizing k with
  | zero => rfl
  | succ n ih =>
    rw [List.range'_succ,List.foldr_cons,mexAt]
    rw [show k+(n+1)=k+1+n by omega,ih]

variable {X : Type} {C : Context X} {w : X → OctalWord}
    {d : X → Nat} {xs : X → List Nat}

theorem mex_ready (h : Gets C xs) : Number C (fun x => mex (xs x)) := by
  have hf : Gets C (fun x => (xs x).sum+1) := h.sum.nat.inc
  have hfold := hf.range.foldr (B:=fun _ => Nat) hf
    (fun x i z => if (xs x).contains i then z else i)
    (fun e _ _ hi hz => Gets.cond ((h.weaken e).contains hi) hz hi)
  apply hfold.eq
  intro x
  dsimp only [mex]
  rw [List.range_eq_range']
  simpa only [Nat.zero_add] using fold_mex (xs x) 0 ((xs x).sum+1)

theorem dec_and (P Q : Prop) [Decidable P] [Decidable Q] :
    decide (P ∧ Q)=(decide P && decide Q) := Bool.eq_iff_iff.mpr (by simp)

theorem one_ready {Q : X → Prop} [∀ x, Decidable (Q x)] (a : X → Unit → Nat)
    (hb : Boolean C (fun x => decide (Q x))) (ha : Number C (fun x => a x ())) :
    Gets C (fun x => oneIf (Q x) (a x)) := by
  have hp : Gets C (fun x => decide (Q x)) := hb
  have hv : Gets C (fun x => a x ()) := ha
  apply (hp.cond (hv.cons (.nil _)) (.nil _)).eq
  intro x
  simp [oneIf]

def look (xs : List Nat) (i : Nat) : Nat := (xs[i]?).getD 0

theorem lookup_ready (h : Gets C xs) (hd : Number C d) :
    Number C (fun x => look (xs x) (d x)) :=
  Source.indexed (r:=num) (u:=xs) h.bits hd 0

theorem options_ready (h : Computes C (fun x => Raw.emit (w x))) (hs : Gets C xs)
    (hd : Number C d) :
    Gets C (fun x => options (parse (w x)) (look (xs x)) (d x)) := by
  have hw : Gets C (fun x => (parse (w x)).width+1) := (width h).inc
  have hn : Gets C d := hd
  have h0 := one_ready (fun (_:X) _ => 0) (allowed h hd 0 (by decide)) (numer C 0)
  have h1 := hw.range.flatMap (B:=fun _ => Nat) (fun x j =>
      oneIf (allow (parse (w x)) 1 j ∧ j<d x) (fun _ => look (xs x) (d x-j))) (by
    intro Y D p e j hj
    apply one_ready
    · simpa only [dec_and] using (allowed (h.weaken e) hj.nat 1 (by decide)).conj
        (hj.nat.lt (hn.weaken e).nat)
    · exact lookup_ready (hs.weaken e) ((hn.weaken e).nat.sub hj.nat))
  have h2 := hw.range.flatMap (B:=fun _ => Nat) (fun x j =>
      (List.range (d x)).flatMap fun i =>
        oneIf (allow (parse (w x)) 2 j ∧ 0<i ∧ i+j<d x)
          (fun _ => look (xs x) i ^^^ look (xs x) (d x-j-i))) (by
    intro Y D p e j hj
    apply (hn.weaken e).range.flatMap (B:=fun _ => Nat)
    intro Z E p' e' i hi
    have f := e.trans e'
    apply one_ready
    · simpa only [dec_and] using (allowed (h.weaken f) (hj.weaken e').nat 2 (by decide)).conj
        (hi.nat.positive.conj ((hi.nat.add (hj.weaken e').nat).lt (hn.weaken f).nat))
    · exact xor_op (lookup_ready (hs.weaken f) hi.nat)
        (lookup_ready (hs.weaken f) (((hn.weaken f).nat.sub (hj.weaken e').nat).sub hi.nat)))
  exact (h0.append h1).append h2

end StopOctal.Effective.Ground
