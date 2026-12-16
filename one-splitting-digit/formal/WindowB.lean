import RawGame

/-! A *machine-level* positive semidecision via finite Guy–Smith windows.
The input language is literally three bits per digit, without a promise
on size, normal form, or bounded Grundy values. -/
namespace StopOctal.Effective.Ground
open Binary WordCode
variable {X : Type} {C : Context X} {w : X → OctalWord} {T p n s : X → Nat}

theorem implication (h : Computes C (fun x => Raw.emit (w x)))
    (ht : Number C T) (hp : Number C p) (hn : Number C n) :
    Boolean C (fun x => decide (T x ≤ n x →
        game (parse (w x)) (n x)=game (parse (w x)) (n x+p x))) := by
  apply ((ht.le hn).neg.disj
    ((game_ready h hn).equals (game_ready h (hn.add hp)))).eq
  intro x
  apply congrArg bit
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.or_eq_true,Bool.not_eq_true',decide_eq_true_eq,decide_eq_false_iff_not]
  by_cases he : T x ≤ n x <;> simp [he]

theorem check_ready (h : Computes C (fun x => Raw.emit (w x)))
    (ht : Number C T) (hp : Number C p) :
    Boolean C (fun x => checkPeriod (parse (w x)) (T x) (p x)) := by
  have hh : Gets C (fun x => 2*T x+p x+(parse (w x)).width) :=
    (((numer C 2).mul ht).add hp).add (width h)
  have htt : Gets C T := ht
  have hpp : Gets C p := hp
  have htst := hh.range.any (fun x i => !(decide (T x≤i →
      game (parse (w x)) i=game (parse (w x)) (i+p x)))) (by
    intro Y D r e i hi
    exact (implication (h.weaken e) (htt.weaken e).nat (hpp.weaken e).nat hi.nat).neg)
  apply ((ht.positive.conj hp.positive).conj htst.bool.neg).eq
  intro x
  dsimp only [checkPeriod]
  rw [List.all_eq_not_any_not,dec_and]

theorem stage_ready (h : Computes C (fun x => Raw.emit (w x))) (hs : Number C s) :
    Boolean C (fun x => stage (w x) (s x)) := by
  have hl : Gets C (fun x => s x+1) := hs.inc
  apply (hl.range.any (fun x t => (List.range (s x+1)).any fun k =>
      checkPeriod (parse (w x)) t k) ?_).bool
  intro Y D r e t ht
  apply (hl.weaken e).range.any
  intro Z E q e' k hk
  exact check_ready (h.weaken (e.trans e')) (ht.weaken e').nat hk.nat

end StopOctal.Effective.Ground

