import Dynamic

/-! The fixed bounded interpreter which also works on *self-input* for
an arbitrary finite program. The universal diagonal below needs this
uniformity, not a family of separately chosen bounds or decoders. -/
namespace StopOctal.Second.Dynamic
open Binary Effective ZipTape

theorem run_test {q a : Nat} (P : Partial.Spec q a) (u : List (Fin a)) (n : Nat) :
    (query P (atTime P u n)).isNone=true ↔ Partial.run P u (n+1)=none := by
  have step (t : Nat) (c : Tape.Config q a) (he : Partial.run P u t=some c) :
      (query P (atTime P u t)).isNone=true ↔ Partial.run P u (t+1)=none := by
    rw [←(trace he).query_eq,Partial.run,he]
    simp [Partial.tick]
  induction n with
  | zero => exact step 0 _ rfl
  | succ n ih =>
    cases hk : Partial.run P u (n+1) with
    | some c => exact step _ _ hk
    | none =>
      have hh := Option.isNone_iff_eq_none.mp (ih.mpr hk)
      rw [Partial.run,hk,atTime,recur]
      unfold atTime at hh
      simp only [ZipTape.advance,hh]
      exact iff_of_true rfl rfl

theorem reports_done (T : Binary.Program) (w : Bits) (k n : Nat) :
    reports (Source.loadedOne T (arg w k)) (2*(arg w k).length+(n+1))=
      Trial.done T w k n := by
  apply Bool.eq_iff_iff.mpr
  unfold Trial.done reports Source.loadedOne
  rw [←input_length T (arg w k),Partial.report_at,run_test]

variable {X : Type} {C : Context X} {p : X → Binary.Program}
    {w : X → Bits} {k n : X → Nat}

theorem done_ready (hp : Source.Data C p) (hw : Computes C w)
    (hk : Number C k) (hn : Number C n) :
    Boolean C (fun x => Trial.done (p x) (w x) (k x) (n x)) := by
  have ha : Computes C (fun x => arg (w x) (k x)) := hw.pair hk
  have hh := Source.observed hp ha
  apply (report_ready hh (((numer C 2).mul (Source.length_bits ha)).add hn.inc)).eq
  intro x
  exact congrArg bit (reports_done (p x) (w x) (k x) (n x))

theorem pulse_ready (hp : Source.Data C p) (hw : Computes C w) (hn : Number C n) :
    Boolean C (fun x => Trial.pulse (p x) (w x) (n x)) := by
  have hf : Number C (fun x => Trial.candidate (p x) (w x) (n x)) := by
    apply Ground.rec_number hn (fun x => Trial.candidate (p x) (w x))
      (fun x s k => if Trial.done (p x) (w x) k s then k+1 else k) (numer C 0)
    · intro m _
      let e := extends_old C (prodCode num num) m
      have hk : Number (C.extend (prodCode num num) m) (fun x => x.2.2) := current_value C num m
      have hh := done_ready (hp.weaken e) (hw.weaken e) hk (current_count C num m)
      exact Boolean.ite num (u:=fun x => x.2.2+1) (v:=fun x => x.2.2) hh hk.inc hk
    · intro x i;rw [Trial.candidate]
  exact done_ready hp hw hf hn

theorem diagonal_ready :
    Boolean (stageCtx Source.name) (fun x => Trial.pulse x.1 (Source.name x.1) x.2) := by
  have ht : Source.Data (stageCtx Source.name) Prod.fst :=
    Source.data (extends_old (inputCtx Source.name) num 1)
  have hn : Number (stageCtx Source.name) Prod.snd := current _ _ _
  exact pulse_ready ht ht.word hn

end StopOctal.Second.Dynamic
