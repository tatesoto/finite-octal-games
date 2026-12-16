import MarkedUnary

/-! A fixed finite controller for each given predicate. Its behavior
is prescribed at *all* positive marker exponents, not just the validity
domain of pair encodings. -/
namespace StopOctal.Marked
open Listed Binary Assembler Effective Second Second.Universal

def unaryIndex (n : Nat) := num (n+1)

theorem unary_fixed (T : Binary.Program) :
    Boolean (stageCtx unaryIndex) (fun x => Trial.pulse T (unrank x.1) x.2) := by
  have hn : Number (stageCtx unaryIndex) (fun x => x.1+1) :=
    (input_value unaryIndex).lift num 1
  have hw : Computes (stageCtx unaryIndex) (fun x => unrank x.1) := by
    apply (unrank_ready hn.pred).eq;intro x;rw [Nat.add_sub_cancel]
  have hs : Source.Data (stageCtx unaryIndex) (fun _ => T) :=
    table (constant _ (Source.name T))
  have ht : Number (stageCtx unaryIndex) Prod.snd := current _ _ _
  exact Dynamic.pulse_ready hs hw ht

theorem fixed_controller (T : Binary.Program) :
    ∃ B : Block, ∀ n, Ready B (num (n+1)) (Trial.pulse T (unrank n)) := by
  obtain ⟨B,hB⟩ := unary_fixed T 2 (by decide : 2≤2)
  refine ⟨B,fun n j => ?_⟩
  have h := staged unaryIndex n j
  exact hB (n,j) _ h.1 h.2

theorem prescribe {A : Bits → Prop} (ha : Second.SigmaTwo A) :
    ∃ (q a : Nat) (M : Machine q a),
      (∀ e, 0<e → (M.run e e).head= -(e:Int)) ∧
      (∀ e n, n<e → M.reports e n=false) ∧
      ∀ n, Quiet (M.reports (n+1)) ↔ A (unrank n) := by
  obtain ⟨T,hT⟩ := ha
  obtain ⟨B,hB⟩ := fixed_controller T
  refine ⟨_,_,marked B,fun _ he => Loader.shock_head _ _ he,
    fun _ _ hn => Loader.before_silent _ _ hn,fun n => ?_⟩
  exact (marked_quiet (Nat.succ_pos _) (hB n)).trans
    ((Trial.pulse_iff T (unrank n)).trans (hT _).symm)

theorem prescribe_bits {A : Bits → Prop} (ha : Second.SigmaTwo A) :
    ∃ (q a : Nat) (M : Machine q a),
      (∀ e, 0<e → (M.run e e).head= -(e:Int)) ∧
      (∀ e n, n<e → M.reports e n=false) ∧
      ∀ w, Quiet (M.reports (rankBits w+1)) ↔ A w := by
  obtain ⟨q,a,M,hh,hs,h⟩ := prescribe ha
  exact ⟨q,a,M,hh,hs,fun w => by simpa only [unrank_rank] using h (rankBits w)⟩

end StopOctal.Marked
