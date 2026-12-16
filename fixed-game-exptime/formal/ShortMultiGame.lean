import ShortClasses
import XCompleteGuarded
import XPrefixUniversal
import XFixedCodeConverse

set_option autoImplicit false

/-! Transfer of the fixed-game claims to the deterministic multitape
model. Logspace reductions retain their explicit physical transducers.
For the lower bound the terminal observer is arbitrary; in particular
both outcome bits and the full Grundy value qualify. -/
namespace FixedOctal.Multi
open StopOctal Bits OneHead.Physical

def Sharp (L : Word → Prop) : Prop :=
  (∃ f, E f ∧ ∀ w, f w=true ↔ L w) ∧
  ∀ f, EXP f → ∃ F : Word → Word,
    LogReduction F ∧ (∀ x y,F x=F y → x=y) ∧
    (∀ w, Bits.Valid (F w) ∧ (L (F w) ↔ f w=true))

theorem sharp_iff {L : Word → Prop} : Sharp L ↔ SharpComplete L := by
  simp only [Sharp,SharpComplete,Hard,e_iff,exp_iff]

def Lower (R : Rules) (c J : Nat) : Prop :=
  ∀ {α : Type} (observe : Nat → α), observe 0 ≠ observe 4 →
    ∀ (M : Machine) (label : M.State → α), ∃ k, ∀ m, k ≤ m →
      ∃ w, Valid w ∧ w.length=(canonical (21*J)).length+6*c*(m+2) ∧
        (game R (value w) = 0 ∨ game R (value w) = 4) ∧
        ¬M.Reports label w (observe (game R (value w))) (2^(w.length/(24*c)))

theorem transfer_lower {R : Rules} {b c J : Nat} (hb : 0<b) (hc : 0<c)
    (h : Mass.LengthBound R b c J) : Lower R c J := by
  intro α observe distinct M label
  obtain ⟨k,r⟩ := h observe distinct M.single.machine (M.liftOutput label (observe 0))
  refine ⟨max k (2*((canonical (21*J)).length+54*c)+4),fun m hm => ?_⟩
  obtain ⟨w,a,l,s,n⟩ := r m (by omega)
  have t := progression_slow hb hc l (by omega)
  refine ⟨w,a,l,s,fun y => ?_⟩
  obtain ⟨i,j,q⟩ := M.single_report (observe 0) y
  exact n ⟨i,Nat.le_trans j (Nat.le_trans (slow_mono _
    (Nat.pow_le_pow_right (by decide : 0<2) t.2)) t.1),q⟩

theorem fixed_game (q : Nat) :
    ∃ G : Board.CertifiedGame q,
      Sharp (Wins G.game) ∧ Sharp (Loses G.game) ∧ ∃ c J,0<c ∧ Lower G.game c J := by
  obtain ⟨G⟩ := Board.fixed_EXPTIME_guarded 1 q (by decide)
  obtain ⟨b,c,J,hb,hc,h⟩ := G.lower
  exact ⟨G,sharp_iff.mpr G.full.2.2.1,sharp_iff.mpr G.full.2.2.2,
      c,J,hc,transfer_lower hb hc h⟩

open Board

theorem one_prefix :
    ∃ (Pfx : List Nat) (A K J Z : Nat),
      0<K ∧ K<A ∧ 0<J ∧
      ∀ f : Bits.Word→Bool, E f → ∀ lower,
        ∃ c,lower≤c ∧ 3≤c ∧ 65*J<Block.Q c ∧ Z<Block.Q c ∧
          ∃ e : Edits,
            e.terminal=A*(Block.threshold c-1)+K ∧
            game (parseWord (appendDigit Pfx e.terminal))=game (e.rules true true) ∧
            (∀ n,game (e.rules true true) n≤14) ∧
            ∃ O : Nat→Prop, Nonempty (Port e Z J O) ∧
              Port.Selects c O (fun x=>f x=true) := by
  simpa only [e_iff] using Board.one_fixed_prefix

theorem converse (R G : Rules) (u v a b : Word) (L : Word → Prop)
    (h : ∀ x,
      (¬NormalPlay.losing R [value (FixedCode.image u v a b x)] ∧
        NormalPlay.losing G [value (FixedCode.image u v a b x)]) ↔ L x) :
    ∃ f : Word → Bool, E f ∧ ∀ x, f x=true ↔ L x := by
  simpa only [e_iff] using FixedCode.converse R G u v a b L h

#print axioms fixed_game
#print axioms one_prefix
#print axioms converse
end FixedOctal.Multi

