import EffectiveFold

/-! Executable projections for self-delimiting pairs. Only their
behavior on valid encoded pairs is required and asserted. -/
namespace StopOctal.Effective
open StopOctal.Listed StopOctal.Binary StopOctal.Assembler

variable {r d : Nat} {s : Memory}

def saveBit (d : Nat) (right b : Bool) := if right then skip else push d b

def saveTail (r d : Nat) (right : Bool) := if right then reverseTo r d else clear r

def splitPair (r d : Nat) (right : Bool) :=
  drain r (saveTail r d right) (branch r skip (saveBit d right false) (saveBit d right true))

theorem split_run (hr : r≠d) (right : Bool) (x y : Bits) (s : Memory) (hs : s r=pair x y) :
    (splitPair r d right).Runs s
      (put (put s r []) d ((if right then y else x).reverse ++ s d)) := by
  induction x generalizing s with
  | nil =>
    rw [pair_nil] at hs
    have he := drain_empty (set_here s r []) (saveTail r d right)
      (branch r skip (saveBit d right false) (saveBit d right true))
    cases right with
    | false =>
      have hx := clear_run r (put s r y)
      rw [overwrite] at hx
      apply (drain_bit hs hx he).target
      simp [← set_other s r [] (Ne.symm hr),put_same]
    | true =>
      have hx := reverse_run hr (put s r y)
      rw [overwrite,set_here,set_other _ _ _ (Ne.symm hr)] at hx
      apply drain_bit hs hx
      apply drain_empty
      simp [hr]
  | cons b xs ih =>
    rw [pair_cons] at hs
    let t := put s r (pair xs y)
    cases right with
    | true =>
      have hb : (branch r skip (saveBit d true false) (saveBit d true true)).Runs
          (put s r (b::pair xs y)) t := by
        apply branch_bit (set_here _ _ _) _ skip
        rw [overwrite]
        cases b <;> exact skip_run _
      apply (drain_bit hs hb (ih t (set_here _ _ _))).target
      simp [t,Ne.symm hr]
    | false =>
      have hb : (branch r skip (saveBit d false false) (saveBit d false true)).Runs
          (put s r (b::pair xs y)) (put t d (b::s d)) := by
        apply branch_bit (set_here _ _ _) _ skip
        rw [overwrite]
        have hx := Assembler.push_run d b t
        rw [show t d=s d from set_other _ _ _ (Ne.symm hr)] at hx
        cases b <;> exact hx
      apply (drain_bit hs hb (ih _ (by simp [t,hr]))).target
      rw [commute t (b::s d) [] (Ne.symm hr)]
      simp [t]

variable {X : Type} {C : Context X} {f g : X → Bits}

theorem projection_pair (right : Bool) (h : Computes C (fun x => pair (f x) (g x))) :
    Computes C (fun x => if right then g x else f x) := by
  have hr : Computes C (fun x => (if right then g x else f x).reverse) := by
    intro n hn
    obtain ⟨B,hB⟩ := h (n+1) (by omega)
    refine ⟨Assembler.seq B (splitPair (n+1) n right),?_⟩
    intro x s hx hs
    apply ((hB x s hx (hs.above (by omega))).seq
      (split_run (by omega : n+1≠n) right (f x) (g x) _ (set_here _ _ _))).target
    rw [overwrite,restore (hs _ (by omega : n≤n+1))]
    simp [hs.absent]
  exact hr.reverse.eq (fun x => List.reverse_reverse _)

theorem first_pair (h : Computes C (fun x => pair (f x) (g x))) : Computes C f :=
  projection_pair false h

theorem second_pair (h : Computes C (fun x => pair (f x) (g x))) : Computes C g :=
  projection_pair true h

theorem pair_iff : Computes C (fun x => pair (f x) (g x)) ↔ Computes C f ∧ Computes C g :=
  ⟨fun h => ⟨first_pair h,second_pair h⟩,fun h => h.1.pair h.2⟩

end StopOctal.Effective


