import RawGame

/-! Explicit arithmetical quantifiers on the binary-input partial-table model.
There is no oracle: the inner semidecision is the ordinary partial machine,
and the pairing is a self-delimiting binary string followed by unary k. -/
namespace StopOctal.Second
open Binary Effective

def arg (w : Bits) (k : Nat) := pair w (num k)
def SigmaTwo (A : Bits → Prop) :=
  ∃ T : Binary.Program, ∀ w, A w ↔ ∃ k, ¬Accepts T (arg w k)

def Quiet (f : Nat → Bool) := ∃ N, ∀ n, N≤n → f n=false

namespace Trial
open ZipTape
variable (T : Binary.Program) (w : Bits)

def done (k s : Nat) : Bool :=
  (query T.control.spec (atTime T.control.spec (T.input (arg w k)) s)).isNone

def candidate : Nat → Nat
  | 0 => 0
  | s+1 => if done T w (candidate s) s then candidate s+1 else candidate s

def pulse (s : Nat) := done T w (candidate T w s) s

theorem done_mono (k i j : Nat) (h : done T w k i=true) (hij : i≤j) :
    done T w k j=true := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hij
  clear hij
  induction d with
  | zero => exact h
  | succ d ih =>
    unfold done at ih ⊢
    have h0 := Option.isNone_iff_eq_none.mp ih
    rw [←Nat.add_assoc,atTime,recur]
    unfold atTime at h0
    simp only [ZipTape.advance,h0]
    rfl

theorem accepted (k : Nat) :
    Accepts T (arg w k) ↔ ∃ i, done T w k i=true := halts _ _

theorem under (k : Nat) (h : ¬Accepts T (arg w k)) (s : Nat) :
    candidate T w s ≤ k := by
  induction s with
  | zero => exact Nat.zero_le _
  | succ s ih =>
    rw [candidate]
    split
    · rename_i he
      have hne : candidate T w s ≠ k := fun e =>
        h ((accepted T w k).mpr ⟨s,e ▸ he⟩)
      omega
    · exact ih

theorem nondecreasing {i j : Nat} (hij : i≤j) : candidate T w i ≤ candidate T w j := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hij
  clear hij
  induction d with
  | zero => exact Nat.le_refl _
  | succ d ih =>
    rw [← Nat.add_assoc,candidate]
    split <;> omega

theorem quiet_of_bounded (k : Nat) (h : ∀ s, candidate T w s≤k) :
    Quiet (pulse T w) := by
  by_cases hit : ∃ s, candidate T w s=k
  · obtain ⟨s,hs⟩ := hit
    refine ⟨s,fun i hi => ?_⟩
    have hm := nondecreasing T w hi
    have hb := h (i+1)
    rw [candidate] at hb
    unfold pulse
    split at hb
    · omega
    · exact Bool.eq_false_iff.mpr ‹_›
  · cases k with
    | zero => exact False.elim (hit ⟨0,rfl⟩)
    | succ k =>
      apply quiet_of_bounded k
      intro s
      have := h s
      have hn : candidate T w s≠k+1 := fun e => hit ⟨s,e⟩
      omega

theorem pulse_iff : Quiet (pulse T w) ↔ ∃ k, ¬Accepts T (arg w k) := by
  constructor
  · rintro ⟨N,hN⟩
    refine ⟨candidate T w N,fun ha => ?_⟩
    obtain ⟨i,hi⟩ := (accepted _ _ _).mp ha
    have he (j : Nat) : candidate T w (N+j)=candidate T w N := by
      induction j with
      | zero => rfl
      | succ j ih =>
        have h0 := hN (N+j) (by omega)
        unfold pulse at h0
        rw [←Nat.add_assoc,candidate,h0]
        exact ih
    have hg := hN (N+i) (by omega)
    unfold pulse at hg
    rw [he,done_mono T w _ _ _ hi (by omega)] at hg
    contradiction
  · rintro ⟨k,hk⟩
    exact quiet_of_bounded T w k (under T w k hk)

theorem ready :
    Boolean (stageCtx (id : Bits → Bits)) (fun x => pulse T x.1 x.2) := by
  let C := stageCtx (id : Bits → Bits)
  have hw : Computes C Prod.fst := (input_value (id : Bits → Bits)).lift num 1
  have hn : Number C Prod.snd := current _ _ _
  have hf : Number C (fun x => candidate T x.1 x.2) := by
    apply Ground.rec_number hn (fun x => candidate T x.1)
      (fun x s k => if done T x.1 k s then k+1 else k) (numer C 0)
    · intro n _
      have hk : Number (C.extend (prodCode num num) n) (fun x => x.2.2) := current_value C num n
      have hu : Computes (C.extend (prodCode num num) n) (fun x => arg x.1.1 x.2.2) :=
        (hw.lift (prodCode num num) n).pair hk
      exact Boolean.ite num (u:=fun x => x.2.2+1) (v:=fun x => x.2.2)
        ((bounded hu (current_count C num n) T).halted _) hk.inc hk
    · intro x i;rw [candidate]
  exact (bounded (hw.pair hf) hn T).halted _

end Trial
end StopOctal.Second
