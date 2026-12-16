import XCostNat
import XConcreteSource
import EffectiveSearch

set_option autoImplicit false
namespace FixedOctal.Cost
open StopOctal Effective Stack Listed Steps Assembler Timed
open FixedOctal Bits Standard

/-! Extraction of a literal decider from a timed, finite register program.
The designated bit is read at the end, and the true and false exits
are different control states. -/
abbrev ExitState (B : Block) : Type := Option (Sum B.Label (Option Bool))

def resultFlag {B : Block} (q : ExitState B) :=
  match q with | some (.inr (some true)) => true | _ => false

def finishProgram (B : Block) (j : Nat) : Stack.Program (ExitState B) Nat where
  start := some (.inl B.first)
  input := 0
  code
    | some (.inl q) => (B.cmd q).mapPC (link Sum.inl (some (.inr none)))
    | some (.inr none) => .pop j (some (.inr (some false))) (some (.inr (some false))) (some (.inr (some true)))
    | _ => .halt

def boolFinish (B : Block) (j : Nat) (b : Bool) (m : Memory) : Stack.State (ExitState B) Nat :=
  (some (.inr (some b)),put m j [])

theorem result_run {B : Block} {j : Nat} {m u : Memory} {w : Word} {n : Nat} {b : Bool}
    (h : InTime B m u n) (hu : u j=[b]) (hm : m=load 0 w) :
    Within (Stack.step (finishProgram B j)) (Stack.initial (finishProgram B j) w)
      (boolFinish B j b u) (n+1) := by
  obtain ⟨t,ht,he⟩ := h
  let k := (some (.inr none) : ExitState B)
  let f : B.State → Stack.State (ExitState B) Nat := fun x => (link Sum.inl k x.1,x.2)
  have hk : iter (Stack.step (finishProgram B j)) (f (B.entry m)) t=some (f (B.exit u)) := by
    apply lift_iter f _ he
    rintro ⟨q,s⟩ y e
    cases q with
    | none => cases e
    | some q =>
      change Stack.act s (B.cmd q)=some y at e
      change Stack.act s ((B.cmd q).mapPC (link Sum.inl k))=_
      rw [relabel,e]
      rfl
  have r : Stack.step (finishProgram B j) (f (B.exit u)) =some (boolFinish B j b u) := by
    cases b <;> simp [Stack.step,Stack.act,finishProgram,boolFinish,f,hu,k,Block.exit,link]
  rw [hm] at hk
  exact (Within.trans ⟨t,ht,hk⟩ (Within.one r))

theorem compress_iter {Q R : Type} [Listed Q] [DecidableEq R]
    (M : Stack.Program Q R) {x y : Stack.State Q R} {z : Stack.State Q (Reg M)} {n : Nat}
    (h : iter (Stack.step M) x n=some y) (hr : Rel M x z) :
    ∃ v, iter (Stack.step (compress M)) z n=some v ∧ Rel M y v := by
  induction n generalizing y with
  | zero =>
    cases h
    exact ⟨z,rfl,hr⟩
  | succ n ih =>
    rw [iter] at h
    cases e : iter (Stack.step M) x n with
    | none => simp [e] at h
    | some t =>
      obtain ⟨u,hu,rl⟩ := ih e
      have e' : Stack.step M t=some y := by simpa [e] using h
      obtain ⟨v,hv,r⟩ := compress_some M t y u rl e'
      exact ⟨v,by rw [iter,hu];exact hv,r⟩

def tableDecider (B : Block) (j : Nat) : Standard.Decider where
  machine := Stack.compile (compress (finishProgram B j))
  label p := resultFlag (Listed.decode p).2

theorem extracted_decides (B : Block) (j : Nat) (b : Bool) (u : Memory) (w : Word) (T : Nat)
    (h : Within (Stack.step (finishProgram B j)) (Stack.initial (finishProgram B j) w)
      (boolFinish B j b u) T) :
    Standard.Life (tableDecider B j) w b (1+T*(2*(w.length+T)+2)) := by
  let M := finishProgram B j
  let N := compress M
  let N' := Stack.cpu N
  let x := boolFinish B j b u
  obtain ⟨t,ht,hs⟩ := h
  obtain ⟨v,hv,hr⟩ := compress_iter M hs (rel_initial M w)
  have terminal : Stack.step M x=none := rfl
  have tt := time_on_input N w hv
  obtain ⟨n,hn,hN⟩ := tt
  have hle : n≤1+T*(2*(w.length+T)+2) := by
    have z : 2*(w.length+t)+2≤2*(w.length+T)+2 := by omega
    exact Nat.le_trans hn (Nat.add_le_add_left (Nat.mul_le_mul ht z) 1)
  change ∃ t≤_,∃ c, Partial.run _ _ t=some c ∧ _ ∧ _
  refine ⟨n,hle,Single.pack (Stack.represent v),?_,?_,?_⟩
  · change Partial.run (Single.machine N').table.spec ((Single.compile N').input w) n=_
    rw [Partial.table_equiv,Steps.partial_iter,Single.packed_init,Single.packed_iter,hN];rfl
  · have a := macro_halt N v (compress_none M x v hr terminal)
    have k := Single.packed_step N' (Stack.represent v)
    rw [a] at k
    have e : Partial.tick (Single.machine N') (Single.pack (Stack.represent v))=none := k
    change Partial.instruction (Single.machine N').table.spec (Single.pack (Stack.represent v))=none
    rw [Partial.table_equiv]
    unfold Partial.tick at e
    cases h : Partial.instruction (Single.machine N') (Single.pack (Stack.represent v)) <;> simp_all
  · change resultFlag (Listed.decode (Listed.code ((Stack.represent v).pc))).2=b
    rw [Listed.decode_code,show (Stack.represent v).pc.2=v.1 from rfl,←hr.1]
    cases b <;> rfl

theorem extracted_origin (B : Block) (j : Nat) (b : Bool) (u : Memory) (w : Word) (T : Nat)
    (h : Within (Stack.step (finishProgram B j)) (Stack.initial (finishProgram B j) w)
      (boolFinish B j b u) T) :
    ∃ t ≤ 1+T*(2*(w.length+T)+2), ∃ c,
      Partial.run (tableDecider B j).machine.control.spec ((tableDecider B j).machine.input w) t = some c ∧
      Partial.instruction (tableDecider B j).machine.control.spec c=none ∧
      (tableDecider B j).label c.state=b ∧ c.head=0 := by
  let M := finishProgram B j
  let N := compress M
  let N' := Stack.cpu N
  let x := boolFinish B j b u
  obtain ⟨t,ht,hs⟩ := h
  obtain ⟨v,hv,hr⟩ := compress_iter M hs (rel_initial M w)
  have terminal : Stack.step M x=none := rfl
  have tt := time_on_input N w hv
  obtain ⟨n,hn,hN⟩ := tt
  have hle : n≤1+T*(2*(w.length+T)+2) := by
    have z : 2*(w.length+t)+2≤2*(w.length+T)+2 := by omega
    exact Nat.le_trans hn (Nat.add_le_add_left (Nat.mul_le_mul ht z) 1)
  change ∃ t≤_,∃ c, Partial.run _ _ t=some c ∧ _ ∧ _
  refine ⟨n,hle,Single.pack (Stack.represent v),?_,?_,?_,rfl⟩
  · change Partial.run (Single.machine N').table.spec ((Single.compile N').input w) n=_
    rw [Partial.table_equiv,Steps.partial_iter,Single.packed_init,Single.packed_iter,hN];rfl
  · have a := macro_halt N v (compress_none M x v hr terminal)
    have k := Single.packed_step N' (Stack.represent v)
    rw [a] at k
    have e : Partial.tick (Single.machine N') (Single.pack (Stack.represent v))=none := k
    change Partial.instruction (Single.machine N').table.spec (Single.pack (Stack.represent v))=none
    rw [Partial.table_equiv]
    unfold Partial.tick at e
    cases h : Partial.instruction (Single.machine N') (Single.pack (Stack.represent v)) <;> simp_all
  · change resultFlag (Listed.decode (Listed.code ((Stack.represent v).pc))).2=b
    rw [Listed.decode_code,show (Stack.represent v).pc.2=v.1 from rfl,←hr.1]
    cases b <;> rfl

theorem timed_decider {f : Word → Bool} {T : Word → Nat}
    (h : Flag (inputCtx (id : Word → Word)) f T) :
    ∃ D : Standard.Decider, ∀ w, Standard.Life D w (f w)
      (1+(T w+1)*(2*(w.length+(T w+1))+2)) := by
  -- The state initially contains the reversed input once, exactly as in the original stack CPU.
  obtain ⟨B,hB⟩ := h 1 (by decide)
  refine ⟨tableDecider B 1,fun w => ?_⟩
  let m := load (R:=Nat) 0 w
  have hx : (inputCtx (id : Word → Word)).holds w m := by simp [inputCtx,m,load,put]
  have hs : Fresh m 1 := by
    intro j hj
    simp [m,load,show j≠0 by omega]
  let u := put m 1 (Effective.bit (f w))
  exact extracted_decides B 1 (f w) u w (T w+1)
     (result_run (hB w m hx hs) (set_here _ _ _) rfl)

theorem timed_origin {f : Word → Bool} {T : Word → Nat}
    (h : Flag (inputCtx (id : Word → Word)) f T) :
    ∃ D : Standard.Decider, ∀ w, ∃ t ≤ 1+(T w+1)*(2*(w.length+(T w+1))+2), ∃ c,
      Partial.run D.machine.control.spec (D.machine.input w) t=some c ∧
      Partial.instruction D.machine.control.spec c=none ∧
      D.label c.state=f w ∧ c.head=0 := by
  -- The state initially contains the reversed input once, exactly as in the original stack CPU.
  obtain ⟨B,hB⟩ := h 1 (by decide)
  refine ⟨tableDecider B 1,fun w => ?_⟩
  let m := load (R:=Nat) 0 w
  have hx : (inputCtx (id : Word → Word)).holds w m := by simp [inputCtx,m,load,put]
  have hs : Fresh m 1 := by
    intro j hj
    simp [m,load,show j≠0 by omega]
  let u := put m 1 (Effective.bit (f w))
  exact extracted_origin B 1 (f w) u w (T w+1)
     (result_run (hB w m hx hs) (set_here _ _ _) rfl)

end FixedOctal.Cost

