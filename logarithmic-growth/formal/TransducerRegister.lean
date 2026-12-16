import TransducerSpec

/-! Restore only the output, including every unused compressed track. -/
namespace StopOctal.Transducer
open Binary Steps Listed Assembler

open Stack

variable {Q : Type} [Listed Q] (M : Stack.Program Q Nat)

def Spare (s : Store (Reg M)) := ∀ i, (∀ r∈used M,register M r≠i) → s i=[]

theorem spare_init (w : Bits) : Spare M (load (compress M).input w) := by
  intro i h
  simp [load,put,compress,Ne.symm (h _ (input_used M))]

theorem spare_step {x y : State Q (Reg M)} (h : Spare M x.2)
    (hs : Stack.step (compress M) x=some y) : Spare M y.2 := by
  obtain ⟨q,s⟩ := x
  intro i hi
  have hz : s i=[] := h i hi
  have he := hi _ (reg_used M q)
  change Stack.act s ((M.code q).mapReg (register M))=some y at hs
  cases hc : M.code q with
  | halt => simp [hc,Command.mapReg,Stack.act] at hs
  | goto t =>
    simp only [hc,Command.mapReg,Stack.act,Option.some.injEq] at hs
    subst y; exact hz
  | push r b t =>
    rw [hc,Command.reg] at he
    simp only [hc,Command.mapReg,Stack.act,Option.some.injEq] at hs
    subst y
    simp [put,Ne.symm he,hz]
  | pop r e a b =>
    rw [hc,Command.reg] at he
    cases hv : s (register M r) with
    | nil =>
      simp only [hc,Command.mapReg,Stack.act,hv,Option.some.injEq] at hs
      subst y; exact hz
    | cons u us =>
      simp only [hc,Command.mapReg,Stack.act,hv,Option.some.injEq] at hs
      subst y
      simp [put,Ne.symm he,hz]

theorem spare_result {s : Store (Reg M)} {v : Bits}
    (h : Agree M (load M.input v) s) (hs : Spare M s) :
    s = load (compress M).input v := by
  funext i
  by_cases hi : ∃ r∈used M, register M r=i
  · obtain ⟨r,hr,rfl⟩ := hi
    rw [h r hr]
    simp only [load,put,compress,index_inj M hr (input_used M)]
  · have hu : ∀ r∈used M, register M r≠i := fun r hr hf => hi ⟨r,hr,hf⟩
    rw [hs i hu]
    exact (spare_init M v i hu).symm

theorem compress_trace (u : Bits) {x : State Q Nat} {n : Nat}
    (h : iter (Stack.step M) (Stack.initial M u) n=some x) :
    ∃ y, iter (Stack.step (compress M)) (Stack.initial (compress M) u) n=some y ∧
      Rel M x y ∧ Spare M y.2 := by
  induction n generalizing x with
  | zero =>
    obtain rfl := Option.some.inj h
    exact ⟨_,rfl,rel_initial _ _,spare_init M u⟩
  | succ n ih =>
    rw [iter] at h
    cases he : iter (Stack.step M) (Stack.initial M u) n with
    | none => simp [he] at h
    | some x' =>
      rw [he] at h
      obtain ⟨y,hy,hr,hs⟩ := ih he
      obtain ⟨z,hz,hr'⟩ := compress_some M x' x y hr h
      exact ⟨z,by rw [iter,hy];exact hz,hr',spare_step M hs hz⟩

theorem compress_ready {u v : Bits} {q : Q}
    (h : Reach (Stack.step M) (Stack.initial M u) (q,load M.input v)) :
    Reach (Stack.step (compress M)) (Stack.initial (compress M) u)
      (q,load (compress M).input v) := by
  obtain ⟨n,hn⟩ := h
  obtain ⟨⟨p,s⟩,he,hr,hs⟩ := compress_trace M u hn
  have hp : q=p := hr.1
  have h' : s=load (compress M).input v := spare_result M hr.2 hs
  exact ⟨n,by rw [hp,←h'];exact he⟩

def finish (B : Block) := seq B (seq (clear 0) (reverseTo 1 0))

theorem reset {B : Block} {u v : Bits} (h : B.Runs (load 0 u) (put (load 0 u) 1 v)) :
    (finish B).Runs (load 0 u) (load 0 v) := by
  apply h.seq
  apply (clear_run _ _).seq
  apply (reverse_run (by decide : 1≠0) _).target
  funext i
  by_cases h0 : i=0
  · subst i
    simp [load,put]
  by_cases h1 : i=1
  · subst i
    simp [load,put]
  simp [load,put,h0,h1]

theorem block_of_total {f : Bits → Bits}
    (h : Effective.Computes (Effective.inputCtx id) f) :
    ∃ B : Block, ∀ w, B.Runs (load 0 w) (load 0 (f w)) := by
  obtain ⟨B,hB⟩ := h 1 (Nat.le_refl _)
  refine ⟨finish B,fun w => reset (hB w (load 0 w) rfl ?_)⟩
  intro j hj
  simp [load,put,show j≠0 by omega]

theorem block_ready {B : Block} {u v : Bits} (h : B.Runs (load 0 u) (load 0 v)) :
    Reach (Stack.step (compress B.flow)) (Stack.initial (compress B.flow) u)
      (none,load (compress B.flow).input v) :=
  compress_ready B.flow h

end StopOctal.Transducer

