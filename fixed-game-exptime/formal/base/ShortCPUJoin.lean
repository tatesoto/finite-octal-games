import XParseCPU
import ShortSeen

/-! Compose two ordinary finite CPUs on the same tape: first read the
spread data via the moving cursor, then run the stack program on the
work track. Only the two handoff steps are added to the running time. -/
set_option autoImplicit false
namespace FixedOctal.Join
open StopOctal Steps Listed Timed

abbrev PC (Q P : Type) := Option (Sum (ParseCPU.PC Q) (Stack.Control P))

variable {Q P R : Type} [DecidableEq R]

def cell (b : Bool) : ParseCPU.A R := ⟨b,false,false,Stack.blank⟩

def label (flag : Stack.Control P→Bool) : PC Q P → Bool
  | some (.inr j) => flag j
  | _ => false

variable (M : Parse.Code Q R) (N : Stack.Program P R)

def instr (q : PC Q P) (a : ParseCPU.A R) :
    Option (PC Q P × ParseCPU.A R × Tape.Move) :=
  match q with
  | none => some (some (.inl (.inl (.scan,M.start))),⟨a.bit,true,true,Stack.mark a.work⟩,.stay)
  | some (.inl j) =>
    match (ParseCPU.cpu M N.input).instr j a with
    | none => some (some (.inr (.scan,N.start)),a,.stay)
    | some (j',a',d) => some (some (.inl j'),a',d)
  | some (.inr j) =>
    (Stack.instr N j a.work).map (fun ⟨j',a',d⟩ => (some (.inr j'),{a with work:=a'},d))

def cpu : Single.CPU (PC Q P) (ParseCPU.A R) :=
  ⟨none,cell false,cell,instr M N⟩

def parseSide (v : Single.Conf (ParseCPU.PC Q) (ParseCPU.A R)) :
    Single.Conf (PC Q P) (ParseCPU.A R) := ⟨some (.inl v.pc),v.pos,v.tape⟩

def runSide (b : Int→Bool) (p : Nat) (v : Stack.CellState P R) :
    Single.Conf (PC Q P) (ParseCPU.A R) :=
  ⟨some (.inr v.pc),v.pos,Cursor.model b v.tape (some p)⟩

theorem parse_step {x y : Single.Conf (ParseCPU.PC Q) (ParseCPU.A R)}
    (h : Single.step (ParseCPU.cpu M N.input) x=some y) :
    Single.step (cpu M N) (parseSide x)=some (parseSide y) := by
  unfold Single.step at h
  cases e : (ParseCPU.cpu M N.input).instr x.pc (x.tape x.pos) with
  | none => simp [e] at h
  | some a =>
    simp only [e,Option.map_some,Option.some.injEq] at h
    subst y
    obtain ⟨j,a,d⟩ := a
    simp only [Single.step,cpu,parseSide,instr,e,Option.map_some,Single.act]

theorem run_step (b : Int→Bool) (p : Nat) {x y : Stack.CellState P R}
    (h : Single.step (Stack.cpu N) x=some y) :
    Single.step (cpu M N) (runSide b p x)=some (runSide b p y) := by
  change (Stack.instr N x.pc (x.tape x.pos)).map (Single.act x)=some y at h
  cases e : Stack.instr N x.pc (x.tape x.pos) with
  | none => simp [e] at h
  | some a =>
    simp only [e,Option.map_some,Option.some.injEq] at h
    subst y
    obtain ⟨j,a,d⟩ := a
    simp only [Single.step,cpu,runSide,instr,Cursor.model,e,Option.map_some,Single.act]
    simpa only [Cursor.model] using congrArg (fun t => some
      (⟨some (.inr j),x.pos+Tape.delta d,t⟩ : Single.Conf (PC Q P) (ParseCPU.A R)))
      (ParseCPU.put_work b p x.tape x.pos a)

theorem run_halt (b : Int→Bool) (p : Nat) (v : Stack.CellState P R)
    (h : Single.step (Stack.cpu N) v=none) :
    Single.step (cpu M N) (runSide b p v)=none := by
  simp only [Single.step,Stack.cpu,Option.map_eq_none_iff] at h
  simp [Single.step,cpu,runSide,instr,Cursor.model,h]

theorem handoff (b : Int→Bool) (q : Q) (h : M.code q=some .halt) (p : Nat) (u : Bits.Word) :
    Single.step (cpu M N) (parseSide (ParseCPU.represent b (q,p,Stack.load N.input u)))=
    some (runSide b p (Stack.represent (Stack.initial N u))) := by
  simp [Single.step,cpu,instr,ParseCPU.cpu,parseSide,ParseCPU.instr,ParseCPU.represent,
    ParseCPU.liftWork,ParseCPU.ordinary,Stack.represent,Stack.atPos,Stack.instr,h,
    runSide,Stack.initial,Single.act,Tape.delta,put_same]

def bits (r : Nat) (z : Int) : Bool := if z<0 then false else r.testBit z.toNat

omit [DecidableEq R] in
theorem starting_tape (r : Nat) :
    let f := Absorb.ink (cell (R:=R) false) (cell true) (cell false) r
    put f 0 (⟨(f 0).bit,true,true,Stack.mark (f 0).work⟩ : ParseCPU.A R)=
    Cursor.model (bits r) (Stack.image (fun _:R => [])) (some 0) := by
  intro f
  funext z
  by_cases e : z=0
  · subst z
    cases h : r.testBit 0 <;>
      simp [f,put,Absorb.ink,bits,cell,Cursor.model,Stack.image,Stack.blank,Stack.mark,h]
  · by_cases t : z<0
    · simp [f,put,Absorb.ink,bits,cell,Cursor.model,Stack.image,e,t,Int.not_le.mpr t]
    · cases h : r.testBit z.toNat <;>
        simp [f,put,Absorb.ink,bits,cell,Cursor.model,Stack.image,Stack.blank,e,t,h,Int.le_of_not_gt t]

theorem start (r : Nat) :
    Single.step (cpu M N) ⟨(cpu M N).start,0,Absorb.ink (cell false) (cell true) (cell false) r⟩=
      some (parseSide (ParseCPU.represent (bits r) (M.start,0,fun _=>[]))) := by
  simp only [Single.step,cpu,instr,Option.map_some,Single.act,Tape.delta,Int.add_zero,
    parseSide,ParseCPU.represent,ParseCPU.liftWork,Stack.represent,Stack.atPos,starting_tape]
  rfl

theorem correct (flag : Stack.Control P→Bool) (c : Nat) (x u : Bits.Word)
    (q : Q) (h : M.code q=some .halt) (p L : Nat)
    (hr : Timed.Within (Parse.step M (Block.tape c x).testBit) (M.start,0,fun _=>[])
      (q,p,Stack.load N.input u) L)
    (T : Nat) (b : Bool)
    (e : ∃ j≤T,∃ v,iter (Single.step (Stack.cpu N))
      (Stack.represent (Stack.initial N u)) j=some v ∧
      Single.step (Stack.cpu N) v=none ∧ v.pos=0 ∧ flag v.pc=b)
    (bound : L*(2*L+5)+T+2 < Block.observation c x) :
    Absorb.decides (cpu M N) (label flag) (cell false) (cell true) (cell false) c x b := by
  let f := bits (Block.tape c x)
  have eq : (fun i:Nat=>f i)=(Block.tape c x).testBit := by
    funext i
    simp [f,bits]
  rw [←eq] at hr
  obtain ⟨n,hn,en⟩ := hr
  obtain ⟨k,hk,ek⟩ := ParseCPU.run_time M N.input f (L:=0) en
    (fun _=>Nat.le_refl 0) (Nat.le_refl 0)
  rw [Nat.zero_add] at hk
  have pk : k≤L*(2*L+5) := Nat.le_trans hk (Nat.mul_le_mul hn (by omega))
  have A := Timed.lift_iter (parseSide (P:=P)) (fun _ _=>parse_step M N) ek
  obtain ⟨j,hj,v,ev,vh,v0,vl⟩ := e
  have B := Timed.lift_iter (runSide (Q:=Q) f p) (fun _ _=>run_step M N f p) ev
  have H := handoff M N f q h p u
  refine ⟨1+k+1+j,by omega,runSide f p v,?_,run_halt M N f p v vh,v0,vl⟩
  rw [iter_add,iter,iter_add]
  simp only [iter,Option.bind_some]
  rw [start]
  simp only [Option.bind_some]
  rw [A]
  simp only [Option.bind_some]
  rw [H]
  exact B

#print axioms correct

end FixedOctal.Join

