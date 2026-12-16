import XPolyOps
import ShortParse

set_option autoImplicit false
namespace FixedOctal.StackOrigin
open StopOctal Listed Steps Stack Tape Effective Assembler Cost Timed
open FixedOctal Bits Standard

abbrev Raw (B : Block) := Cost.finishProgram B 1
abbrev R (B : Block) := Stack.Reg (Raw B)
abbrev N (B : Block) := Stack.compress (Raw B)
abbrev cpu (B : Block) := Stack.cpu (N B)


/-- Two scratch registers used only by input parsing. Their contents
are cleared before the simulation, regardless of which later arithmetic
commands happen to name them. -/
theorem regs_three (B : Block) : 3≤(Stack.used (Raw B)).length := by
  have h : 3≤(Listed.all (α:=ExitState B)).length+1 := by
    change 3≤(none::(Listed.all (α := Sum B.Label (Option Bool))).map some).length+1
    simp only [List.length_cons,List.length_map]
    have g : 0<(Listed.all (α := Sum B.Label (Option Bool))).length :=
      List.length_pos_of_mem (Listed.mem (Sum.inr none))
    omega
  simpa [Stack.used] using h

def regs (B : Block) : Parse.Registers (R B) where
  width := (N B).input
  mirror := ⟨1,by have h := regs_three B; omega⟩
  temp := ⟨2,by have h := regs_three B; omega⟩
  wm := by
    intro e
    have a := congrArg Fin.val e
    simp [N,Stack.compress,Stack.register,Stack.used] at a
  wt := by
    intro e
    have a := congrArg Fin.val e
    simp [N,Stack.compress,Stack.register,Stack.used] at a
  mt := by intro e; have a := congrArg Fin.val e; change (1:Nat)=2 at a; omega

def inp (B : Block) (x : Word) : Single.Conf (Stack.Control (ExitState B)) (Stack.Cell (R B)) :=
  Stack.represent (Stack.initial (N B) x)

def label (B : Block) (pc : Stack.Control (ExitState B)) : Bool :=
  Cost.resultFlag pc.2

theorem extracted {B : Block} {b : Bool} {u : Memory} {x : Word} {T : Nat}
    (h : Within (Stack.step (Raw B)) (Stack.initial (Raw B) x)
      (Cost.boolFinish B 1 b u) T) :
    ∃ t≤T*(2*(x.length+T)+2),∃ c,
      iter (Single.step (cpu B)) (inp B x) t=some c ∧
      Single.step (cpu B) c=none ∧ c.pos=0 ∧ label B c.pc=b := by
  obtain ⟨t,ht,e⟩ := h
  obtain ⟨v,ev,rv⟩ := Cost.compress_iter (Raw B) e (rel_initial (Raw B) x)
  have init : ∀ r,((Stack.initial (N B) x).2 r).length≤x.length := by
    intro r
    by_cases h : r=(N B).input <;> simp [Stack.initial,Stack.load,put,h]
  obtain ⟨j,jh,je⟩ := Timed.run_time (N B) ev init
  have bound : t*(2*(x.length+t)+2)≤T*(2*(x.length+T)+2) :=
    Nat.mul_le_mul ht (by omega)
  refine ⟨j,Nat.le_trans jh bound,Stack.represent v,je,?_,rfl,?_⟩
  · exact Stack.macro_halt (N B) v (compress_none (Raw B) _ _ rv rfl)
  · change Cost.resultFlag v.1=b
    rw [←rv.1]
    cases b <;> rfl

theorem growth_exponential {X : Type} {m : X → Nat} {T : X → Nat}
    (h : Growth (fun x => 2^(m x+1)) T) :
    ∃ d,∀ x,T x≤2^(d*(m x+1)) := by
  obtain ⟨A,d,h⟩ := h
  let a := (A+1).log2+1
  refine ⟨a+2*d,fun x => ?_⟩
  let n := m x+1
  have nn : 1≤n := by dsimp [n];omega
  have hp : A≤2^a := Nat.le_trans (Nat.le_succ _) <| Nat.le_of_lt <|
    (Nat.log2_lt (by omega)).mp (show (A+1).log2<a by dsimp [a];omega)
  have hA := Nat.le_trans hp (Nat.pow_le_pow_right (by decide : 0<(2:Nat))
    (show a≤a*n by simpa using Nat.mul_le_mul_left a nn))
  have s2 : 2^n+1≤2^(2*n) := by
    have h := Nat.pow_le_pow_right (show 0<(2:Nat) by decide) (show n+1≤2*n by omega)
    rw [Nat.pow_succ] at h
    have pos := Nat.pow_pos (n:=n) (show 0<(2:Nat) by decide)
    omega
  change T x≤2^((a+2*d)*n)
  rw [Nat.add_mul,Nat.pow_add]
  apply Nat.le_trans (h x)
  exact Nat.mul_le_mul hA (by
    rw [show 2*d*n=2*n*d by ac_rfl,Nat.pow_mul]
    exact Nat.pow_le_pow_left s2 _)

theorem bounded {f : Word → Bool}
    (h : PolyB (inputCtx (id : Word → Word)) (fun x => 2^(x.length+1)) f) :
    ∃ (B : Block) (d : Nat), ∀ x, ∃ t≤2^(d*(x.length+1)), ∃ c,
      iter (Single.step (cpu B)) (inp B x) t=some c ∧
      Single.step (cpu B) c=none ∧ c.pos=0 ∧ label B c.pc=f x := by
  obtain ⟨_,T,hT,hG⟩ := h
  obtain ⟨B,hB⟩ := hT 1 (by decide)
  have G (x : Word) : x.length≤2^(x.length+1) :=
    Nat.le_trans (Nat.le_succ _) (Nat.le_of_lt (Nat.lt_two_pow_self (n:=x.length+1)))
  have H : Growth (fun x : Word => 2^(x.length+1))
      (fun x => (T x+1)*(2*(x.length+(T x+1))+2)) :=
    (hG.addC 1).mul ((((Growth.base _).bound G).add (hG.addC 1)).mulC 2 |>.addC 2)
  obtain ⟨d,hd⟩ := growth_exponential H
  refine ⟨B,d,fun x => ?_⟩
  let s := load (R:=Nat) 0 x
  have hx : (inputCtx (id : Word → Word)).holds x s := by simp [inputCtx,s,load,put]
  have hz : Fresh s 1 := by
    intro j hj
    simp [s,load,show j≠0 by omega]
  let u := put s 1 (Effective.bit (f x))
  obtain ⟨t,ht,c,e,halt,at0,lab⟩ := extracted (Cost.result_run (hB x s hx hz) (set_here _ _ _) rfl)
  exact ⟨t,Nat.le_trans ht (hd x),c,e,halt,at0,lab⟩

/-- The same actual finite-stack CPU is extracted for arbitrary scale,
not just an exponential of raw input length. -/
theorem origin_of_poly {f : Word → Bool} {scale : Word → Nat}
    (h : PolyB (inputCtx (id : Word → Word)) scale f)
    (hw : Growth scale (fun x : Word => x.length)) :
    ∃ (B : Block) (T : Word → Nat),Growth scale T ∧ ∀ x, ∃ t≤T x, ∃ c,
      iter (Single.step (cpu B)) (inp B x) t=some c ∧
      Single.step (cpu B) c=none ∧ c.pos=0 ∧ label B c.pc=f x := by
  obtain ⟨_,T,hT,hG⟩ := h
  obtain ⟨B,hB⟩ := hT 1 (by decide)
  let U : Word → Nat := fun x => (T x+1)*(2*(x.length+(T x+1))+2)
  have H : Growth scale U := (hG.addC 1).mul (((hw.add (hG.addC 1)).mulC 2).addC 2)
  refine ⟨B,U,H,fun x => ?_⟩
  let s := load (R:=Nat) 0 x
  have hx : (inputCtx (id : Word → Word)).holds x s := by simp [inputCtx,s,load,put]
  have hz : Fresh s 1 := by
    intro j hj
    simp [s,load,show j≠0 by omega]
  let u := put s 1 (Effective.bit (f x))
  exact extracted (Cost.result_run (hB x s hx hz) (set_here _ _ _) rfl)

end FixedOctal.StackOrigin

