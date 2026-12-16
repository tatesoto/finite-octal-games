import ShortSolo
import XMargin

set_option autoImplicit false

/-! Equivalence of the finite one-tape and deterministic multitape
definitions of E and EXP. A separate pointwise lemma preserves
length-by-length exponential lower bounds for individual inputs. -/
namespace FixedOctal.Multi
open StopOctal Steps Tape Bits

section Reverse
variable (D : Standard.Decider)

def one : Machine where
  q := D.machine.q
  a := D.machine.a
  k := 1
  start := D.machine.control.spec.start
  blank := D.machine.control.spec.blank
  letter b := if b then D.machine.high else D.machine.low
  input := 0
  transition q r := (D.machine.control.spec.transition q (r 0)).map fun u =>
    (u.state,fun _ => u.write,fun _ => u.move)
  report := D.label

def reflect (x : Config D.machine.q D.machine.a) : (one D).Config :=
  ⟨x.state,fun _ => x.head,fun _ => x.tape⟩

theorem reflect_init (w : Word) :
    (one D).startAt w=reflect D (Partial.initial D.machine.control.spec (D.machine.input w)) := by
  unfold Machine.startAt reflect Partial.initial
  congr 1
  funext i z
  have e : i=(one D).input := Subsingleton.elim (α:=Fin 1) i _
  simp only [Partial.loaded,Binary.input_length]
  by_cases p : 0≤z
  · by_cases h : z<(w.length:Int)
    · simp [p,h,e,Binary.Program.input];rfl
    · simp [p,h,e];rfl
  · simp [p];rfl

theorem reflect_move (x : Config D.machine.q D.machine.a) :
    (one D).step (reflect D x) =
      (Partial.tick D.machine.control.spec x).map (reflect D) := by
  let g := fun u : Action D.machine.q D.machine.a =>
    (u.state,fun _ : Fin 1 => u.write,fun _ : Fin 1 => u.move)
  change ((Partial.instruction D.machine.control.spec x).map g).map _ =
    ((Partial.instruction D.machine.control.spec x).map (Partial.execute x)).map _
  cases Partial.instruction D.machine.control.spec x <;> rfl

theorem reflect_iter (w : Word) (t : Nat) :
    iter (one D).step ((one D).startAt w) t =
      (Partial.run D.machine.control.spec (D.machine.input w) t).map (reflect D) := by
  induction t with
  | zero => exact congrArg some (reflect_init D w)
  | succ t ih =>
    rw [iter,ih,Partial.run]
    cases Partial.run D.machine.control.spec (D.machine.input w) t
    · rfl
    · exact reflect_move _ _

theorem one_life {w : Word} {b : Bool} {n : Nat} (h : Standard.Life D w b n) :
    (one D).Life w b n := by
  obtain ⟨t,e,c,r,h,d⟩ := h
  refine ⟨t,e,reflect D c,by rw [reflect_iter,r];rfl,?_,d⟩
  let g := fun u : Action D.machine.q D.machine.a =>
    (u.state,fun _ : Fin 1 => u.write,fun _ : Fin 1 => u.move)
  change (Partial.instruction D.machine.control.spec c).map g=none
  rw [h];rfl
end Reverse

variable {f : Word → Bool} {T : Nat → Nat}

theorem from_standard (h : Standard.ATime f T) : ATime f T := by
  obtain ⟨D,r⟩ := h
  exact ⟨one D,fun w => one_life D (r w)⟩

theorem overhead {m t x : Nat} (h : m≤2^x) (k : t≤2^x) : slow m t≤2^(x+x+3) := by
  have p : 1≤2^x := Nat.one_le_two_pow
  have q := Nat.mul_le_mul k (show 2*max 1 m+t+2≤5*2^x by omega)
  have s := Nat.mul_le_mul p p
  rw [show 2^x*(5*2^x)=5*(2^x*2^x) by ac_rfl] at q
  unfold slow
  rw [Nat.pow_add,Nat.pow_add 2 x x]
  omega

theorem ceiling {m n : Nat} (C : Nat) (hn : m+1≤n) :
    slow m (2^(C*n)) ≤ 2^((C+C+5)*n) := by
  have h : m≤2^((C+1)*n) := by
    refine Nat.le_trans (Nat.le_of_lt (Nat.lt_two_pow_self (n:=m))) ?_
    apply Nat.pow_le_pow_right (by decide)
    rw [Nat.add_mul,Nat.one_mul];omega
  have v := overhead h (Nat.pow_le_pow_right (by decide : 0<2)
    (Nat.mul_le_mul_right n (Nat.le_succ C)))
  refine Nat.le_trans v (Nat.pow_le_pow_right (by decide) ?_)
  simp only [Nat.add_mul,Nat.one_mul]
  omega

theorem e_iff : E f ↔ Standard.E f := by
  constructor
  · rintro ⟨C,M,h⟩
    refine ⟨C+C+5,M.single,fun w => ?_⟩
    obtain ⟨t,ht,s⟩ := M.single_life (h w)
    exact ⟨t,Nat.le_trans ht (ceiling C (Nat.le_refl _)),s⟩
  · rintro ⟨C,h⟩
    exact ⟨C,from_standard h⟩

theorem exp_iff : EXP f ↔ Standard.EXP f := by
  constructor
  · rintro ⟨C,d,M,h⟩
    refine ⟨C+C+5,d+1,M.single,fun w => ?_⟩
    obtain ⟨t,ht,s⟩ := M.single_life (h w)
    have a := Nat.pow_le_pow_right (by omega : 0<w.length+1) (Nat.le_succ d)
    have b := Nat.pow_le_pow_right (by decide : 0<2) (Nat.mul_le_mul_left C a)
    exact ⟨t,Nat.le_trans ht (Nat.le_trans (slow_mono _ b)
      (ceiling C (Nat.le_self_pow (by omega : d+1≠0) _))),s⟩
  · rintro ⟨C,d,h⟩
    exact ⟨C,d,from_standard h⟩

theorem progression_slow {b c m n a : Nat} (hb : 0<b) (hc : 0<c)
    (h : n=a+6*c*(m+2)) (hm : 2*(a+54*c)+4≤m) :
    slow n (2^((b*m-4)/2))≤2^(b*m-1) ∧ n/(24*c)≤(b*m-4)/2 := by
  let q := (b*m-4)/2
  have r : m≤b*m := by simpa using Nat.mul_le_mul_right m hb
  have qp : 4≤q := by dsimp [q];omega
  have ql : a+54*c≤q := by dsimp [q];omega
  have mm : m+2≤2*q+7 := by dsimp [q];omega
  have l := Nat.mul_le_mul_left (6*c) mm
  rw [Nat.mul_add _ (2*q),show 6*c*(2*q)=12*c*q by rw [Nat.mul_comm 2 q];grind only] at l
  have K := Nat.le_mul_of_pos_right a (show 0<q by omega)
  have J := Nat.le_mul_of_pos_right c (show 0<q by omega)
  have g := Nat.mul_le_mul_right q ql
  rw [Nat.add_mul,Nat.mul_assoc 54] at g
  rw [Nat.mul_assoc 12] at l
  have y : n≤q*q := by omega
  have z := overhead (Nat.le_trans y (ClockMargin.sq _ qp)) (Nat.le_refl (2^q))
  have o := Nat.le_mul_of_pos_left q hc
  have B : n≤q*(24*c) := by
    rw [show q*(24*c)=24*(c*q) by ac_rfl]
    have k := Nat.mul_le_mul_left c qp
    omega
  constructor
  · exact Nat.le_trans z (Nat.pow_le_pow_right (by decide) (by dsimp [q];omega))
  · exact Nat.le_trans (Nat.div_le_div_right B) (by rw [Nat.mul_div_cancel q (by omega : 0<24*c)];exact Nat.le_refl _)

#print axioms progression_slow
#print axioms e_iff
#print axioms exp_iff
end FixedOctal.Multi

