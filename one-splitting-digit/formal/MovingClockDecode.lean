import MovingGuarded
import MovingClock

/-! The actual delayed-NOR clock equations -> a latched byte stream ->
a finite prefix recovering F -> the exact program and input. -/
namespace Moving.Clock
open Moving.Early Moving.Reset

def widths (a : Parameters) (s : Nat) := 8*(s+a.beta)
def copies (a : Parameters) := 8*(50*a.M+1)/51
def pad (a : Parameters) := 27*a.beta+1
def Fits (a : Parameters) (s : Nat) := 10*(copies a*pad a)<widths a s

theorem fits_late (a : Parameters) (u : Nat) :
    ∃ f : Nat → Nat, Affine f ∧ ∀ e, u≤f e ∧ Fits a (f e) := by
  let h := 10*(copies a*pad a)+u+1
  refine ⟨fun e => h+e,⟨h,1,by decide,fun e => by simp⟩,fun e => ?_⟩
  dsimp only [Fits,widths,h]
  omega

theorem powers {a : Parameters} {r : Nat} (h : a.M=256^(r+1)) :
    256≤a.M ∧ a.M%256=0 ∧ copies a*51=8*(50*a.M+1) := by
  have e (n : Nat) : (256:Nat)^n%51=1 := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Nat.pow_succ];omega
  have h1 := e (r+1)
  have h2 := Nat.pow_pos (n:=r) (show 0<(256:Nat) by decide)
  rw [Nat.pow_succ] at h1 h
  unfold copies
  omega

theorem width_mul (a : Parameters) (s : Nat) : a.F s=a.M*widths a s := by
  rw [Parameters.F,widths,Nat.mul_comm 8 a.M,Nat.mul_assoc]

theorem aligned {a : Parameters} {s r : Nat}
    (h : a.M=256^(r+1)) (hb : 1<a.beta) (hf : Fits a s) :
    Align s a.beta (27*s) (widths a s) (pad a) (copies a) (a.W s) :=
  align rfl rfl rfl hb (powers h).2.2 (powers h).1 (width_mul a s) rfl hf

def source (a : Parameters) (s : Nat) :=
  taps (27*s) (widths a s) (pad a) (copies a) (a.W s) a.M

theorem source_iff {a : Parameters} {s r : Nat}
    (h : a.M=256^(r+1)) (hb : 1<a.beta) (hf : Fits a s) (b : Nat → Nat) :
    latch (source a s) b ↔ Input.IsLatch (a.F s) b := by
  obtain ⟨hp,hm,hk⟩ := powers h
  rw [source,width_mul]
  exact latch_iff (aligned h hb hf) hk hp hm (by rw [Parameters.W,width_mul]) b

theorem decode_unique {L : Line} {r m x : Nat}
    (h : L.a.M=256^(r+1)) (hb : 1<L.a.beta)
    (hf : Fits L.a (L.s (code m x))) :
    (∃ b, latch (source L.a (L.s (code m x))) b) ∧
    ∀ b, latch (source L.a (L.s (code m x))) b →
      (∃ k, Input.decode? L b k=some (m,x)) ∧
      ∀ k p, Input.decode? L b k=some p → p=(m,x) := by
  let s := L.s (code m x)
  have hd : L.a.F s%256=0 := by
    rw [width_mul,Nat.mul_mod,(powers h).2.1,Nat.zero_mul,Nat.zero_mod]
  exact ⟨⟨_,(source_iff h hb hf _).mpr (Input.exact_latch (L.a.frame _).1 hd)⟩,
    fun _ he => Input.decode_exact hd ((source_iff h hb hf _).mp he)⟩

end Moving.Clock
