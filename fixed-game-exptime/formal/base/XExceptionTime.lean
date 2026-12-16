import XDPGuarded
import XDensity

/-! Count all actual exceptions through H (inclusive), not merely
syntactic records. The two-sided order estimate and the running-time
comparison are expressed by integer powers. -/
set_option autoImplicit false
namespace FixedOctal.Exceptions
open StopOctal FixedOctal Bits

def changed (e : Edits) (n : Nat) : Prop :=
  ¬(NormalPlay.losing (e.rules true true) [n] ↔
     NormalPlay.losing (e.rules false false) [n])

noncomputable def positions (e : Edits) (H : Nat) : List Nat := by
  classical
  exact (List.range (H+1)).filter (fun n => decide (changed e n))

noncomputable def count (e : Edits) (H : Nat) : Nat := (positions e H).length

theorem mem (e : Edits) (H n : Nat) :
    n∈positions e H ↔ n<H+1 ∧ changed e n := by
  simp only [positions,List.mem_filter,List.mem_range,decide_eq_true_eq]

theorem unique (e : Edits) (H : Nat) : (positions e H).Nodup :=
  List.Pairwise.filter _ List.nodup_range

theorem specs (e : Edits) (H : Nat) :
    ∀ n∈positions e H, 0≤n ∧ n<0+(H+1) ∧ changed e n := by
  intro n hn
  rw [Nat.zero_add]
  exact ⟨Nat.zero_le _, (mem e H n).mp hn⟩

variable {e : Edits} {Z J c : Nat} {O : Nat → Prop} {L : Word → Prop}
  (p : Port e Z J O) (hc : 0<c) (hb : 65*J<Block.Q c) (hz : Z<Block.Q c)
  (sel : Port.Selects c O L)

include p hc hb hz sel

theorem upper (H : Nat) :
    (count e H)^(6*c) ≤ 4^(6*c)*(H+1) :=
  interval_integer p hc hb hz sel (Nat.succ_pos H) (positions e H) (unique _ _) (specs e H)

theorem upper_at {w : Word} {m : Nat}
    (l : w.length=(canonical (21*J)).length+6*c*(m+2)) :
    count e (value w) ≤ 2^(m+4) := by
  have hl : (canonical (21*J)).length≤6*c := (Packet.octal c Z J hc hb).fits
  have a : value w+1 ≤ Block.Q c^(m+3) := by
    rw [Block.Q_pow]
    apply Nat.le_trans (value_lt w)
    apply Nat.pow_le_pow_right (by decide)
    rw [l,Block.width,show m+3=m+2+1 by omega,Nat.mul_succ (6*c) (m+2)]
    omega
  exact interval_differences p hc hb hz sel a (positions e (value w)) (unique _ _) (specs _ _)

theorem lower_at (yes : ∀ w, L (false::false::w)) {m H : Nat}
    (h : 2^(6*c*(m+5)) ≤ H+1) : 2^m ≤ count e H := by
  obtain ⟨xs,l,nd,terms⟩ := cylinder_density p hc hb hz sel yes m
  have hl : (canonical (21*J)).length≤6*c := (Packet.octal c Z J hc hb).fits
  have le : (canonical (21*J)).length+6*c*(m+4)≤6*c*(m+5) := by
    rw [show m+5=m+4+1 by omega,Nat.mul_succ (6*c) (m+4)]
    omega
  rw [←l]
  apply nd.length_le_of_subset
  intro n hn
  have t := terms n hn
  exact (mem e H n).mpr
    ⟨Nat.lt_of_lt_of_le t.1 (Nat.le_trans (Nat.pow_le_pow_right (by decide) le) h),t.2⟩

theorem lower (yes : ∀ w, L (false::false::w)) (H : Nat)
    (h : 2^(6*c*5) ≤ H+1) : H+1 < (64 * count e H)^(6*c) := by
  let s := 6*c
  have pos : 0<s := by unfold s;omega
  let d := (H+1).log2
  have big : s*5≤d := by
    apply Nat.le_of_not_gt
    intro neg
    have a := (Nat.log2_lt (Nat.succ_ne_zero H)).mp neg
    exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le a h)
  let m := d/s-5
  have div : 5≤d/s := (Nat.le_div_iff_mul_le pos).mpr (by rw [Nat.mul_comm];exact big)
  have eq : m+5=d/s := Nat.sub_add_cancel div
  have below : s*(m+5)≤d := by
    rw [eq,Nat.mul_comm]
    exact Nat.div_mul_le_self d s
  have lo : 2^m ≤ count e H :=
    lower_at p hc hb hz sel yes (Nat.le_trans
      (Nat.pow_le_pow_right (by decide) below) (Nat.log2_self_le (Nat.succ_ne_zero H)))
  have hi : d+1≤s*(m+6) := by
    rw [show m+6=m+5+1 by omega,eq]
    exact Nat.lt_mul_div_succ _ pos
  have a := Nat.lt_of_lt_of_le (Nat.lt_log2_self (n:=H+1))
    (Nat.pow_le_pow_right (by decide : 0<2) hi)
  rw [Nat.mul_comm s, Nat.pow_mul, Nat.add_comm m 6, Nat.pow_add] at a
  exact Nat.lt_of_lt_of_le a (Nat.pow_le_pow_left (Nat.mul_le_mul_left 64 lo) s)


theorem runtime {w : Word} {m b t : Nat}
    (l : w.length=(canonical (21*J)).length+6*c*(m+2))
    (lt : 2^(b*m-1)<t) :
    count e (value w)^b < 2^(4*b+1)*t := by
  have a := Nat.pow_le_pow_left (upper_at p hc hb hz sel l) b
  rw [←Nat.pow_mul, Nat.add_mul, Nat.mul_comm m b] at a
  have z := Nat.mul_lt_mul_of_pos_left lt (Nat.two_pow_pos (4*b+1))
  rw [←Nat.pow_add] at z
  exact Nat.lt_of_le_of_lt (Nat.le_trans a
    (Nat.pow_le_pow_right (by decide : 0<2) (by omega))) z

/-- A correct report is impossible both below the progression's
exponential cutoff and in time o(E(H)^b) on the very same hard inputs.
No running-time premise is placed on the compared program. -/
def Timed (e : Edits) (b c J : Nat) : Prop :=
  ∀ {α : Type} (observe : Nat → α), observe 0 ≠ observe 4 →
    ∀ (M : Binary.Program) (label : Fin M.q → α), ∃ k, ∀ m, k ≤ m →
      ∃ w, Valid w ∧ w.length=(canonical (21*J)).length+6*c*(m+2) ∧
        (game (e.rules true true) (value w) = 0 ∨ game (e.rules true true) (value w) = 4) ∧
        ∀ t, Mass.Reports M label w (observe (game (e.rules true true) (value w))) t →
          2^(b*m-1)<t ∧ count e (value w)^b < 2^(4*b+1)*t

theorem timed {b : Nat} (bound : Mass.LengthBound (e.rules true true) b c J) :
    Timed e b c J := by
  intro α observe sep M label
  obtain ⟨k,h⟩ := bound observe sep M label
  refine ⟨k,fun m hm => ?_⟩
  obtain ⟨w,v,l,g,r⟩ := h m hm
  refine ⟨w,v,l,g,fun t report => ?_⟩
  have lt : 2^(b*m-1)<t := by
    apply Nat.lt_of_not_ge
    intro le
    obtain ⟨s,hst,run⟩ := report
    exact r ⟨s,Nat.le_trans hst le,run⟩
  exact ⟨lt,runtime p hc hb hz sel l lt⟩

end FixedOctal.Exceptions

namespace FixedOctal.Universal
open StopOctal FixedOctal Bits Exceptions
open Octal.Binary.Short Octal.Binary.Short.Board Octal.Binary.Short.Board.Literal
open Octal.Binary.Short.Board.Timing Numerical

theorem checked_count {N : Nat} (C : Circuit.Design N) (o : Fin N) (c : Nat) (hc : 3≤c)
    (hb : 65*Board.outputJ (Board.Compile.widthOf N)<Block.Q c)
    (hz : Board.outputZ (Board.Compile.widthOf N)<Block.Q c)
    (b : Nat) (hpos : 0<b)
    (h : Port.Selects c (fun t => Block.threshold c≤t ∧ Circuit.run C (Block.threshold c) t o)
      (fun x=>checkedMass b x=true)) :
    let e := Board.selectedEdits C o c hc
    (∀ H, count e H^(6*c) ≤ 4^(6*c)*(H+1)) ∧
    (∀ H, 2^(6*c*5) ≤ H+1 → H+1 < (64*count e H)^(6*c)) ∧
    Timed e b c (Board.outputJ (Board.Compile.widthOf N)) := by
  have p := Board.compiledPort C o (Block.threshold c) (Block.threshold_ok hc)
  have t : 0<c := by omega
  have y : ∀ w, checkedMass b (false::false::w)=true := fun _ => rfl
  exact ⟨upper p t hb hz h,lower p t hb hz h y,
    timed p t hb hz h (checked_full C o c hc hb hz b hpos h).2⟩


theorem checked_count_exists (b : Nat) (hpos : 0<b) (q : Nat) :
    ∃ (e : Edits) (c J : Nat), 0<c ∧ q≤c ∧ 0<J ∧
      Board.CompleteGame (e.rules true true) ∧
      Mass.LengthBound (e.rules true true) b c J ∧
      (∀ H, count e H^(6*c) ≤ 4^(6*c)*(H+1)) ∧
      (∀ H, 2^(6*c*5) ≤ H+1 → H+1 < (64*count e H)^(6*c)) ∧
      Timed e b c J := by
  obtain ⟨N,C,o,sel⟩ := checked_selections b
  obtain ⟨c,t,hc,h⟩ :=
    sel (3 + 65*Board.outputJ (Board.Compile.widthOf N) + Board.outputZ (Board.Compile.widthOf N) + q)
  have r : 6*c<Block.Q c := Nat.lt_two_pow_self
  have p := Board.compiledPort C o (Block.threshold c) (Block.threshold_ok hc)
  have hb : 65*Board.outputJ (Board.Compile.widthOf N)<Block.Q c := by omega
  have hz : Board.outputZ (Board.Compile.widthOf N)<Block.Q c := by omega
  have full := checked_full C o c hc hb hz b hpos h
  exact ⟨Board.selectedEdits C o c hc,c,_,by omega,by omega,p.scale_pos,
    full.1,full.2,checked_count C o c hc hb hz b hpos h⟩

end FixedOctal.Universal
