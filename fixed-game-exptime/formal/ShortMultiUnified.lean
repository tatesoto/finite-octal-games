import ShortMultiGame
import ShortUnified
import XExceptionTime
import XLinearHard

/-! The very same literal family over the multitape model. At a guarded
specialization the two complete problems, an affine-length reduction and
the hard inputs with the exception-count bound refer to the same edits. -/
set_option autoImplicit false

namespace FixedOctal.Multi
open StopOctal Bits OneHead.Physical Board Steps Listed

def Linear (L : Word → Prop) : Prop :=
  ∀ f : Word → Bool, E f → ∃ (F : Word → Word) (A B : Nat),
    0<B ∧ LogReduction F ∧ (∀ x y,F x=F y → x=y) ∧
    ∀ w, Valid (F w) ∧ (L (F w) ↔ f w=true) ∧ (F w).length=A+B*w.length

variable {e : Edits} {Z J c k : Nat} {ctrl : Nat → Prop} {f : Word → Bool}

theorem affine {b : Nat} (hc : 0<c)
    (cd : CodedLanguage c Z J ctrl e (Universal.checkedMass b)) (h : E f) :
    ∃ (F : Word → Word) (A B : Nat), 0<B ∧ LogReduction F ∧ (∀ x y,F x=F y → x=y) ∧
      ∀ w, Valid (F w) ∧
       game (e.rules true true) (value (F w)) = (if f w then 4 else 0) ∧
       (F w).length=A+B*w.length := by
  rcases e_iff.mp h with ⟨C,D,hD⟩
  let name := Binary.encode (Standard.accepting D)
  let F := fun w => Block.encode c Z J (Standard.completeInput D C 1 w)
  let A := (canonical (21*J)).length+Block.width c*(6+2*name.length+C)
  let B := Block.width c*(2+C)
  have p : Stream.Prints 0 (Stream.octalReduction name 1 C c Z J) F :=
    Stream.octalReduction_print _ _ _ _ _ _
  refine ⟨F,A,B,Nat.mul_pos (by unfold Block.width;omega) (by omega),of_prints p,?_,?_⟩
  · intro x y hxy
    exact OneHead.reduce_word_inj (cd.injective _ _ hxy)
  · intro w
    refine ⟨cd.canonical _,?_,?_⟩
    · apply Eq.trans (cd.probe (Standard.completeInput D C 1 w))
      rw [Universal.checked_completeInput (C:=C) (d:=1) D (fun w => by simpa using hD w) b w]
    · unfold F A B Standard.completeInput
      rw [Block.length_encode,Mass.reduce_len,Nat.pow_one]
      change (canonical (21*J)).length+
        Block.width c*(4+2*name.length+2*w.length+C*(w.length+1)+2)=_
      rw [show 4+2*name.length+2*w.length+C*(w.length+1)+2 =
          (6+2*name.length+C)+(2+C)*w.length by
        rw [Nat.mul_add,Nat.mul_one,Nat.add_mul]
        omega]
      rw [Nat.mul_add,Nat.mul_assoc,Nat.add_assoc,Nat.add_assoc]

theorem linear {b : Nat} (hc : 0<c)
    (cd : CodedLanguage c Z J ctrl e (Universal.checkedMass b)) :
    Linear (Wins (e.rules true true)) ∧ Linear (Loses (e.rules true true)) := by
  constructor
  · intro f ef
    obtain ⟨F,A,B,s,p,i,r⟩ := affine hc cd ef
    refine ⟨F,A,B,s,p,i,fun w => ⟨(r w).1,?_,(r w).2.2⟩⟩
    rw [Wins,NormalPlay.single,(r w).2.1]
    cases f w <;> simp [(r w).1]
  · intro f ef
    obtain ⟨F,A,B,s,p,i,r⟩ := affine hc cd (e_iff.mpr (Mass.E_compl (e_iff.mp ef)))
    refine ⟨F,A,B,s,p,i,fun w => ⟨(r w).1,?_,(r w).2.2⟩⟩
    rw [Loses,NormalPlay.single,(r w).2.1]
    cases f w <;> simp [(r w).1]

theorem count_at (hc : 0<c) (cd : CodedLanguage c Z J ctrl e f)
    (back : ∀ n, NormalPlay.losing (e.rules false false) [n] ↔ ctrl n)
    {w : Word} {m : Nat}
    (l : w.length=(canonical (21*J)).length+6*c*(m+2)) :
    Exceptions.count e (value w) ≤ 2^(m+5) := by
  have hl : (canonical (21*J)).length≤6*c := (Packet.octal c Z J hc cd.room.1).fits
  have a : value w+1 ≤ 2^(6*c*(m+3)) := by
    apply Nat.le_trans (value_lt w)
    apply Nat.pow_le_pow_right (by decide)
    rw [l,show m+3=m+2+1 by omega,Nat.mul_succ (6*c) (m+2)]
    omega
  have y := cd.local_bound 0 _ (Nat.succ_pos _) _ (Exceptions.unique e (value w))
    (fun n hn => by
      obtain ⟨j,k,r⟩ := Exceptions.specs _ _ _ hn
      exact ⟨j,k,fun e0 => r (e0.trans (back n).symm)⟩)
  apply (Nat.pow_le_pow_iff_left (by omega : 6*c≠0)).mp
  refine Nat.le_trans y (Nat.le_trans (Nat.mul_le_mul_left (4^(6*c)) a) ?_)
  rw [show 4=2^2 by decide,← Nat.pow_mul,←Nat.pow_add,← Nat.pow_mul]
  rw [Nat.mul_comm (m+5),Nat.mul_add (6*c) m,Nat.mul_add (6*c) m]
  apply Nat.pow_le_pow_right (by decide)
  omega

def Timed (e : Edits) (k c J : Nat) : Prop :=
  ∀ {α : Type} (observe : Nat → α), observe 0 ≠ observe 4 →
    ∀ (M : Machine) (label : M.State → α), ∃ r, ∀ m, r ≤ m →
      ∃ w, Valid w ∧ w.length=(canonical (21*J)).length+6*c*(m+2) ∧
        (game (e.rules true true) (value w) = 0 ∨ game (e.rules true true) (value w) = 4) ∧
        ∀ t, M.Reports label w (observe (game (e.rules true true) (value w))) t →
          2^(w.length/(24*c))<t ∧ 2^(k*m-2)<t ∧
          Exceptions.count e (value w)^k < 2^(5*k+2)*t

theorem timed (hk : 0<k) (hc : 0<c) (cd : CodedLanguage c Z J ctrl e f)
    (back : ∀ n, NormalPlay.losing (e.rules false false) [n] ↔ ctrl n)
    (h : Mass.LengthBound (e.rules true true) (2*k) c J) : Timed e k c J := by
  intro α observe distinct M label
  obtain ⟨r,p⟩ := h observe distinct M.single.machine (M.liftOutput label (observe 0))
  refine ⟨max r (2*((canonical (21*J)).length+54*c)+4),fun m hm => ?_⟩
  obtain ⟨w,v,l,g,n⟩ := p m (by omega)
  have q := progression_slow (by omega : 0<2*k) hc l (by omega)
  rw [Nat.mul_assoc 2 k m,show (2*(k*m)-4)/2=k*m-2 by omega] at q
  refine ⟨w,v,l,g,fun t y => ?_⟩
  obtain ⟨i,j,o⟩ := M.single_report (observe 0) y
  have u : 2^(k*m-2)<t := by
    apply Nat.lt_of_not_ge
    intro a
    exact n ⟨i,Nat.le_trans j (Nat.le_trans (slow_mono _ a) (by rw [Nat.mul_assoc 2 k m];exact q.1)),o⟩
  refine ⟨Nat.lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) q.2) u,u,?_⟩
  apply Nat.lt_of_le_of_lt (Nat.pow_le_pow_left (count_at hc cd back l) k)
  apply Nat.lt_of_le_of_lt _ (Nat.mul_lt_mul_of_pos_left u (Nat.two_pow_pos _))
  rw [←Nat.pow_mul,←Nat.pow_add,Nat.add_mul,Nat.mul_comm m k]
  apply Nat.pow_le_pow_right (by decide)
  omega

theorem unified :
    ∃ F : ExactFamily,
      (∀ g,E g → ∀ lower,∃ c,lower≤c ∧ ∃ hc:3≤c,
        CodedLanguage c F.Z F.J F.ctrl (F.edits (Block.threshold c) (Block.threshold_ok hc)) g) ∧
      ∀ k q : Nat,0<k → ∃ c,q≤c ∧ ∃ hc:3≤c,
        let E₀ := F.edits (Block.threshold c) (Block.threshold_ok hc)
        let R := E₀.rules true true
        CodedLanguage c F.Z F.J F.ctrl E₀ (Universal.checkedMass (2*k)) ∧
        Sharp (Wins R) ∧ Sharp (Loses R) ∧
        Linear (Wins R) ∧ Linear (Loses R) ∧
        Timed E₀ k c F.J ∧
        ∃ G : CertifiedGame q,G.game=R ∧ G.control=E₀.rules true false := by
  obtain ⟨F,S⟩ := Board.unified
  refine ⟨F,fun g eg => F.universal g (e_iff.mp eg),?_⟩
  intro k q hk
  obtain ⟨c,x,hc,cd,h,bound,G⟩ := S (2*k) q (by omega)
  have pc : 0<c := by omega
  have r := linear pc cd
  exact ⟨c,x,hc,cd,sharp_iff.mpr h.2.2.1,sharp_iff.mpr h.2.2.2,r.1,r.2,
    timed hk pc cd (fun n=>((F.all_clocks _ _).controls n).2.2) bound,G⟩

#print axioms unified
end FixedOctal.Multi

