import XDelay
import XConditional

/-! A reverse reduction for every nontrivial source language. The first
pass distinguishes the image of the block code. Off the image we test
the regular control language; on the image we decode using the delayed
one-bit sampler. These are disjoint second-pass branches. -/
set_option autoImplicit false
namespace FixedOctal.OneHead.Physical
open StopOctal Steps Listed FixedOctal Bits FiniteRead

attribute [local instance] Classical.propDecidable

def InImage (c Z J : Nat) (w : Word) : Prop := ∃ x, w=Block.encode c Z J x

def Nontrivial (L : Word → Prop) : Prop := (∃ y,L y) ∧ (∃ n,¬L n)

def Reduces (L K : Word → Prop) : Prop :=
  ∃ F : Word → Word, LogReduction F ∧ ∀ w, K (F w) ↔ L w

variable {ed : Edits} {c Z J : Nat} {S : Nat → Prop} {L : Word → Prop}

theorem win_elsewhere (P : Port ed Z J S) (hc : 0<c)
    (hj : 65*J<Block.Q c) (hz : Z<Block.Q c) (hS : Port.Selects c S L)
    {w : Word} (h : ¬InImage c Z J w) :
    Wins (ed.rules true true) w ↔ Wins (ed.rules false false) w := by
  unfold Wins
  by_cases v : Bits.Valid w
  · have a : ¬∃ x,L x ∧ canonical (value w)=Block.encode c Z J x :=
      fun ⟨x,_,e⟩ => h ⟨x,v.trans e⟩
    rw [P.exact_words hc hj hz hS]
    simp [a]
  · simp [v]

/-- A one-input-head finite-state transducer before the general compiler.
In particular no extra storage proportional to the length of a decoded word
is required, even for invalid inputs. -/
theorem reverse_stream (P : Port ed Z J S) (hc : 0<c)
    (hj : 65*J<Block.Q c) (hz : Z<Block.Q c) (hS : Port.Selects c S L)
    (non : Nontrivial L) (image : Regular (InImage c Z J))
    (control : Regular (Wins (ed.rules false false))) :
    ∃ (T : Stream.Block 1) (F : Word → Word), Stream.Prints 0 T F ∧
      (∀ x, F (Block.encode c Z J x)=x) ∧
      ∀ w, L (F w) ↔ Wins (ed.rules true true) w := by
  obtain ⟨⟨y,hy⟩,n,hn⟩ := non
  obtain ⟨D,hD⟩ := Stream.Delay.octal (Z:=Z) hc P.scale_pos hj
  obtain ⟨U,u⟩ := Stream.conditional control
    (Stream.literal_print 0 1 y) (Stream.literal_print 0 1 n)
  obtain ⟨T,t⟩ := Stream.conditional image D.pure u
  refine ⟨T,_,t,?_,?_⟩
  · intro x
    simp [show InImage c Z J (Block.encode c Z J x) from ⟨x,rfl⟩,hD]
  · intro w
    by_cases h : InImage c Z J w
    · obtain ⟨x,rfl⟩ := h
      rw [(P.reduction hc hj hz hS x).1]
      simp [show InImage c Z J (Block.encode c Z J x) from ⟨x,rfl⟩,hD]
    · rw [win_elsewhere P hc hj hz hS h]
      by_cases e : Wins (ed.rules false false) w <;> simp [h,e,hy,hn]

theorem reverse_game (P : Port ed Z J S) (hc : 0<c)
    (hj : 65*J<Block.Q c) (hz : Z<Block.Q c) (hS : Port.Selects c S L)
    (non : Nontrivial L) (image : Regular (InImage c Z J))
    (control : Regular (Wins (ed.rules false false))) :
    Reduces (Wins (ed.rules true true)) L := by
  obtain ⟨T,F,p,_,r⟩ := reverse_stream P hc hj hz hS non image control
  exact ⟨F,of_prints p,r⟩

theorem encode_stream (c Z J : Nat) :
    ∃ T : Stream.Block 1, Stream.Prints 0 T (Block.encode c Z J) := by
  let g := Block.block c J
  have p := Stream.scan_print (0 : Fin 1) (g false) (g true)
  have e : Stream.datum (g false) (g true)=g := by
    funext b; cases b <;> rfl
  rw [e] at p
  have q := Stream.seq_print
    (Stream.seq_print (Stream.seq_print (Stream.literal_print 0 1 (canonical (21*J))) p)
      (Stream.literal_print 0 1 (padded (Block.width c) J)))
      (Stream.literal_print 0 1 (padded (Block.width c) Z))
  exact ⟨_,q⟩

theorem encode_logspace (c Z J : Nat) : LogReduction (Block.encode c Z J) := by
  obtain ⟨T,h⟩ := encode_stream c Z J
  exact of_prints h

theorem mutual_game (P : Port ed Z J S) (hc : 0<c)
    (hj : 65*J<Block.Q c) (hz : Z<Block.Q c) (hS : Port.Selects c S L)
    (non : Nontrivial L) (image : Regular (InImage c Z J))
    (control : Regular (Wins (ed.rules false false))) :
    Reduces L (Wins (ed.rules true true)) ∧ Reduces (Wins (ed.rules true true)) L :=
  ⟨⟨Block.encode c Z J,encode_logspace c Z J,fun x => (P.reduction hc hj hz hS x).1⟩,
    reverse_game P hc hj hz hS non image control⟩

end FixedOctal.OneHead.Physical
