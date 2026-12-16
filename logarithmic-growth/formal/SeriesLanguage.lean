import SeriesGrammar
import TransducerClass

namespace StopOctal.One17
open Binary WordCode Raw Effective Second

theorem preimage {A L : Bits → Prop} (hL : SigmaTwo L)
    (hf : Transducer.ReducesTo A L) : SigmaTwo A := by
  obtain ⟨T,hT⟩ := hL
  obtain ⟨f,hu,he⟩ := (Transducer.uniform_reduction A L).mp hf
  have h : Computes (inputCtx naming) (fun p => pair p.1 (num p.2)) := input_value naming
  obtain ⟨D,hD⟩ := ZipTape.preimage naming ((hu (first_pair h)).pair (second_pair h)) T
  refine ⟨D,fun w => ?_⟩
  rw [he,hT]
  have hh (k : Nat) : Accepts D (arg w k) ↔ Accepts T (arg (f w) k) := hD (w,k)
  simp only [hh]

def filterTest (u : OctalWord) (P : Nat) (b : Bits) : Bool :=
  (List.range b.length).any fun t => decide (rankBits (emit (rulerWord u P t))=rankBits b)

theorem recognizes (u : OctalWord) {P : Nat} (hp : 0<P) (b : Bits) :
    filterTest u P b=true ↔ cylinder u P b := by
  simp only [filterTest,List.any_eq_true,List.mem_range,decide_eq_true_eq]
  constructor
  · rintro ⟨t,_,he⟩;exact ⟨t,rankBits_inj he⟩
  · rintro ⟨t,rfl⟩
    refine ⟨t,?_,rfl⟩
    rw [emit_len]
    have ht := Nat.le_mul_of_pos_right t hp
    simp only [rulerWord,List.length_append,List.length_cons,List.length_nil,List.length_replicate]
    omega

variable {X : Type} {D : Context X} {b : X → Bits} {n : X → Nat}

theorem ruler_ready (u : OctalWord) (P : Nat) (hn : Number D n) :
    Computes D (fun x => emit (rulerWord u P (n x))) := by
  have hz := Marked.repeat_ready (hn.mul (numer D P))
  apply (((constant _ (emit u)).append hz).append (constant _ (emit [2]))).eq
  intro x;simp only [rulerWord,emit,List.flatMap_append]

theorem filter_ready (u : OctalWord) (P : Nat) (hb : Computes D b) :
    Boolean D (fun x => filterTest u P (b x)) := by
  have hl : Gets D (fun x => (b x).length) := Source.length_bits hb
  exact hl.range.any (fun x t => decide (rankBits (emit (rulerWord u P t))=rankBits (b x)))
    (fun e _ ht => (ruler_ready u P ht.nat).rank.equals (hb.weaken e).rank)

theorem malformed : ¬Outcome [true] := by
  rw [outcome_eq,parse_language]
  exact fun h => (by unfold aligned;decide : ¬aligned [true]) h.1

theorem restricts (u : OctalWord) {P : Nat} (hp : 0<P) :
    Transducer.ReducesTo (restricted u P) Outcome := by
  let f := fun b => if filterTest u P b then b else [true]
  apply (Transducer.reduction_iff _ _).mpr
  refine ⟨f,(filter_ready u P (input_value id)).cond (input_value id) (constant _ _),?_⟩
  intro b
  by_cases h : filterTest u P b=true
  · exact (and_iff_right ((recognizes u hp b).mp h)).trans
      (by rw [show f b=b from ite_eq_left h])
  · have hh := mt (recognizes u hp b).mpr h
    rw [show f b=[true] from ite_eq_right h]
    exact iff_of_false (fun k => hh k.1) malformed

theorem restricted_upper (u : OctalWord) {P : Nat} (hp : 0<P) :
    SigmaTwo (restricted u P) := preimage upper (restricts u hp)

end StopOctal.One17
