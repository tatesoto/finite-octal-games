import XDPSelected

/-! The bounded simulator need only agree on genuine machine codes.
Ill-formed descriptions are unrestricted; the result is uniform in the
choice of total simulator and in the diagonal clock. -/
set_option autoImplicit false
namespace FixedOctal.Mass
open StopOctal Steps Listed FixedOctal Bits Standard OneHead.Physical

def Coded (U : Simulator) : Prop :=
  ∀ (M : Binary.Program) (w : Word) (n : Nat),
    U (Binary.encode M) w n = strict (Binary.encode M) w n

def Language (U : Simulator) (b : Nat) : Word → Prop :=
  fun w => lang U b w=true

theorem encode_correct {U : Simulator} (u : Coded U) (b : Nat)
    {f : Word → Bool} {C d : Nat} (D : Decider)
    (hD : ∀ w,Life D w (f w) (2^(C*(w.length+1)^d))) (w : Word) :
    lang U b (completeInput D C d w)=f w := by
  rw [completeInput,reduce_correct,u]
  exact strict_correct D w (f w) (hD w)

theorem mass_reduce {U : Simulator} (u : Coded U) (b : Nat) :
    Hard (Language U b) := by
  rintro f ⟨C,d,D,hD⟩
  refine ⟨completeInput D C d,of_prints (completeInput_stream D C d),
    fun _ _ e => OneHead.reduce_word_inj e,fun w => ⟨valid_cons _,?_⟩⟩
  exact (congrArg (·=true) (encode_correct u b D hD w)).to_iff

theorem mass_complete {U : Simulator} (u : Coded U) (b : Nat)
    (t : E (lang U b)) : SharpComplete (Language U b) :=
  ⟨⟨lang U b,t,fun _ => Iff.rfl⟩,mass_reduce u b⟩

theorem life_mono {D : Decider} {w : Word} {r : Bool} {m n : Nat}
    (h : Life D w r m) (mn : m≤n) : Life D w r n := by
  obtain ⟨t,ht,h⟩ := h
  exact ⟨t,Nat.le_trans ht mn,h⟩

theorem diagonal {U : Simulator} (u : Coded U) (b : Nat) (D : Decider) (k : Nat) :
    let x := hard (Binary.encode (accepting D)) k
    ¬Life D x (lang U b x) (2^(b*x.length)) := by
  intro x h
  have a := strict_correct D x _ h
  rw [←u] at a
  unfold x at a
  rw [hard_law] at a
  exact (Bool.eq_not_self _).mp a

theorem all_lengths {U : Simulator} (u : Coded U) (b : Nat) (D : Decider)
    (m : Nat) (hm : (record (Binary.encode (accepting D))).length+2 ≤ m) :
    ∃ x : Word, x.length=m ∧ ¬Life D x (lang U b x) (2^(b*m)) := by
  let k := m-((record (Binary.encode (accepting D))).length+2)
  let x := hard (Binary.encode (accepting D)) k
  have h : x.length=m := by unfold x k; rw [hard_len];omega
  exact ⟨x,h,by rw [←h];exact diagonal u b D k⟩

variable {ed : Edits} {c Z J : Nat} {S : Nat → Prop} {U : Simulator}
    (u : Coded U) (P : Port ed Z J S) (hc : 0<c)
    (hj : 65*J<FixedOctal.Block.Q c) (hz : Z<FixedOctal.Block.Q c)
    (b : Nat) (hS : Port.Selects c S (Language U b))
include u P hc hj hz b hS

theorem target_reduce {f : Word → Bool} (h : Standard.EXP f) :
    ∃ F : Word → Word, LogReduction F ∧ (∀ x y,F x=F y → x=y) ∧
      ∀ w, Bits.Valid (F w) ∧
       game (ed.rules true true) (value (F w)) = (if f w then 4 else 0) := by
  rcases h with ⟨C,d,D,hD⟩
  let F := fun w => FixedOctal.Block.encode c Z J (completeInput D C d w)
  have p : Stream.Prints 0
      (Stream.octalReduction (Binary.encode (accepting D)) d C c Z J) F :=
    Stream.octalReduction_print _ _ _ _ _ _
  refine ⟨F,of_prints p,?_,?_⟩
  · intro x y hxy
    exact OneHead.reduce_word_inj (FixedOctal.Block.encode_inj hc P.scale_pos hj hxy)
  · intro w
    refine ⟨FixedOctal.Block.canonical_encode P.scale_pos _,?_⟩
    apply Eq.trans (P.probe hc hj hz hS (completeInput D C d w))
    simp [Language,encode_correct u b D hD w]

theorem target_sharp :
    SharpComplete (Wins (ed.rules true true)) ∧ SharpComplete (Loses (ed.rules true true)) := by
  refine ⟨⟨DP.wins_E _,?_⟩,⟨DP.loses_E _,?_⟩⟩
  · intro f hf
    obtain ⟨F,p,i,r⟩ := target_reduce u P hc hj hz b hS hf
    refine ⟨F,p,i,fun w => ⟨(r w).1,?_⟩⟩
    rw [Wins,NormalPlay.single,(r w).2]
    cases f w <;> simp [(r w).1]
  · intro f hf
    obtain ⟨F,p,i,r⟩ := target_reduce u P hc hj hz b hS hf.compl
    refine ⟨F,p,i,fun w => ⟨(r w).1,?_⟩⟩
    rw [Loses,NormalPlay.single,(r w).2]
    cases f w <;> simp [(r w).1]

end FixedOctal.Mass

namespace FixedOctal.Board
open Octal.Binary.Short Octal.Binary.Short.Board Octal.Binary.Short.Board.Literal
open Octal.Binary.Short.Board.Timing Numerical
open StopOctal Steps Listed OneHead.Physical Standard

def SelectsMachine {N : Nat} (C : Circuit.Design N) (o : Fin N)
    (c : Nat) (U : Mass.Simulator) (b : Nat) : Prop :=
  Port.Selects c (fun t => Block.threshold c ≤ t ∧ Circuit.run C (Block.threshold c) t o)
    (Mass.Language U b)

theorem machine_full {U : Mass.Simulator} (u : Mass.Coded U)
    {N : Nat} (C : Circuit.Design N) (o : Fin N) (c : Nat) (hc : 3≤c)
    (hb : 65*outputJ (Compile.widthOf N)<Block.Q c)
    (hz : outputZ (Compile.widthOf N)<Block.Q c)
    (b : Nat) (h : SelectsMachine C o c U b) :
    CompleteGame (selectedGame C o c hc) :=
  ⟨no_other_splits C o c hc,selected_maximum C o c hc,
    Mass.target_sharp u (compiledPort C o (Block.threshold c) (Block.threshold_ok hc))
      (by omega) hb hz b h⟩

theorem from_machine {U : Mass.Simulator} (u : Mass.Coded U) {N : Nat}
    (h : ∀ m, ∃ c, m≤c ∧ ∃ C : Circuit.Design N, ∃ o b, SelectsMachine C o c U b) :
    ∃ R : Rules, CompleteGame R := by
  obtain ⟨c,k,C,o,b,h⟩ :=
    h (3 + 65*outputJ (Compile.widthOf N) + outputZ (Compile.widthOf N))
  have q : 6*c < Block.Q c := Nat.lt_two_pow_self
  exact ⟨_,machine_full u C o c (by omega) (by omega) (by omega) b h⟩

end FixedOctal.Board
