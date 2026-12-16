import Silence
import PartialRun
import SourceState

/-! The flag is a single named tape-control state. It is still a
single state after compression, finite coding, blank-start loading and
rewinding. The initial copy segment is harmless for eventual quiescence. -/
namespace StopOctal.Second
open Binary Effective Assembler Steps Listed

def single {q a : Nat} (M : Tape.Machine q a) (r : Nat) :=
  {M with report := fun j => decide (j.val=r)}

theorem run_single {q a : Nat} (M : Tape.Machine q a) (r n : Nat) :
    Tape.run (single M r) n=Tape.run M n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Tape.run,ih,Tape.run];rfl

def reports {q a : Nat} (M : Tape.Machine q a) (t : Nat) :=
  M.report (Tape.run M t).state

theorem quiet_shift {f g : Nat → Bool} (k : Nat) (h : ∀ n, f (k+n)=g n) :
    Quiet f ↔ Quiet g := by
  constructor
  · rintro ⟨N,hN⟩
    exact ⟨N,fun n hn => (h n).symm.trans (hN _ (by omega))⟩
  · rintro ⟨N,hN⟩
    refine ⟨k+N,fun n hn => ?_⟩
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (by omega : k≤n)
    exact (h j).trans (hN j (by omega))

variable {Q A : Type} [Listed Q] [DecidableEq Q] [Listed A] [DecidableEq A]

theorem named_equal (u v : Q) : (code u).val=(code v).val ↔ u=v := by
  constructor
  · intro h
    exact (decode_code u).symm.trans ((congrArg (Listed.decode (α:=Q)) (Fin.ext h)).trans (decode_code v))
  · intro h;rw [h]

theorem packed_exact (M : Single.CPU Q A) (w : Bits) (t : Nat) :
    Partial.run (Single.compile M).control.spec ((Single.compile M).input w) t =
      (iter (Single.step M) (Single.initial M w) t).map Single.pack := by
  change Partial.run (Single.machine M).table.spec _ _ = _
  rw [Partial.table_equiv,partial_iter,Single.packed_init,Single.packed_iter]

theorem pulse_exact (M : Single.CPU Q A) (w : Bits) (r : Q) (n : Nat) :
    reports (single (Source.loadedOne (Single.compile M) w) (1+(code r).val))
      (2*((Single.compile M).input w).length+n) =
      ((iter (Single.step M) (Single.initial M w) n).map
        (fun c => decide (c.pc=r))).getD false := by
  unfold reports
  rw [run_single]
  have hh := Partial.sim_run (Single.compile M).control.spec ((Single.compile M).input w) n
  rw [packed_exact] at hh
  unfold Source.loadedOne
  cases he : iter (Single.step M) (Single.initial M w) n with
  | none =>
    rw [he] at hh
    simp only [Option.map_none,Partial.Represents] at hh
    simp [single,hh,Partial.code];omega
  | some c =>
    rw [he] at hh
    simp only [Option.map_some,Partial.Represents] at hh
    rw [hh]
    apply Bool.eq_iff_iff.mpr
    simp [single,Partial.embedded,Partial.code,Single.pack,named_equal]

def sourceProgram (B : Block) := Single.compile (cpu B true)
def selected (B : Block) := 1+(code (flagged B)).val
def loadedPulse (B : Block) (w : Bits) :=
  single (Source.loadedOne (sourceProgram B) w) (selected B)

theorem pulse_quiet {B : Block} {w : Bits} {f : Nat → Bool} (h : Ready B w f) :
    Quiet (reports (loadedPulse B w)) ↔ Quiet f :=
  (quiet_shift _ (pulse_exact (cpu B true) w (flagged B))).trans (seen_iff h)

def selectFlag {X : Type} (F : Family X) (k : Nat) : Family X :=
  {F with M := fun x => single (F.M x) k}

theorem observed_flag {X : Type} {C : Context X} {F : Family X}
    (h : Observed C F) (k : Nat) : Observed C (selectFlag F k) where
  q := h.q
  a := h.a
  start := h.start
  blank := h.blank
  transition := h.transition
  report := by
    intro Y D p e i hi
    exact hi.equals (numer D k)

end StopOctal.Second
