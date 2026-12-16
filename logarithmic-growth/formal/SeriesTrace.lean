import SeriesStrict
import MarkedOff
import MarkedPrescribe
import MarkedPatterns

namespace StopOctal.One17
open Binary WordCode Raw Effective Second Second.Universal

/-- An index in the regular family, not the heap size. It is independent
of both the simulated program and the fixed prefix. -/
def tickIndex (n : Nat) := 1024*256^n-31

theorem tickIndex_eq (n : Nat) : 32+tickIndex n=mark (n+1) := by
  have hh := Nat.pow_pos (n:=n) (by decide : 0<(256:Nat))
  unfold tickIndex mark
  rw [Nat.pow_mul,Nat.pow_succ,show (16:Nat)^2=256 by rfl]
  omega

theorem tickIndex_inj {n m : Nat} (h : tickIndex n=tickIndex m) : n=m := by
  have he := (tickIndex_eq n).symm.trans ((congrArg (32+·) h).trans (tickIndex_eq m))
  unfold mark at he
  rcases Nat.lt_trichotomy n m with hl|hl|hl
  · have := Nat.pow_lt_pow_right (by decide : 1<(16:Nat)) (show 2*(n+1)<2*(m+1) by omega)
    omega
  · exact hl
  · have := Nat.pow_lt_pow_right (by decide : 1<(16:Nat)) (show 2*(m+1)<2*(n+1) by omega)
    omega

theorem HasCode_tickIndex {t : Nat} : Marked.HasCode (32+t) ↔ ∃ n, t=tickIndex n := by
  constructor
  · rintro ⟨e,he,h⟩
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt he)
    exact ⟨n,Nat.add_left_cancel (h.trans (tickIndex_eq n).symm)⟩
  · rintro ⟨n,rfl⟩;exact ⟨n+1,Nat.succ_pos _,tickIndex_eq n⟩

def trace (u : OctalWord) (P n : Nat) := WinningProblem (rulerWord u P (tickIndex n))

def traceBits (u : OctalWord) (P : Nat) (w : Bits) := trace u P (rankBits w)

def Controlled (u : OctalWord) (M : Nat) :=
  (∃ j, M=2^j) ∧ 0<M ∧ (∀ t, Facts (parse (rulerWord u (M*C) t)) M) ∧
  ∀ t, (¬∃ n, t=tickIndex n) → WinningProblem (rulerWord u (M*C) t)

variable {q a : Nat} {H : Nat → Rules} {F : Nat → Nat} {N M I : Nat}

theorem no_head (U : Marked.Machine q a)
    (hh : ∀ e, 0<e → (U.run e e).head= -(e:Int))
    (hs : ∀ e n, n<e → U.reports e n=false) {v : Nat}
    (hv : 32≤v) (ho : ¬Marked.HasCode v) : EventuallyPeriodic (Loss (family U v)) := by
  obtain ⟨f,hf,hz⟩ := Marked.off_code U hh hs hv ho
  exact (Port.dedicated (I:=Tape.Wire q a) (R:=Marked.rule U) (f:=f)
    (v:=v) hf hv none).mpr ⟨0,fun i j _ => hz i j⟩

theorem controlled (U : Marked.Machine q a)
    (hh : ∀ e, 0<e → (U.run e e).head= -(e:Int))
    (hs : ∀ e n, n<e → U.reports e n=false) (s : Series (family U) F N M I) :
    Controlled (shoulder F N M I) M := by
  refine ⟨s.power,by have := s.half;omega,?_,?_⟩
  · intro t;rw [s.actual];exact s.facts _ (by omega)
  · intro t h
    rw [WinningProblem,s.actual]
    exact no_head U hh hs (by omega) (mt HasCode_tickIndex.mp h)

theorem trace_eq (s : Series H F N M I) (n : Nat) :
    trace (shoulder F N M I) (M*C) n ↔ EventuallyPeriodic (Loss (coded H (n+1))) := by
  rw [trace,WinningProblem,s.actual,tickIndex_eq];rfl

theorem trace_ready (u : OctalWord) (P : Nat) :
    Transducer.Computes (fun b => emit (rulerWord u P (tickIndex (rankBits b)))) := by
  have hn := (input_value (id : Bits → Bits)).rank
  exact (Transducer.equivalence _).mpr (ruler_ready u P
    (((numer _ 1024).mul ((numer _ 256).pow hn)).sub (numer _ 31)))

theorem trace_upper (u : OctalWord) (P : Nat) : Transducer.SigmaTwo (traceBits u P) :=
  (Transducer.sigma_two _).mpr (preimage upper
    ⟨_,trace_ready u P,fun _ => (on_raw _).symm⟩)

theorem details {u : OctalWord} {A : Bits → Prop} (hc : Controlled u M)
    (ha : ∀ n, trace u (M*C) n ↔ A (unrank n)) (t : Nat) :
    WinningProblem (rulerWord u (M*C) t) ↔ ∀ n, t=tickIndex n → A (unrank n) := by
  constructor
  · intro h n he;subst t;exact (ha n).mp h
  · intro h
    by_cases h' : ∃ n, t=tickIndex n
    · obtain ⟨n,rfl⟩ := h';exact (ha n).mpr (h n rfl)
    · exact hc.2.2.2 _ h'

/-- Exact spectrum theorem. For each prescribed second-level predicate
we choose a single finite word u and a power of two M. Every index t is
settled: all non-tickIndexs are periodic; tickIndex n records precisely the n-th
bit of that predicate. No uniform complexity claim for finding u. -/
theorem spectrum (A : Bits → Prop) : Transducer.SigmaTwo A ↔
    ∃ u M, Controlled u M ∧ ∀ t,
      WinningProblem (rulerWord u (M*C) t) ↔ ∀ n, t=tickIndex n → A (unrank n) := by
  constructor
  · intro h
    obtain ⟨q,a,U,hh,hs,ha⟩ := Marked.prescribe ((Transducer.sigma_two _).mp h)
    obtain ⟨F,N,M,I,s⟩ := family_series U
    have hc := controlled U hh hs s
    refine ⟨shoulder F N M I,M,hc,details hc ?_⟩
    intro n
    exact (trace_eq s n).trans ((family_quiet U (Nat.succ_pos _) (hh _ (Nat.succ_pos _))).trans (ha n))
  · rintro ⟨u,M,_,h⟩
    have he : A=traceBits u (M*C) := by
      funext w;apply propext
      unfold traceBits trace
      rw [h]
      constructor
      · intro ha n hn;rw [←tickIndex_inj hn,unrank_rank];exact ha
      · intro ha;simpa only [unrank_rank] using ha _ rfl
    rw [he];exact trace_upper u _

end StopOctal.One17
