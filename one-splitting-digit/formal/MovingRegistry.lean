import MovingDirect
import MovingUniversal

/-! A single effective interpreter for all two-output plans.

A ticket names a program, a data word, two candidate quotas, a terminal
flag and a finite acceptance witness. At stage n the interpreter checks
exactly ticket n. All malformed or unconfirmed tickets are harmless:
ignored, or simply treated as a different program. Quotas are running
maxima; a valid terminal ticket itself carries both final counts.
There are no uniform-in-program runtime or totality promises. -/
namespace Moving.Registry
open StopOctal Binary Effective
open StopOctal.Transducer (base stageNo fields decode_arg)
open StopOctal.Second.Universal (unrank unrank_ready unrank_rank rank_unrank)

abbrev pack (w : Bits) (i : Nat) := pair w (num i)
def payload (w : Bits) (l r b : Nat) := pack (pack (pack w l) r) b
def data (y : Bits) := base (base (base y))
def left (y : Bits) := stageNo (base (base y))
def right (y : Bits) := stageNo (base y)
def flag (y : Bits) := stageNo y

theorem fields_ok (w : Bits) (l r b : Nat) :
    data (payload w l r b)=w ∧ left (payload w l r b)=l ∧
      right (payload w l r b)=r ∧ flag (payload w l r b)=b := by
  simp only [payload,pack,data,left,right,flag,(decode_arg _ _).1,
    (decode_arg _ _).2,and_self]

def Stamp (P : Plan) (y : Bits) (t : Nat) :=
  left y=P.U.fn (data y) t ∧ right y=P.V.fn (data y) t ∧
    (0<flag y → P.stop (data y) t=true)

def Tickets (P : Plan) (y : Bits) := ∃ i, Stamp P y i

theorem ticket_ce (P : Plan) : Transducer.SigmaOne (Tickets P) := by
  apply checked_one.mpr
  refine ⟨fun y i => decide (left y=P.U.fn (data y) i) &&
    decide (right y=P.V.fn (data y) i) && (!(decide (0<flag y)) || P.stop (data y) i),
    ?_,fun y => ?_⟩
  · intro X C z n hz hn
    have f := fields hz
    have r := fields f.1
    have l := fields r.1
    exact ((l.2.equals (P.U.ready l.1 hn)).conj (r.2.equals (P.V.ready l.1 hn))).conj
      (f.2.positive.neg.disj (P.check l.1 hn))
  · apply exists_congr
    intro i
    by_cases e : 0<flag y
    · simp [Stamp,e,and_assoc]
    · simp [Stamp,e]

/-- Uniform bounded interpreter: every valid program has one binary
name, correctly recognized simultaneously on all candidate payloads. -/
theorem master : ∃ check : Test, Checks check ∧ ∀ P : Plan, ∃ a : Nat,
    ∀ y, (∃ t, check (pair (unrank a) y) t=true) ↔ Tickets P y := by
  obtain ⟨U,hU⟩ := Degrees.interpreter
  have hs : Transducer.SigmaOne (Accepts U) :=
    (Transducer.sigma_one _).mpr ⟨U,fun _ => Iff.rfl⟩
  obtain ⟨check,hc,he⟩ := checked_one.mp hs
  refine ⟨check,hc,fun P => ?_⟩
  obtain ⟨M,hM⟩ := (Transducer.sigma_one _).mp (ticket_ce P)
  refine ⟨rankBits (Source.name M),fun y => ?_⟩
  rw [unrank_rank,←he,hU,hM]

def contents (n : Nat) := base (base (unrank n))
def program (n : Nat) := stageNo (base (unrank n))
def witness (n : Nat) := stageNo (unrank n)

theorem encode (a : Nat) (y : Bits) (t : Nat) :
    ∃ n, program n=a ∧ contents n=y ∧ witness n=t := by
  exact ⟨rankBits (pack (pack y a) t),by
    simp only [pack,program,contents,witness,unrank_rank,(decode_arg _ _).1,
      (decode_arg _ _).2,and_self]⟩

def grant (check : Test) (z : Bits) (n : Nat) :=
  decide (rankBits z=code (program n) (rankBits (data (contents n)))) &&
    check (pair (unrank (program n)) (contents n)) (witness n)

theorem credit {check : Test} (h : Checks check) : Checks (grant check) := by
  intro X C z n hz hn
  have t := fields (unrank_ready hn)
  have p := fields t.1
  have i := (fields (fields (fields p.1).1).1).1
  have e := (((numer C 2).pow p.2).mul (((numer C 2).mul i.rank).inc)).pred
  exact (hz.rank.equals e).conj (h ((unrank_ready p.2).pair p.1) t.2)

def Read (proj : Bits → Nat) :=
  ∀ {X : Type} {C : Context X} {z : X → Bits}, Computes C z →
    Number C (fun x => proj (z x))

theorem ready_l : Read left := fun h => (fields (fields (fields h).1).1).2
theorem ready_r : Read right := fun h => (fields (fields h).1).2

def request (check : Test) (proj : Bits → Nat) (z : Bits) (n : Nat) :=
  if grant check z n then proj (contents n) else 0

theorem request_ready {check : Test} {proj : Bits → Nat} (h : Checks check)
    (hr : Read proj) : Ready (request check proj) :=
  fun hz hn => Ground.select_nat (credit h hz hn)
    (hr (fields (fields (unrank_ready hn)).1).1) (numer _ 0)

def kill (check : Test) (z : Bits) (n : Nat) :=
  decide (0<n) && grant check z (n-1) && decide (0<flag (contents (n-1)))

theorem kill_ready {check : Test} (h : Checks check) : Checks (kill check) :=
  fun hz hn => (hn.positive.conj (credit h hz hn.pred)).conj
    (fields (fields (fields (unrank_ready hn.pred)).1).1).2.positive

def registry (check : Test) (hc : Checks check) : Plan :=
  ⟨kill check,kill_ready hc,peaks (request check left) (request_ready hc ready_l),
    peaks (request check right) (request_ready hc ready_r)⟩

end Moving.Registry
