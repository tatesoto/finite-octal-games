import MovingExact
import MovingReference

/-! Theorem 2. Necessity uses *actual finite octal words* and extracts
both exact finite counts at any successful Guy–Smith search stage. No
effectivity of the compiler, or of the machine index map, is assumed. -/
namespace Moving
open StopOctal Binary Effective WordCode

structure Readout (G : Family) (P : Nat → Prop) (base : Nat) (T : Bits → Nat)
    (A : Bits → Prop) (u v : Profile) : Prop where
  ep : ∀ w, EP (SG G w) ↔ A w
  height : ∀ w, Height base (SG G w) (u w)
  size_eq : ∀ w, size (diff P (Loss (SG G w)) (T w))=v w

variable {G : Family} {P : Nat → Prop} {base : Nat} {T : Bits → Nat}
  {A : Bits → Prop} {u v : Profile}

theorem readout_needed (h : Readout G P base T A u v) (hg : Emits G)
    (hp : EP P) (ht : Scalar T) (hv : ∀ w, A w → (v w).finite) :
    Prescribable A u v := by
  obtain ⟨r,hr,he⟩ := Reference.effective hp
  obtain ⟨a,c,hc,hh⟩ := hp
  have hit : Checks (mark G r T) := mark_checked hg hr ht
  have left : Ready (fun w => estimate base (SG G w)) := estimate_ready base hg.sg
  have cj : Joint A u v := by
    refine ⟨fun w => stage (G w),fun w s => peak (estimate base (SG G w)) (s+s),
      fun w s => hits (mark G r T w) (a+s),
      fun hw hs => Ground.stage_ready (hg.use hw) hs,
      fun hw hs => peak_ready (f:=fun w => estimate base (SG G w)) left hw (hs.add hs),
      fun hw hs => Hits.ready (p:=mark G r T) hit hw ((numer _ a).add hs),
      fun w => (h.ep w).symm.trans (semitest _),?_⟩
    intro w s hs
    have hw := (h.ep w).mp ((semitest _).mpr ⟨s,hs⟩)
    have hf : (size (diff P (Loss (SG G w)) (T w))).finite :=
      (h.size_eq w).symm ▸ hv w hw
    exact ⟨(h.height w).estimate_sup.symm.trans (cert_peak base hs),
      (h.size_eq w).symm.trans (cert_count he hc hh w s hs hf)⟩
  obtain ⟨ha,hl,hd⟩ := synchronized.mp cj
  refine ⟨ha,⟨peaks (fun w => estimate base (SG G w)) left,fun w => (peak_total (f:=fun w => estimate base (SG G w)) left w).trans (h.height w).estimate_sup⟩,
    ⟨tally (mark G r T) hit,fun w => ?_⟩,hl,hd⟩
  rw [tally_total,mark_iff G he T,h.size_eq w]

namespace Line
variable {L : Line} {E : Nat → Stats} {f : Nat → Nat}

def cutoffAt (L : Line) (f : Nat → Nat) (w : Bits) :=
  L.a.T (L.s (f (rankBits w)))

theorem cutoff_ready (L : Line) (hf : Affine f) : Scalar (L.cutoffAt f) :=
  fun hw => (L.a.cutoff.compose (L.progression.compose hf)).ready hw.rank

abbrev Exact (L : Line) (f : Nat → Nat) (A : Bits → Prop) (u v : Profile) :=
  Readout (L.family f) L.reference L.a.floor (L.cutoffAt f) A u v

theorem exact_needed (h : Physical L E) (hf : Affine f) (e : L.Exact f A u v) :
    Prescribable A u v := by
  have hp : EP L.reference := ep_iff.mpr ⟨_,(h.events 0).reference.1⟩
  refine readout_needed e (L.emit hf) hp (L.cutoff_ready hf) ?_
  intro w hw
  have he := h.events (f (rankBits w))
  rw [←e.size_eq w]
  exact (he.losses.symm ▸ ((E _).stopped (he.sg.mp ((e.ep w).mpr hw))).2)

theorem exact_sufficient (h : Implements L) (e : Prescribable A u v) :
    ∃ a, L.Exact (code a) A u v := by
  obtain ⟨p,ha,hu,hv⟩ := exact_plan.mpr e
  obtain ⟨a,hp⟩ := h p
  exact ⟨a,fun w => (hp w).sg.trans (ha w),
    fun w => (hu w) ▸ (hp w).height,fun w => (hp w).losses.trans (hv w)⟩

/-- All positive affine subprogressions, indexed by an affine map on
indices; Affine.factors proves equivalence with physical positions. -/
theorem exact_classification (h : Physical L E) (hs : Universal E) :
    (∃ f, Affine f ∧ L.Exact f A u v) ↔ Prescribable A u v := by
  constructor
  · rintro ⟨f,hf,e⟩
    exact exact_needed h hf e
  · intro e
    obtain ⟨a,ha⟩ := exact_sufficient (h.implements hs) e
    exact ⟨code a,code_affine a,ha⟩

end Line
end Moving
