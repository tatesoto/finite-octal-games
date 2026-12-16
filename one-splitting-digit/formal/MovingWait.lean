import MovingFair

/-! The exact solver needs no terminal payout.  Always pay at most one
unit towards each *raw* approximation.  After seeing the joint
certificate, just wait for both payments to match it.  Lower integer
approximations to finite targets necessarily attain them. -/
namespace Moving.Serial
open StopOctal Binary Effective

namespace Wait

variable {w : Bits} {k i j : Nat} {u v : Profile} {A : Bits → Prop}

theorem quota {f : Counter} (h : f.total w=Count.of k) (i : Nat) : f.fn w i≤k := by
  have hh : (f.total w).has (f.fn w i) := ⟨i,Nat.le_refl _⟩
  rw [h] at hh
  exact hh

theorem paid_off {f : Counter} (h : f.total w=Count.of k) :
    ∃ s, ∀ i, s≤i → paid (f.fn w) i=k := by
  have hh : (f.total w).has k := h.symm ▸
    (show (Count.of k).has k from Nat.le_refl _)
  obtain ⟨n,hn⟩ := hh
  exact ⟨n+f.fn w n,fun i hi => Nat.le_antisymm
    (Nat.le_trans (no_overshoot (f.mono w) i) (quota h _))
    (Nat.le_trans hn (Nat.le_trans (catches (f.mono w) n)
      (paid_rising (f.fn w) hi)))⟩

theorem final_pay {f : Counter} (h : f.total w=Count.of k)
    (hit : paid (f.fn w) (i+1)=k) (lt : i<j) :
    pay f w j=false := by
  have he := paid_rising (f.fn w) (show i+1≤j by omega)
  have := quota h j
  exact decide_eq_false (by omega)

def test (s : Test) (f g : NatFn) (l r : Counter) (w : Bits) (i : Nat) :=
  reached s w i &&
    decide (paid (l.fn w) (i+1)=readAt s f w i) &&
    decide (paid (r.fn w) (i+1)=readAt s g w i)

variable {s : Test} {f g : NatFn} {l r : Counter}

theorem computes (hs : Checks s) (hf : Ready f) (hg : Ready g) (l r : Counter) :
    Checks (test s f g l r) :=
  fun hw hi => ((reached_check hs hw hi).conj
    ((paid_ready l hw hi.inc).equals (readAt_ready hs hf hw hi))).conj
    ((paid_ready r hw hi.inc).equals (readAt_ready hs hg hw hi))

theorem eventual (h : ∀ t, s w t=true →
    l.total w=Count.of (f w t) ∧ r.total w=Count.of (g w t)) :
    (∃ i, test s f g l r w i=true) ↔ ∃ t, s w t=true := by
  constructor
  · rintro ⟨i,hi⟩
    simp only [test,Bool.and_eq_true] at hi
    exact ⟨_,hi.1.1⟩
  · rintro ⟨t,ht⟩
    have hq : s w (cut s w t)=true := Cut.found ht (Nat.le_refl _)
    obtain ⟨hu,hv⟩ := h _ hq
    obtain ⟨a,ha⟩ := paid_off hu
    obtain ⟨b,hb⟩ := paid_off hv
    let i := t+a+b
    have hs : cut s w i=cut s w t := Cut.stays hq (by unfold i;omega)
    refine ⟨i,?_⟩
    simp only [test,Bool.and_eq_true,decide_eq_true_eq,reached,readAt,hs]
    exact ⟨⟨hq,ha _ (by unfold i;omega)⟩,hb _ (by unfold i;omega)⟩

theorem quiet (h : ∀ t, s w t=true →
    l.total w=Count.of (f w t) ∧ r.total w=Count.of (g w t))
    (he : test s f g l r w i=true) (hi : i<j) :
    pay l w j=false ∧ pay r w j=false := by
  simp only [test,Bool.and_eq_true,reached,readAt] at he
  obtain ⟨hl,hr⟩ := h _ he.1.1
  exact ⟨final_pay hl (of_decide_eq_true he.1.2) hi,final_pay hr (of_decide_eq_true he.2) hi⟩

end Wait

def ExactPulse (P : Pulse) (A : Bits → Prop) (u v : Profile) :=
  ∀ w, ((P.stats w).halt ↔ A w) ∧ (P.stats w).u=u w ∧ (P.stats w).v=v w

variable {A : Bits → Prop} {u v : Profile} {L : Line}

/-- One round of each of the two monotone workers plus the stop test.
The same worker works with *every* effective expanding calendar. -/
theorem waiting (e : Prescribable A u v) :
    ∃ W : Worker, ∀ d : Calendar, ExactPulse (W.run d) A u v := by
  obtain ⟨s,f,g,hs,hf,hg,ha,h⟩ := synchronized.mpr ⟨e.ce,e.stop_left,e.stop_right⟩
  obtain ⟨l,hl⟩ := e.left
  obtain ⟨r,hr⟩ := e.right
  let W : Worker := ⟨pay l,pay r,Wait.test s f g l r,pay_ready l,pay_ready r,
    Wait.computes hs hf hg l r⟩
  refine ⟨W,fun d w => ?_⟩
  have he (t : Nat) (ht : s w t=true) :
      l.total w=Count.of (f w t) ∧ r.total w=Count.of (g w t) :=
    ⟨(hl w).trans (h w t ht).1,(hr w).trans (h w t ht).2⟩
  obtain ⟨hc,hu,hv⟩ := W.correct d w
  have h1 : Worker.clip W.H W.R w=pay l w :=
    Worker.unaffected (fun _ _ hx hi => (Wait.quiet he hx hi).1)
  have h2 : Worker.clip W.H W.D w=pay r w :=
    Worker.unaffected (fun _ _ hx hi => (Wait.quiet he hx hi).2)
  refine ⟨hc.trans ((Wait.eventual he).trans (ha w).symm),?_,?_⟩
  · rw [hu,h1,exact_pay,hl]
  · rw [hv,h2,exact_pay,hr]

theorem waiting_table (e : Prescribable A u v) (d : Calendar) :
    ∃ (P : Pulse) (M : Binary.Program), Pulse.realizes M P ∧ ExactPulse P A u v := by
  obtain ⟨W,hW⟩ := waiting e
  obtain ⟨M,hM⟩ := (W.run d).table
  exact ⟨W.run d,M,hM,hW d⟩

/-- Preserve the full numeric lemma, now with ordinary clean-tape tables
as source. This remains an explicit physical interface. -/
def Supports (L : Line) :=
  ∀ (P : Pulse) (M : Binary.Program), Pulse.realizes M P →
  ∃ a, ∀ w, Events L.a (L.s (code a (rankBits w))) (L.G (code a (rankBits w)))
    L.reference (P.stats w)

theorem Supports.tests (h : Supports L) : SupportsTests L := by
  intro P M hm
  obtain ⟨a,h⟩ := h P M hm
  exact ⟨a,fun w => ⟨(h w).sg,(h w).height.bounded,(h w).outcome⟩⟩

theorem exact_line (h : Supports L) (e : Prescribable A u v) :
    ∃ a, L.Exact (code a) A u v := by
  obtain ⟨P,M,hm,eq⟩ := waiting_table e unitClock
  obtain ⟨a,ha⟩ := h P M hm
  exact ⟨a,fun w => (ha w).sg.trans (eq w).1,fun w => (eq w).2.1 ▸ (ha w).height,
    fun w => (ha w).losses.trans (eq w).2.2⟩

end Moving.Serial
