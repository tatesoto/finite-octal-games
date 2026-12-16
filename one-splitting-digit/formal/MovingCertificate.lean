import MovingBuilt
import MovingRows
import MovingLift
import MovingInert

/-! Remove the terminal-rank and timing assumptions. The remaining
conditions on the game concern the actual board, not its periods. -/
namespace Moving.Assembly
open StopOctal Binary Moving.Terminal Moving.Frame Moving.Registry Moving.Serial

theorem two_heaps (R : Rules) (n m : Nat) :
    NormalPlay.losing R [n,m] ↔ Rows.row R n m := by
  rw [NormalPlay.zero_iff]
  simp only [NormalPlay.value,Nat.xor_zero,Rows.row]
  constructor
  · intro e
    have h := congrArg (fun z => z ^^^ game R m) e
    simp only [Nat.xor_assoc,Nat.xor_self,Nat.xor_zero,Nat.zero_xor] at h
    exact h
  · intro e;rw [e,Nat.xor_self]

structure Contacts (l : Layout) (s : Nat) (E : Nat → Prop) (R : Rules) : Prop where
  outside : ∀ n, 14<game R n → ∃ w r u, E w ∧ n=l.site s w r u
  entries : ∀ w, E w → ∀ r u z,
    MoveValue R (game R) (l.site s w r u) z ↔
       z<16 ∨ (u=true ∧ z=val l s R w (!r) false) ∨
       ∃ y q v, E y ∧ l.site s y q v+l.d+s*l.C < l.site s w r u ∧
           z=(val l s R y q v ^^^ if q=r then 1 else 2)

namespace Run
variable {a : Parameters} {s : Nat} {P : Pulse} {w : Bits}
variable (r : Run a s P w)

theorem initial {t : Nat} (h : t<a.W s) :
    r.signals.recs t ↔ 27*s≤t ∧ t<27*s+8*(s+a.beta) := by
  rw [r.window] at h
  rw [r.recorded,←r.fits.ha,←r.fits.hl]
  constructor
  · rintro (e|⟨n,_,⟨i,rfl,_⟩,rfl⟩)
    · exact e
    · exact False.elim (Nat.not_lt_of_ge (r.path.late r.L i) h)
  · exact Or.inl

include r in
theorem width : 32*a.beta<s := by
  have := r.fits.hbound
  have := r.fits.hl
  have := r.fits.hb
  omega

theorem ledger {l : Layout} {R : Rules}
    (h : Contacts l s r.signals.recs R) : Terminal.Ledger l s r.signals.recs R := by
  have hw : 27*s<a.W s := by
    have := (a.frame s).2
    have := r.width
    omega
  refine ⟨fun i hi => ?_,(r.initial hw).mpr ⟨Nat.le_refl _,?_⟩,h.outside,h.entries⟩
  · by_cases he : i<a.W s
    · exact ((r.initial he).mp hi).1
    · omega
  · have := a.offset;omega

theorem local_ceiling {R : Rules} {p : Nat → Prop}
    (h : Lift.Ledger a s r.signals R p) : Ceiling a s r.signals (game R) :=
  h.causal r.width (fun _ ht hn => ((r.initial hn).mp ht).2)

theorem rows {R : Rules} {p : Nat → Prop}
    (h : Lift.Ledger a s r.signals R p) (lo : Rows.low R) :
    (∀ k, (P.stats w).u=Count.of k → Rows.Bijection R (fun i => i<30+2*k)) ∧
    (¬(P.stats w).u.finite → Rows.Bijection R (fun _ => True)) := by
  obtain ⟨_,_,_,ht⟩ := h.terminal
  have eq := r.programmed.rank
  rw [r.seed] at eq
  constructor
  · intro k hk
    rw [hk] at eq
    exact Rows.finite_count ht lo eq
  · intro hu
    apply Rows.infinite_count ht lo
    rw [eq]
    rintro ⟨b,hb⟩
    have hh : (Count.add 9 (P.stats w).u).has (b+1) :=
      Count.has_all hu _
    exact Nat.not_succ_le_self b (hb _ hh)

end Run

end Moving.Assembly
