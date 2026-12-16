import MovingColumns

/-!
Arming the selected terminal groups. The two selected auxiliary
indices act independently as donors, but have identical incoming lists.
Their four activations follow the same record signal even during startup.
-/
namespace Moving.Switch
open StopOctal Moving.Early Moving.Terminal
variable {ι : Type} {V : Signals} {s β w j : Nat} {R : Rules}
variable {p : Places ι} {N : Program ι} {l : Layout} {P : Sig}
variable {a : Parameters} {A : ι → Sig} {d₀ i : ι} {sel : Bool → ι}


def arm (p : Places ι) (R : Rules) (s : Nat) (sel : Bool → ι)
    (r u : Bool) (w : Nat) :=
  27*s≤w ∧
    if r then (game R (p.atRow (p.U true (sel u)) (w-18*s)) ^^^ 11)=3
    else (game R (p.atRow (p.T true (sel u)) (w-14*s)) ^^^ 9)=2

theorem activate (e : Switch.Ledger p R s β N) (sel : Bool → ι) (r u : Bool) (w : Nat) :
    arm p R s sel r u w ↔ p.primary R s (sel u) w := by
  by_cases h : 27*s≤w
  · have h0 : 5*s≤w-22*s := by omega
    have q := contacts e h0 (sel u) true
    dsimp only at q
    rw [show w-22*s+4*s=w-18*s by omega,show w-22*s+8*s=w-14*s by omega] at q
    have he := boolean_gate e h0 (sel u)
    rw [Nat.sub_add_cancel (by omega)] at he
    unfold arm
    rw [and_iff_right h,he]
    constructor
    · intro hx hd
      have hu := q.1 hd
      rw [hu.2.1,hu.2.2.2] at hx
      cases r <;> exact (by decide : _ → False) hx
    · intro hd
      have hu := q.2 hd
      rw [hu.2.1,hu.2.2.2]
      cases r <;> decide
  · exact iff_of_false (fun hw => h hw.1) (fun hw => h hw.1)

theorem forced_start (e : Switch.Ledger p R s β N) (hβ : 0<β) (i : ι) :
    p.primary R s i (27*s) := by
  have q := boolean_gate e (Nat.le_refl (5*s)) i
  rw [show 5*s+22*s=27*s by omega] at q
  apply q.mpr
  rintro ⟨x,d,_,t,ht,he,_⟩
  omega

theorem duplicate (e : Switch.Ledger p R s β N) (h : N (sel false)=N (sel true)) :
    p.primary R s (sel false)=p.primary R s (sel true) := by
  funext w
  apply propext
  rw [realization e,realization e]
  apply and_congr_right
  intro _
  apply not_congr
  unfold fired
  rw [h]


/-- The local contacts state which *activated sites* may serve as
donors, independently of any purported record track or any rank. -/
structure Slots (p : Places ι) (l : Layout) (R : Rules) (s : Nat)
    (sel : Bool → ι) : Prop where
  outside : ∀ n, 14<game R n →
    ∃ w r u, arm p R s sel r u w ∧ n=l.site s w r u
  options : ∀ w r u, arm p R s sel r u w → ∀z,
    MoveValue R (game R) (l.site s w r u) z ↔
       z<16 ∨ (u=true ∧ z=val l s R w (!r) false) ∨
       ∃ y q v, arm p R s sel q v y ∧ l.site s y q v+l.d+s*l.C < l.site s w r u ∧
          z=(val l s R y q v ^^^ if q=r then 1 else 2)

theorem synchrony (e : Switch.Ledger p R s β N) (h : N (sel false)=N (sel true))
    (r u : Bool) (w : Nat) :
    arm p R s sel r u w ↔ p.primary R s (sel false) w := by
  rw [activate e]
  cases u with
  | false => exact Iff.rfl
  | true => rw [duplicate e h]

theorem terminal (e : Switch.Ledger p R s β N) (hβ : 0<β)
    (h : N (sel false)=N (sel true)) (lgr : Slots p l R s sel) :
    Terminal.Ledger l s (p.primary R s (sel false)) R := by
  refine ⟨fun _ hw => hw.1,forced_start e hβ _,?_,?_⟩
  · intro n hn
    obtain ⟨w,r,u,hw,hx⟩ := lgr.outside n hn
    exact ⟨w,r,u,(synchrony e h r u w).mp hw,hx⟩
  · intro w hw r u z
    rw [lgr.options _ _ _ ((synchrony e h r u w).mpr hw)]
    simp only [synchrony e h]

/-- Static description by actual sites, independent of which
logical wire will turn out to be the record track. -/
def Off (p : Places ι) (Z s : Nat) (l : Layout) (R : Rules) (sel : Bool → ι) :=
  ∀ r, r<p.C →
    (∃ t a, ∀ n, t≤n →
      (¬∃ w q u, arm p R s sel q u w ∧ r+n*p.C=l.site s w q u) →
      Lift.column (game R) p.C r n=a) ∨
    ∃ x, Mark p Z x ∧ x%p.C=r

theorem off_fixed {Z : Nat} (e : Switch.Ledger p R s β N)
    (h : N (sel false)=N (sel true)) (f : Off p Z s l R sel) :
    Fixed p Z s l (p.primary R s (sel false)) (game R) := by
  unfold Off at f
  simp only [synchrony e h] at f
  exact f


/-- Interface to a contact proof on the actual finite code. -/
structure Contacts (p : Places ι) (a : Parameters) (s : Nat) (N : Program ι) (R : Rules)
    (d₀ : ι) (l : Layout) (P : Sig) (sel : Bool → ι) : Prop where
  scale : p.C=a.C
  terminal_scale : l.C=a.C
  terminal_split : l.d=a.d
  switches : Switch.Ledger p R s a.beta N
  eraser : Eraser p R s a.Z d₀
  background : Background a s (game R) P
  slots : Slots p l R s sel
  off : Off p a.Z s l R sel
  copies : N (sel false)=N (sel true)

/-- Interface to the intended clock signals, separate from contacts. -/
structure Names (a : Parameters) (s : Nat) (N : Program ι) (d₀ : ι) (sel : Bool → ι)
    (V : Signals) (A : ι → Sig) : Prop where
  solved : Solves (27*s) (8*(s+a.beta)) N A
  deletion : A d₀=V.del
  record : A (sel false)=V.recs
  number : Displays A V
  seen : Taps V A

theorem board (c : Contacts p a s N R d₀ l P sel) (m : Names a s N d₀ sel V A) :
    Board p a s N R d₀ l P V A := by
  have eq := identifies c.switches a.offset m.solved
  have h := terminal c.switches a.offset c.copies c.slots
  have f := off_fixed c.switches c.copies c.off
  rw [eq,m.record] at h f
  exact ⟨c.scale,c.terminal_scale,c.terminal_split,c.switches,c.eraser,c.background,h,f,
    m.solved,m.deletion,m.number,m.seen⟩

theorem compiled (c : Contacts p a s N R d₀ l P sel) (m : Names a s N d₀ sel V A) :
    Compiled a s V (game R) P := compiled_board (board c m)

theorem periods (c : Contacts p a s N R d₀ l P sel) (m : Names a s N d₀ sel V A) :
    (∀ h, Per (Loss (game R)) h ↔ a.C∣h ∧ Per V.del (h/a.C)) ∧
    (∀ h, Per (game R) h ↔ (size V.recs).finite ∧ a.C∣h ∧ Per V.gates (h/a.C)) :=
  board_periods (board c m)

theorem pulse_height (c : Contacts p a s N R d₀ l P sel) (m : Names a s N d₀ sel V A)
    (hs : 32*a.beta<s) (early : ∀ w, V.recs w → w<a.W s → w<27*s+8*(s+a.beta))
    (n : Nat) :
    ∃ j, (size (fun i => a.W s≤i ∧ i≤n ∧ V.recs i)).has j ∧ game R n≤49+4*j :=
  (assemble (board c m)).causal hs early n

theorem events {E : Stats} (c : Contacts p a s N R d₀ l P sel)
    (m : Names a s N d₀ sel V A) (h : Programmed a s V E) :
    Events a s (game R) P E := bridge (compiled c m) h


end Moving.Switch
