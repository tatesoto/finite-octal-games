import MovingTerminal
import MovingMarker
import MovingFramePeriod
import MovingUpper

/-!
Appendix B.5. Exact lifting of all eventual periods, not only the
fundamental period or the later sparse-event specialization.
The hypotheses on the arithmetic board are collected in Ledger below.
-/
namespace Moving.Lift
open StopOctal Moving.Early Moving.Frame.Timing

variable {a : Parameters} {s t n h j k Z B C D ell x : Nat} {V : Signals}
variable {E p X Y : Sig} {g : Nat → Nat} {R : Rules}


private theorem translated (Z C k : Nat) (hn : B≤n) :
    addr Z B C (n+k)=addr Z B C n+C*k := by
  unfold addr
  rw [show n+k-B=n-B+k by omega,Nat.add_mul,Nat.mul_comm k C,Nat.add_assoc]

private theorem locate (hc : 0<C) (hn : B≤n) :
    image Z B C E (addr Z B C n) ↔ E n := by
  constructor
  · rintro ⟨w,hw,he,hx⟩
    rcases Nat.lt_trichotomy n w with e|e|e
    · exact False.elim ((Nat.ne_of_lt (addr_lt Z hc hn e)) hx)
    · exact e.symm ▸ he
    · exact False.elim ((Nat.ne_of_lt (addr_lt Z hc hw e)) hx.symm)
  · exact fun he => ⟨n,hn,he,rfl⟩

private theorem far (Z : Nat) (hc : 0<C) (hn : B+t≤n) : t≤addr Z B C n := by
  have := Nat.le_mul_of_pos_right (n-B) hc
  unfold addr
  omega

theorem image_period (Z B : Nat) (hc : 0<C) (hp : Per E k) :
    Per (image Z B C E) (C*k) := by
  obtain ⟨hk,t,hT⟩ := hp
  refine ⟨Nat.mul_pos hc hk,addr Z B C (B+t),?_⟩
  intro n hn
  apply propext
  constructor
  · rintro ⟨i,hi,hx,rfl⟩
    have le : B+t≤i := Nat.le_of_not_lt fun e => (Nat.not_lt_of_ge hn) (addr_lt _ hc hi e)
    exact ⟨i+k,by omega,(hT i (by omega)) ▸ hx,(translated Z C k hi).symm⟩
  · rintro ⟨i,hi,hx,he⟩
    have hu : addr Z B C (B+t+k) ≤ addr Z B C i := by
      rw [translated Z C k (by omega),←he]
      omega
    have le : B+t+k≤i := Nat.le_of_not_lt fun e => (Nat.not_lt_of_ge hu) (addr_lt _ hc hi e)
    refine ⟨i-k,by omega,?_,?_⟩
    · rw [hT _ (by omega),Nat.sub_add_cancel (by omega)]
      exact hx
    · have ht := translated (B:=B) (n:=i-k) Z C k (by omega)
      rw [Nat.sub_add_cancel (by omega)] at ht
      omega

theorem projection (hc : 0<C) (hp : Per (image Z B C E) (C*k)) :
    Per E k := by
  obtain ⟨hk,T,hT⟩ := hp
  refine ⟨Nat.pos_of_mul_pos_left hk,B+T,?_⟩
  intro n hn
  apply propext
  rw [← locate (E:=E) (Z:=Z) (B:=B) hc (show B≤n by omega),
      ← locate (E:=E) (Z:=Z) (B:=B) hc (show B≤n+k by omega),
      translated Z C k (by omega)]
  exact iff_of_eq (hT _ (far Z hc hn))

private theorem multiply {P : Sig} (h : Per P C) (hk : 0<k) : Per P (C*k) := by
  obtain ⟨hc,t,ht⟩ := h
  refine ⟨Nat.mul_pos hc hk,t,?_⟩
  intro n hn
  rw [Nat.mul_comm C k]
  exact period_multiple ht n hn k


/-- A fixed background, a visibly distinct sampled column, and the
description of all erasures. No sparsity or halting assumption is used. -/
structure Erasures (a : Parameters) (s : Nat) (E p : Sig) (g : Nat → Nat) : Prop where
  base : Per p a.C
  mark : ∃ ell x, a.C=Marker.C ell ∧
    Marker.marks (Marker.sample p x (2*Marker.R ell)) (Marker.M ell) ∧
    x%(2*Marker.R ell)≠a.Z%(2*Marker.R ell)
  erasure : ∀ n, a.Z+30*s*a.C≤n →
    (Loss g n ↔ p n ∧ ¬image a.Z (19*s) a.C E n)
  hit : ∀ n, a.Z+30*s*a.C≤n → image a.Z (19*s) a.C E n → p n

private theorem separation (h : x%D≠Z%D) (hd : D∣C) (j : Nat) :
    ¬image Z B C E (x+D*j) := by
  rintro ⟨w,_,_,he⟩
  obtain ⟨k,rfl⟩ := hd
  apply h
  unfold addr at he
  rw [Nat.mul_comm D j,Nat.mul_comm D k,←Nat.mul_assoc] at he
  exact (Nat.add_mul_mod_self_right x j D).symm.trans
    ((congrArg (· % D) he).trans (Nat.add_mul_mod_self_right _ _ _))

theorem reference (e : Erasures a s E p g) : Least p a.C := by
  obtain ⟨ell,x,hc,m,_⟩ := e.mark
  rw [hc]
  exact Marker.least ell m (hc ▸ e.base)

theorem forced (e : Erasures a s E p g) (hp : Per (Loss g) h) : a.C∣h := by
  obtain ⟨ell,x,hc,⟨t,ht⟩,hx⟩ := e.mark
  obtain ⟨hd,_,_⟩ := Marker.constants ell
  have scale : 2*Marker.R ell ∣ a.C := by
    rw [hc,Marker.C,Nat.mul_assoc,Nat.mul_comm (Marker.M ell),←Nat.mul_assoc]
    exact ⟨_,rfl⟩
  rw [hc]
  refine Marker.recover_physical (x:=x) ell ?_ hp
  refine ⟨a.Z+30*s*a.C+t,?_⟩
  intro j hj
  have hu := Nat.le_mul_of_pos_left j hd
  have hz : ¬image a.Z (19*s) a.C E (x+2*Marker.R ell*j) := separation hx scale j
  have eq := e.erasure (x+2*Marker.R ell*j) (by omega)
  unfold Marker.sample
  rw [eq,and_iff_left hz]
  exact ht j (by omega)

theorem outcome (e : Erasures a s E p g) :
    Per (Loss g) h ↔ a.C∣h ∧ Per E (h/a.C) := by
  constructor
  · intro hp
    obtain ⟨k,rfl⟩ := forced e hp
    have hk : 0<k := Nat.pos_of_mul_pos_left hp.1
    rw [Nat.mul_div_cancel_left k a.pos]
    refine ⟨⟨k,rfl⟩,projection (Z:=a.Z) (B:=19*s) a.pos ?_⟩
    have hp' := boolean (multiply e.base hk) hp (fun x y => x ∧ ¬y)
    apply Per.congr_tail _ hp'
    refine ⟨a.Z+30*s*a.C,?_⟩
    intro n hn
    change (p n ∧ ¬Loss g n) = image a.Z (19*s) a.C E n
    apply propext
    rw [e.erasure n hn]
    exact ⟨fun he => Classical.byContradiction (fun z => he.2 ⟨he.1,z⟩),
      fun he => ⟨e.hit _ hn he,fun z => z.2 he⟩⟩
  · rintro ⟨⟨k,rfl⟩,hk⟩
    rw [Nat.mul_div_cancel_left k a.pos] at hk
    have hp' := boolean (multiply e.base hk.1) (image_period a.Z (19*s) a.pos hk)
      (fun x y => x ∧ ¬y)
    exact Per.congr_tail ⟨_,fun n hn => propext (e.erasure n hn).symm⟩ hp'


/-- Fixed-column expressions left after ignoring finitely many
terminals and initial exceptions. Both directions of fixed translation
are permitted. A sumset of supports is an operation on actual times. -/
inductive Test (V : Signals) : Sig → Prop where
  | threshold (T : Nat) : Test V (always T)
  | input (i : Nat) : Test V (fun n => V.gates n i)
  | after {X : Sig} (d : Nat) : Test V X → Test V (wire d X)
  | before {X : Sig} (d : Nat) : Test V X → Test V (fun n => X (n+d))
  | sum {X Y : Sig} : Test V X → Test V Y → Test V (both X Y)
  | combine {X Y : Sig} (B : Prop → Prop → Prop) :
      Test V X → Test V Y → Test V (fun n => B (X n) (Y n))
  | change {X Y : Sig} : Test V X → (∃ t, ∀ n, t≤n → X n=Y n) → Test V Y

inductive Paint (V : Signals) : (Nat → Nat) → Prop where
  | constant (a : Nat) : Paint V (fun _ => a)
  | choose {X : Sig} {g f k : Nat → Nat} :
      Test V X → Paint V g → Paint V f →
      (∀ n, X n → k n=g n) → (∀ n, ¬X n → k n=f n) → Paint V k
  | change {g f : Nat → Nat} : Paint V g → (∃ t, ∀ n, t≤n → g n=f n) → Paint V f

theorem Test.period (hp : Per V.gates h) (hx : Test V X) : Per X h := by
  induction hx with
  | threshold a =>
    refine ⟨hp.1,a,?_⟩
    intro n hn
    apply propext
    unfold always
    omega
  | input i =>
    obtain ⟨hh,t,ht⟩ := hp
    exact ⟨hh,t,fun n hn => congrFun (ht n hn) i⟩
  | after d _ ih => exact fixed_delay ih d
  | before d _ ih =>
    obtain ⟨hh,t,ht⟩ := ih
    refine ⟨hh,t,?_⟩
    intro n hn
    have he := ht (n+d) (by omega)
    rw [show n+d+h=n+h+d by omega] at he
    exact he
  | sum _ _ ih ih' => exact sum_period ih ih'
  | combine B _ _ ih ih' => exact boolean ih ih' B
  | change _ e ih => exact Per.congr_tail e ih

theorem Paint.period (hp : Per V.gates h) (hx : Paint V g) : Per g h := by
  induction hx with
  | constant a => exact ⟨hp.1,0,fun _ _ => rfl⟩
  | @choose X g f v ht _ _ hg hf ih ih' =>
    obtain ⟨_,t,hT⟩ := ht.period hp
    obtain ⟨_,a,ha⟩ := ih
    obtain ⟨_,b,hb⟩ := ih'
    refine ⟨hp.1,t+a+b,?_⟩
    intro n hn
    by_cases h0 : X n
    · rw [hg _ h0,hg _ ((hT n (by omega)) ▸ h0)]
      exact ha _ (by omega)
    · rw [hf _ h0,hf _ (by rw [←hT n (by omega)];exact h0)]
      exact hb _ (by omega)
  | change _ e ih => exact Per.congr_tail e ih

def column (g : Nat → Nat) (C r : Nat) (i : Nat) := g (r+i*C)

/-- Thresholds at a finite set of columns can be maximized. -/
private theorem uniform (hh : ∀ r, r<C → Per (column g C r) k) :
    ∃ T, ∀ r, r<C → PeriodFrom (column g C r) T k := by
  have part (m : Nat) (hm : m≤C) :
      ∃ T, ∀ r, r<m → PeriodFrom (column g C r) T k := by
    induction m with
    | zero => exact ⟨0,fun _ h => False.elim (by omega)⟩
    | succ m ih =>
      obtain ⟨t,ht⟩ := ih (by omega)
      obtain ⟨_,a,ha⟩ := hh m hm
      refine ⟨t+a,?_⟩
      intro r hr n hn
      by_cases he : r=m
      · subst r
        exact ha _ (by omega)
      · exact ht r (by omega) _ (by omega)
  exact part C (Nat.le_refl _)

theorem combine_columns (hc : 0<C) (hp : Per V.gates k)
    (h : ∀ r, r<C → Paint V (column g C r)) :
    Per g (C*k) := by
  obtain ⟨T,hT⟩ := uniform (C:=C) (g:=g) (k:=k) (fun r hr => (h r hr).period hp)
  refine ⟨Nat.mul_pos hc hp.1,T*C,?_⟩
  intro n hn
  have he := hT (n%C) (Nat.mod_lt _ hc) (n/C) ((Nat.le_div_iff_mul_le hc).mpr hn)
  unfold column at he
  have hx : n%C+n/C*C=n := by rw [Nat.mul_comm (n/C)];exact Nat.mod_add_div n C
  rw [Nat.add_mul,←Nat.add_assoc,hx,Nat.mul_comm k C] at he
  exact he


/-- Padded coordinates are always false. Other coordinates have a
primary site, at offset T and normalized shift 14s. -/
def Reads (a : Parameters) (s : Nat) (V : Signals) (g : Nat → Nat) :=
  ∀ i, (∀ w, 27*s≤w → ¬V.gates w i) ∨
    ∃ T, ∀ w, 27*s≤w → (V.gates w i ↔ g (addr T (14*s) a.C w)=8)

theorem read_columns (he : Reads a s V g) (hp : Per g (a.C*k)) :
    Per V.gates k := by
  obtain ⟨hk,T,hT⟩ := hp
  refine ⟨Nat.pos_of_mul_pos_left hk,27*s+T,?_⟩
  intro w hw
  funext i
  apply propext
  rcases he i with hz|⟨x,hx⟩
  · exact iff_of_false (hz w (by omega)) (hz _ (by omega))
  · rw [hx w (by omega),hx (w+k) (by omega),translated _ _ _ (by omega),
      hT _ (far _ a.pos (show 14*s+T≤w by omega))]

private theorem bounded {l : Terminal.Layout} (b : Terminal.Ledger l s E R)
    (hp : Per (game R) h) : (size E).finite := by
  obtain ⟨M,hM⟩ := (consequences (ep_iff.mpr ⟨_,hp⟩)).1
  apply Classical.byContradiction
  intro hu
  obtain ⟨n,hn⟩ := (Terminal.unbounded b hu (M+4) (by omega)).1
  have he := hM n
  omega

/-- Remaining hypotheses on the octal board. Nothing here assumes a
period equivalence or any bound on the terminal ranks. -/
structure Ledger (a : Parameters) (s : Nat) (V : Signals) (R : Rules) (p : Sig) : Prop where
  terminal : ∃ l : Terminal.Layout, l.C=a.C ∧ l.d=a.d ∧ Terminal.Ledger l s V.recs R
  delete : Erasures a s V.del p (game R)
  read : Reads a s V (game R)
  write : (size V.recs).finite → ∀ r, r<a.C → Paint V (column (game R) a.C r)

theorem lift (b : Ledger a s V R p) :
    Per (game R) h ↔ (size V.recs).finite ∧ a.C∣h ∧ Per V.gates (h/a.C) := by
  constructor
  · intro hp
    obtain ⟨l,_,_,ht⟩ := b.terminal
    have hl : Per (Loss (game R)) h := by
      obtain ⟨hh,t,e⟩ := hp
      exact ⟨hh,t,fun i hi => congrArg (· = 0) (e i hi)⟩
    have hd := forced b.delete hl
    exact ⟨bounded ht hp,hd,read_columns b.read (by rw [Nat.mul_div_cancel' hd];exact hp)⟩
  · rintro ⟨hf,hd,hv⟩
    have hx := combine_columns a.pos hv (b.write hf)
    rw [Nat.mul_div_cancel' hd] at hx
    exact hx

theorem compiled (b : Ledger a s V R p) : Compiled a s V (game R) p := by
  obtain ⟨l,_,_,ht⟩ := b.terminal
  exact ⟨reference b.delete,Terminal.compiled_height ht,b.delete.erasure,b.delete.hit,
    Terminal.unbounded ht,fun _ => lift b⟩

theorem both_periods (b : Ledger a s V R p) :
    (∀ h, Per (Loss (game R)) h ↔ a.C∣h ∧ Per V.del (h/a.C)) ∧
    (∀ h, Per (game R) h ↔ (size V.recs).finite ∧ a.C∣h ∧ Per V.gates (h/a.C)) :=
  ⟨fun _ => outcome b.delete,fun _ => lift b⟩


theorem Ledger.causal (b : Ledger a s V R p) (hs : 32*a.beta<s)
    (early : ∀ w, V.recs w → w<a.W s → w<27*s+8*(s+a.beta)) (n : Nat) :
    ∃ j, (size (fun i => a.W s≤i ∧ i≤n ∧ V.recs i)).has j ∧ game R n≤49+4*j := by
  obtain ⟨l,_,_,ht⟩ := b.terminal
  exact Terminal.causal_at ht hs early n


end Moving.Lift
