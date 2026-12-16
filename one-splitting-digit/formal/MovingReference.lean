import MovingPeak

/-! A fixed ultimately periodic word is machine-readable, including its
fringe. The existence of a finite discrepancy set can be used to recover
an exact count as soon as the finite SG period test succeeds. -/
namespace Moving
open StopOctal Binary Effective WordCode

namespace Reference

def phase (t c : Nat) : Nat → Nat
  | 0 => 0
  | i+1 => if phase t c i+1<t+c then phase t c i+1 else t

theorem ready (t c : Nat) : Ready (fun _ => phase t c) := by
  intro X C w n _ hn
  apply Ground.rec_number hn (fun _ => phase t c)
    (fun _ _ z => if z+1<t+c then z+1 else t) (numer C 0)
  · intro r _
    have hz : Number (C.extend (prodCode num num) r) (fun y => y.2.2) := current_value C num r
    exact Ground.select_nat (hz.inc.lt (numer _ (t+c))) hz.inc (numer _ t)
  · intro x i;rfl

theorem phase_law {α : Type} {v : Nat → α} {t c : Nat}
    (hc : 0<c) (h : PeriodFrom v t c) (i : Nat) :
    phase t c i < t+c ∧ ∀ j, v (i+j) = v (phase t c i+j) := by
  induction i with
  | zero => rw [phase];exact ⟨by omega,fun _ => rfl⟩
  | succ i ih =>
    obtain ⟨hl,he⟩ := ih
    rw [phase]
    split
    · rename_i e
      exact ⟨e,fun j => by rw [Nat.add_assoc,he,Nat.add_assoc]⟩
    · rename_i e
      refine ⟨by omega,fun j => ?_⟩
      rw [Nat.add_assoc,he,show phase t c i+(1+j)=t+j+c by omega]
      exact (h (t+j) (by omega)).symm

theorem table (P : Nat → Prop) (m : Nat) : ∃ f : Nat → Bool, Checks (fun _ => f) ∧
    ∀ i, i<m → (f i=true ↔ P i) := by
  classical
  induction m with
  | zero => exact ⟨fun _ => false,fun _ _ => bool _ _,fun i hi => False.elim (by omega)⟩
  | succ m ih =>
    obtain ⟨f,hf,h⟩ := ih
    refine ⟨fun i => if decide (i=m) then decide (P m) else f i,?_,?_⟩
    · intro X C w i hw hi
      exact Boolean.ite bit (u:=fun _ => decide (P m)) (v:=fun x => f (i x))
        (hi.equals (numer C m)) (bool _ _) (hf hw hi)
    · intro i hi
      by_cases e : i=m
      · simp [e]
      · simp only [decide_eq_true_eq,ite_eq_right e]
        exact h i (by omega)

theorem effective {P : Nat → Prop} (h : EP P) :
    ∃ f : Nat → Bool, Checks (fun _ => f) ∧ ∀ i, f i=true ↔ P i := by
  obtain ⟨t,c,hc,he⟩ := h
  obtain ⟨f,hf,hs⟩ := table P (t+c)
  refine ⟨fun n => f (phase t c n),fun hw hn => hf hw (ready t c hw hn),fun i => ?_⟩
  obtain ⟨hi,hh⟩ := phase_law hc he i
  exact (hs _ hi).trans (Iff.of_eq (hh 0).symm)

end Reference

/-- Two periodic tails with only finitely many discrepancies after an
arbitrary cutoff coincide throughout their common periodic tail. -/
theorem coincide {f g : Nat → Prop} {T a b p q : Nat}
    (hp : 0<p) (hq : 0<q) (hf : PeriodFrom f a p) (hg : PeriodFrom g b q)
    (h : (size (diff f g T)).finite) {n : Nat} (hn : a≤n) (hm : b≤n) :
    f n ↔ g n := by
  obtain ⟨m,h0⟩ := (packing_finite _ _).mp h
  let L := m+T
  have h1 := period_multiple hf n hn (L*q)
  have h2 := period_multiple hg n hm (L*p)
  have h3 : L*p*q=L*q*p := by rw [Nat.mul_assoc,Nat.mul_comm p q,←Nat.mul_assoc]
  rw [h3] at h2
  have h4 : m+T ≤ L*q*p := Nat.le_trans (Nat.le_mul_of_pos_right L hq)
    (Nat.le_mul_of_pos_right _ hp)
  rw [h1,h2]
  exact Classical.byContradiction fun e => h0 _ (by omega) ⟨by omega,e⟩

def mark (G : Family) (r : Nat → Bool) (T : Bits → Nat) : Test :=
  fun w i => decide (T w≤i) && !decide (r i=decide (SG G w i=0))

theorem mark_iff (G : Family) {r : Nat → Bool} {P : Nat → Prop}
    (hr : ∀ i, r i=true ↔ P i) (T : Bits → Nat) (w : Bits) :
    (fun i => mark G r T w i=true) = diff P (Loss (SG G w)) (T w) := by
  ext i
  simp only [mark,diff,Loss,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true',
    decide_eq_false_iff_not,←hr i]
  cases r i <;> simp

def Scalar (T : Bits → Nat) :=
  ∀ {X : Type} {C : Context X} {w : X → Bits}, Computes C w → Number C (fun x => T (w x))

theorem mark_checked {G : Family} (h : Emits G) {r : Nat → Bool}
    (hr : Checks (fun _ => r)) {T : Bits → Nat} (ht : Scalar T) :
    Checks (mark G r T) := by
  intro X C w i hw hi
  have ha : Gets C (fun x => r (i x)) := hr hw hi
  have hb : Gets C (fun x => decide (SG G (w x) (i x)=0)) := (h.sg hw hi).equals (numer _ 0)
  exact ((ht hw).le hi).conj (ha.equals hb).bool.neg

theorem cert_count {G : Family} {r : Nat → Bool} {P : Nat → Prop}
    (hr : ∀ i, r i=true ↔ P i) {T : Bits → Nat} {a c : Nat}
    (hc : 0<c) (h : PeriodFrom P a c) (w : Bits) (s : Nat) (he : stage (G w) s=true)
    (hf : (size (diff P (Loss (SG G w)) (T w))).finite) :
    size (diff P (Loss (SG G w)) (T w))=Count.of (hits (mark G r T w) (a+s)) := by
  obtain ⟨t,p,ht,_,hp,hw⟩ := certified he
  have h1 : PeriodFrom (Loss (SG G w)) t p :=
    fun n hn => congrArg (· = 0) (hw n hn)
  rw [←mark_iff G hr T w]
  apply Hits.final
  intro i hi hq
  have hr' : diff P (Loss (SG G w)) (T w) i := by rw [←mark_iff G hr T w];exact hq
  exact hr'.2 (coincide hc hp h h1 hf (by omega) (by omega))

end Moving
