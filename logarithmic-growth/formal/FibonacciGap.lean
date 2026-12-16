import Octal

/-! A local proof of the general discrepancy bound. The two earlier
    reference heaps are separated by more than the width, so they cannot
    both come from a repeated split of the very same exceptional heap.
    No positive-density or asymptotic argument is needed inside the proof. -/
namespace OctalGap
open StopOctal
set_option maxHeartbeats 5000000
set_option maxRecDepth 30000

def Split (R : Rules) (Z : Prop) (h : Nat) := allow R 2 h ∨ (Z ∧ h=0)

def Reach (R : Rules) (Z : Prop) (g : Nat → Nat) (n z : Nat) : Prop :=
  (allow R 0 n ∧ z=0) ∨
  (∃ h, allow R 1 h ∧ h<n ∧ z=g (n-h)) ∨
  ∃ h a b, Split R Z h ∧ 0<a ∧ 0<b ∧ a+b+h=n ∧ z=(g a ^^^ g b)

def Recurrence (R : Rules) (Z : Prop) (g : Nat → Nat) :=
  ∀ n, IsMex (Reach R Z g n) (g n)

theorem ordinary (R : Rules) : Recurrence R False (game R) := by
  intro n
  apply (game_spec R n).convert
  intro z; simp only [MoveValue,Reach,Split,false_and,or_false]

variable {R : Rules} {Z : Prop} {g v : Nat → Nat} {p : Nat}

theorem split_bound {h : Nat} (hs : Split R Z h) : h≤R.width := by
  rcases hs with hs|⟨_,rfl⟩
  · exact hs.2.1
  · omega

theorem repeated (hv : ∀ n, v (n+p)=v n) (n k : Nat) : v (n+k*p)=v n := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.succ_mul,←Nat.add_assoc,hv,ih]

theorem phase (hv : ∀ n, v (n+p)=v n) {n m : Nat} (e : n%p=m%p) : v n=v m := by
  obtain ⟨a,b,eq⟩ := Nat.mod_eq_mod_iff.mp e
  rw [←repeated hv n a,eq,repeated hv m b]

theorem phase_sub (hv : ∀ n, v (n+p)=v n) {n m l : Nat}
    (e : n%p=m%p) (hn : l≤n) (hm : l≤m) : v (n-l)=v (m-l) := by
  obtain ⟨a,b,eq⟩ := Nat.mod_eq_mod_iff.mp e
  exact phase hv (Nat.mod_eq_mod_iff.mpr ⟨a,b,by omega⟩)

/-- A representative of one option, with its right child a background
    value. The lag is fixed even if the left child is arbitrarily large. -/
def Witness (R : Rules) (Z : Prop) (g v : Nat → Nat) (p r z l : Nat) :=
  ∃ n, l<n ∧ n%p=r ∧ ((allow R 1 l ∧ z=v (n-l)) ∨
    ∃ h a, Split R Z h ∧ 0<a ∧ a+h=l ∧ z=(g a ^^^ v (n-l)))

theorem uniform (A : Nat → Nat → Prop) (N : Nat) :
    ∃ B, ∀ i<N, (∃ k, A i k) → ∃ k≤B, A i k := by
  induction N with
  | zero => exact ⟨0,by intro i h; omega⟩
  | succ N ih =>
    obtain ⟨B,hB⟩ := ih
    by_cases e : ∃ k, A N k
    · obtain ⟨k,hk⟩ := e
      refine ⟨B+k,?_⟩
      intro i hi he
      by_cases eq : i=N
      · subst i; exact ⟨k,by omega,hk⟩
      obtain ⟨l,hl,ha⟩ := hB i (by omega) he
      exact ⟨l,by omega,ha⟩
    · refine ⟨B,?_⟩
      intro i hi he
      by_cases eq : i=N
      · subst i; exact False.elim (e he)
      exact hB i (by omega) he

theorem short_witnesses (R : Rules) (Z : Prop) (g v : Nat → Nat) (p : Nat) :
    ∃ B, ∀ r<p, ∀ z≤v r, (∃ l, Witness R Z g v p r z l) →
       ∃ l≤B, Witness R Z g v p r z l := by
  let A (r d : Nat) := ∀ z<v r+1, (∃ l, Witness R Z g v p r z l) →
       ∃ l≤d, Witness R Z g v p r z l
  obtain ⟨B,hB⟩ := uniform A p
  refine ⟨B,?_⟩
  intro r hr z hz he
  obtain ⟨d,hd,hh⟩ := hB r hr (uniform (Witness R Z g v p r) (v r+1))
  obtain ⟨l,hl,hw⟩ := hh z (by omega) he
  exact ⟨l,by omega,hw⟩

theorem witness_pos {r z l : Nat} (h : Witness R Z g v p r z l) : 0<l := by
  rcases h with ⟨n,_,_,(⟨a,_⟩|⟨_,_,_,_,_,_⟩)⟩
  · exact a.1
  · omega

theorem lift_option {r z l n : Nat} (hw : Witness R Z g v p r z l)
    (hv : ∀ i, v (i+p)=v i) (hr : n%p=r) (hl : l<n)
    (hc : g (n-l)=v (n-l)) : Reach R Z g n z := by
  obtain ⟨m,hm,hem,w⟩ := hw
  have e := phase_sub hv (hem.trans hr.symm) (Nat.le_of_lt hm) (Nat.le_of_lt hl)
  rcases w with ⟨ha,hz⟩|⟨h,a,hs,hp,eq,hz⟩
  · exact .inr (.inl ⟨l,ha,hl,hz.trans (e.trans hc.symm)⟩)
  · exact .inr (.inr ⟨h,a,n-l,hs,hp,by omega,by omega,by rw [hc,←e,hz]⟩)

def Bad (g v : Nat → Nat) (n : Nat) := 0<n ∧ g n≠v n

/-- Every discrepancy is small, has a nearby predecessor, or is bounded
    by the sum of two *distinct* earlier discrepancies plus a constant. -/
def Local (g v : Nat → Nat) (L e : Nat) :=
  e≤L ∨ (∃ a, Bad g v a ∧ a<e ∧ e≤a+L) ∨
  ∃ a b, Bad g v a ∧ Bad g v b ∧ a<b ∧ b<e ∧ e≤a+b+L

theorem local_bound (law : Recurrence R Z g) (hp : 0<p)
    (hv : ∀ n, v (n+p)=v n) : ∃ L, 0<L ∧ ∀ e, Bad g v e → Local g v L e := by
  obtain ⟨B,hB⟩ := short_witnesses R Z g v p
  let D := (R.width+2)*p
  let L := B+R.width+D+2*p
  have d : R.width+p<D := by
    have h := Nat.mul_le_mul_left R.width hp
    unfold D; rw [Nat.add_mul]; omega
  have le : L=B+R.width+D+2*p := rfl
  refine ⟨L,by omega,?_⟩
  intro e he
  apply Classical.byContradiction; intro no
  have big : L<e := by
    by_cases h : e≤L
    · exact False.elim (no (.inl h))
    omega
  have clean (a : Nat) (ha : 0<a) (lt : a<e) (near : e≤a+L) : g a=v a := by
    apply Classical.byContradiction; intro bad
    exact no (.inr (.inl ⟨a,⟨ha,bad⟩,lt,near⟩))
  have distinct {a b : Nat} (ba : Bad g v a) (bb : Bad g v b)
      (la : a<e) (lb : b<e) (bound : e≤a+b+L) : a=b := by
    rcases Nat.lt_trichotomy a b with h|h|h
    · exact False.elim (no (.inr (.inr ⟨a,b,ba,bb,h,lb,bound⟩)))
    · exact h
    · exact False.elim (no (.inr (.inr ⟨b,a,bb,ba,h,la,by omega⟩)))
  have inspect (n z : Nat) (lt : n≤e) (near : e≤n+D) (hr : n%p=e%p) (hz : z≤v e)
      (opt : Reach R Z g n z) :
      (∃ l≤B, Witness R Z g v p (e%p) z l) ∨
      (∃ a h, Bad g v a ∧ a<e ∧ Split R Z h ∧ a+a+h=n ∧ z=0) := by
    have smaller : (∃ l, Witness R Z g v p (e%p) z l) →
        ∃ l≤B, Witness R Z g v p (e%p) z l :=
      hB _ (Nat.mod_lt e hp) _ (by rwa [phase hv (show e%p%p=e%p by simp)])
    rcases opt with (⟨out,_⟩|⟨h,hh,hn,eq⟩|⟨h,a,b,hs,ha,hb,eq,ez⟩)
    · have := out.2.1; omega
    · have := hh.1; have := hh.2.1
      rw [clean (n-h) (by omega) (by omega) (by omega)] at eq
      exact .inl (smaller ⟨h,n,hn,hr,.inl ⟨hh,eq⟩⟩)
    · have hs' := split_bound hs
      by_cases eb : g b=v b
      · refine .inl (smaller ⟨a+h,n,by omega,hr,.inr ⟨h,a,hs,ha,rfl,?_⟩⟩)
        rw [ez,eb,show n-(a+h)=b by omega]
      by_cases ea : g a=v a
      · refine .inl (smaller ⟨b+h,n,by omega,hr,.inr ⟨h,b,hs,hb,rfl,?_⟩⟩)
        rw [ez,ea,show n-(b+h)=a by omega,Nat.xor_comm]
      have same := distinct (a:=a) (b:=b) ⟨ha,ea⟩ ⟨hb,eb⟩
        (by omega) (by omega) (by omega)
      subst b
      exact .inr ⟨a,h,⟨ha,ea⟩,by omega,hs,eq,by rw [ez,Nat.xor_self]⟩
  have r1 : (e-p)%p=e%p := (Nat.mod_eq_sub_mod (show e≥p by omega)).symm
  have v1 := phase hv r1
  have eq1 := clean (e-p) (by omega) (by omega) (by omega)
  rcases Nat.lt_or_gt_of_ne he.2 with under|over
  · have r2 : (e-D)%p=e%p :=
      Nat.mod_eq_mod_iff.mpr ⟨R.width+2,0,by rw [Nat.zero_mul]; unfold D at *; omega⟩
    have v2 := phase hv r2
    have eq2 := clean (e-D) (by omega) (by omega) (by omega)
    have reject {l : Nat} (hl : l≤B) (w : Witness R Z g v p (e%p) (g e) l) : False := by
      have := witness_pos w
      exact (law e).1 (lift_option w hv rfl (by omega) (clean _ (by omega) (by omega) (by omega)))
    rcases inspect (e-p) (g e) (by omega) (by omega) r1 (by omega)
        ((law _).2 _ (by omega)) with ⟨_,hl,hw⟩|⟨a,h,ba,la,hs,ea,_⟩
    · exact reject hl hw
    rcases inspect (e-D) (g e) (by omega) (by omega) r2 (by omega)
        ((law _).2 _ (by omega)) with ⟨_,hl,hw⟩|⟨b,k,bb,lb,ks,eb,_⟩
    · exact reject hl hw
    have := split_bound hs; have := split_bound ks
    have := distinct ba bb la lb (by omega)
    omega
  · rcases inspect e (v e) (by omega) (by omega) rfl (by omega)
        ((law _).2 _ over) with ⟨l,hl,hw⟩|⟨a,h,_,_,hs,ea,ez⟩
    · apply (law (e-p)).1
      rw [eq1,v1]
      exact lift_option hw hv r1 (by omega) (clean _ (by omega) (by omega) (by omega))
    · have := split_bound hs
      have r : (e-2*p)%p=e%p :=
        Nat.mod_eq_mod_iff.mpr ⟨2,0,by rw [Nat.zero_mul];omega⟩
      apply (law (e-2*p)).1
      rw [clean _ (by omega) (by omega) (by omega),phase hv r,ez]
      exact .inr (.inr ⟨h,a-p,a-p,hs,by omega,by omega,by omega,(Nat.xor_self _).symm⟩)

end OctalGap
