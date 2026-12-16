import MovingReadout

/-! Onsets without selecting a period inside a quantifier.
On an EP word, Late g k means its least possible onset is larger than k.
For a pair (w,k) the total decoder on binary words is the same as the
one in TransducerHierarchy; pair w (num k) is a computable right inverse. -/
namespace Moving
open StopOctal Binary Effective WordCode

def Starts {α : Type} (g : Nat → α) (t : Nat) :=
  ∃ q, 0<q ∧ PeriodFrom g t q
def Onset {α : Type} (g : Nat → α) (t : Nat) :=
  Starts g t ∧ ∀ i, Starts g i → t≤i
def Late {α : Type} (g : Nat → α) (t : Nat) := ¬Starts g t

variable {α : Type} {f : Nat → α} {p t : Nat}

theorem earliest (h : EP f) : ∃ i, Onset f i := by
  obtain ⟨k,hk⟩ := h
  change Starts f k at hk
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases he : ∃ i, i<k ∧ Starts f i
    · obtain ⟨i,hi,hs⟩ := he
      exact ih _ hi hs
    · exact ⟨k,hk,fun i hs => Nat.le_of_not_lt fun hi => he ⟨i,hi,hs⟩⟩

theorem Onset.after (h : Onset f t) (k : Nat) : Late f k ↔ k<t := by
  constructor
  · intro hn
    apply Nat.lt_of_not_ge
    intro le
    obtain ⟨q,hq,he⟩ := h.1
    exact hn ⟨q,hq,fun i hi => he i (Nat.le_trans le hi)⟩
  · exact fun e hs => Nat.not_lt_of_ge (h.2 k hs) e

theorem starts_at (h : Per f p) (k : Nat) : Starts f k ↔ PeriodFrom f k p := by
  obtain ⟨hp,a,ha⟩ := h
  constructor
  · rintro ⟨q,hq,he⟩ n hn
    have h1 := period_multiple he n hn a
    have h2 := period_multiple he (n+p) (by omega) a
    have h3 := Nat.le_mul_of_pos_right a hq
    rw [h1,h2,show n+p+a*q=n+a*q+p by omega]
    exact ha _ (by omega)
  · exact fun he => ⟨p,hp,he⟩

theorem late_witness (h : Per f p) (k : Nat) :
    Late f k ↔ ∃ n, k≤n ∧ f n≠f (n+p) := by
  rw [Late,starts_at h]
  constructor
  · intro e
    exact Classical.byContradiction fun hn => e fun n hk =>
      Classical.byContradiction fun he => hn ⟨n,hk,he⟩
  · exact fun ⟨n,hk,he⟩ e => he (e n hk)

theorem late_diff {u v : Nat → Prop} {T : Nat} (hp : 0<p)
    (hu : PeriodFrom u 0 p) (hv : Per v p) (h : (size (diff u v T)).finite)
    (k : Nat) : Late v k ↔ ∃ n, diff u v k n := by
  rw [Late,starts_at hv]
  constructor
  · intro e
    apply Classical.byContradiction
    intro hd
    have he (i : Nat) (hi : k≤i) : u i=v i := propext
      (Classical.byContradiction (fun q => hd ⟨i,hi,q⟩))
    exact e (fun n hn => (he n hn).symm.trans
      ((hu n (Nat.zero_le _)).trans (he _ (by omega))))
  · rintro ⟨n,hn,he⟩ e
    exact he (coincide hp hp hu e h (Nat.zero_le _) hn)

def OnsetSet (G : Family) (z : Bits) :=
  Late (Loss (SG G (Transducer.base z))) (Transducer.stageNo z)

theorem coded_onset (G : Family) (w : Bits) (k : Nat) :
    OnsetSet G (pair w (num k)) ↔ Late (Loss (SG G w)) k := by
  rw [OnsetSet,(Transducer.decode_arg w k).1,(Transducer.decode_arg w k).2]

variable {G : Family}

theorem onset_ce (he : Emits G) (hp : ∀ w, Per (Loss (SG G w)) p) :
    Transducer.SigmaOne (OnsetSet G) := by
  let a := fun z i => decide (SG G (Transducer.base z) i=0)
  let b := fun z n => decide (Transducer.stageNo z≤n) && !decide (a z n=a z (n+p))
  refine checked_one.mpr ⟨b,?_,?_⟩
  · intro X C w n hw hn
    obtain ⟨hu,hk⟩ := Transducer.fields hw
    have x : Gets C (fun y => a (w y) (n y)) := (he.sg hu hn).equals (numer _ 0)
    have y : Gets C (fun t => a (w t) (n t+p)) :=
      (he.sg hu (hn.add (numer _ p))).equals (numer _ 0)
    exact (hk.le hn).conj (x.equals y).bool.neg
  · intro z
    rw [OnsetSet,late_witness (hp _)]
    apply exists_congr
    intro n
    simp only [b,a,Loss,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true',
      decide_eq_false_iff_not,decide_eq_decide,Ne]
    exact and_congr_right' (not_congr ⟨Iff.of_eq,propext⟩)

/-- A check on any bounded interval. The order of endpoints need not
be given in advance: if hi ≤ lo no discrepancy is detected. -/
def seek (b : Test) (x : Bits) (lo hi : Nat) :=
  (List.range hi).any (fun n => decide (lo≤n) && b x n)

theorem seek_ready {b : Test} (hb : Checks b) {X : Type} {C : Context X}
    {w : X → Bits} {lo hi : X → Nat} (hw : Computes C w)
    (hl : Number C lo) (hh : Number C hi) :
    Boolean C (fun x => seek b (w x) (lo x) (hi x)) := by
  have hh' : Gets C hi := hh
  have hl' : Gets C lo := hl
  apply hh'.range.any (fun x n => decide (lo x≤n) && b (w x) n)
  intro Y D u e n hn
  exact ((hl'.weaken e).nat.le hn.nat).conj (hb (hw.weaken e) hn.nat)

theorem seek_iff (b : Test) (x : Bits) (lo hi : Nat) :
    seek b x lo hi=true ↔ ∃ n, n<hi ∧ lo≤n ∧ b x n=true := by
  simp [seek]

end Moving
