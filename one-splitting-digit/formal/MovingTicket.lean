import MovingRegistry

/-! Soundness and completeness of the single universal ticket stream.
No program decoding is needed on the input side: every candidate
contains its own a and x, which are checked by recomputing the pairing. -/
namespace Moving.Registry
open StopOctal Binary Effective
open StopOctal.Second.Universal (unrank unrank_rank rank_unrank)

def names (p : Test) (a : Nat) (P : Plan) :=
  ∀ y, (∃ t, p (pair (unrank a) y) t=true) ↔ Tickets P y
def source (a : Nat) (w : Bits) := unrank (code a (rankBits w))

variable {p : Test} {a n : Nat} {P : Plan} {w : Bits}

theorem sound (h : names p a P) (e : grant p (source a w) n=true) :
    ∃ i, request p left (source a w) n=P.U.fn w i ∧
        request p right (source a w) n=P.V.fn w i ∧
        (0<flag (contents n) → P.stop w i=true) := by
  obtain ⟨hz,hq⟩ := Bool.and_eq_true _ _ |>.mp e
  have eq := of_decide_eq_true hz
  rw [source,rank_unrank] at eq
  obtain ⟨ha,hw⟩ := code_unique eq
  have ew : w=data (contents n) := by
    have he := congrArg unrank hw
    rwa [unrank_rank,unrank_rank] at he
  rw [←ha] at hq
  obtain ⟨i,h1,h2,h3⟩ := (h _).mp ⟨witness n,hq⟩
  rw [←ew] at h1 h2 h3
  exact ⟨i,by rw [request,ite_eq_left e,h1],by rw [request,ite_eq_left e,h2],h3⟩

theorem complete (h : names p a P) (w : Bits) (i : Nat) :
    ∃ n, grant p (source a w) n=true ∧
        request p left (source a w) n=P.U.fn w i ∧
        request p right (source a w) n=P.V.fn w i ∧
        (P.stop w i=true → 0<flag (contents n)) := by
  let b := if P.stop w i then 1 else 0
  let y := payload w (P.U.fn w i) (P.V.fn w i) b
  obtain ⟨hw,hl,hr,hb⟩ := fields_ok w (P.U.fn w i) (P.V.fn w i) b
  have hu : Tickets P y := by
    refine ⟨i,?_⟩
    simp only [Stamp,y,hw,hl,hr,hb,true_and]
    unfold b
    split <;> simp_all
  obtain ⟨t,ht⟩ := (h y).mpr hu
  obtain ⟨n,ha,hy,hk⟩ := encode a y t
  have he : grant p (source a w) n=true := by
    rw [grant,ha,hy,hk,source,rank_unrank,ht,show data y=w from hw]
    simp
  refine ⟨n,he,?_,?_,?_⟩
  · rw [request,ite_eq_left he,hy];exact hl
  · rw [request,ite_eq_left he,hy];exact hr
  · intro q
    rw [hy,show flag y=b from hb]
    simp [b,q]

theorem stop (h : names p a P) (w : Bits) :
    (∃ t, kill p (source a w) t=true) ↔ P.halt w := by
  constructor
  · rintro ⟨t,ht⟩
    simp only [kill,Bool.and_eq_true] at ht
    obtain ⟨j,_,_,hj⟩ := sound h ht.1.2
    exact ⟨j,hj (of_decide_eq_true ht.2)⟩
  · rintro ⟨t,ht⟩
    obtain ⟨n,hn,_,_,hg⟩ := complete h w t
    exact ⟨n+1,by simp [kill,hn,hg ht]⟩

/-- The locking time may be different from the source's. It suffices
that a terminal ticket certifies the final level of this counter. -/
theorem max_lock {test : Test} {f : NatFn} {Z : Counter} {z : Bits}
    (ht : Checks test) (hf : Ready f) (hz : test z 0=false)
    (safe : ∀ n, (Z.total w).has (f z n))
    (full : ∀ i, ∃ n, f z n=Z.fn w i)
    (endmark : ∀ n, test z (n+1)=true → Z.total w=Count.of (f z n)) :
    ((peaks f hf).locked test ht).total z=Z.total w := by
  apply Count.ext
  intro k
  constructor
  · rintro ⟨t,hs⟩
    have hh : (Count.sup (f z)).has k := (Count.sup _).down hs
      (peak_le (f z) (cut test z t))
    obtain ⟨i,hi⟩ := hh
    exact (Z.total _).down hi (safe i)
  · rintro ⟨i,hi⟩
    obtain ⟨n,hn⟩ := full i
    refine ⟨n+1,?_⟩
    change k≤peak (f z) (cut test z (n+1))
    rcases Cut.current test z (n+1) with eq|e
    · rw [eq]; exact Nat.le_trans (Nat.le_trans hi (Nat.le_of_eq hn.symm)) (peak_gt _ (Nat.lt_succ_self _))
    · cases eq : cut test z (n+1) with
      | zero => rw [eq,hz] at e;contradiction
      | succ t =>
        rw [eq] at e
        have yes : (Z.total w).has k := ⟨i,hi⟩
        rw [endmark t e] at yes
        exact Nat.le_trans (show k≤f z t from yes) (peak_gt _ (Nat.lt_succ_self _))

theorem equal (hc : Checks p) (h : names p a P) (w : Bits) :
    (registry p hc).stats (source a w)=P.stats w := by
  have h0 : kill p (source a w) 0=false := by simp [kill]
  have fin (n : Nat) (e : kill p (source a w) (n+1)=true) :
      P.U.total w=Count.of (request p left (source a w) n) ∧
      P.V.total w=Count.of (request p right (source a w) n) := by
    simp only [kill,Nat.add_sub_cancel,Bool.and_eq_true] at e
    obtain ⟨i,h1,h2,hs⟩ := sound h e.1.2
    have ht := hs (of_decide_eq_true e.2)
    rw [h1,h2]
    exact ⟨P.records.frozen _ ht,P.deletions.frozen _ ht⟩
  refine Serial.same_stats (stop h w) ?_ ?_
  · apply max_lock (kill_ready hc) (request_ready hc ready_l) h0
      (Z:=P.U) (w:=w) _ _ (fun n e => (fin n e).1)
    · intro n
      by_cases e : grant p (source a w) n=true
      · obtain ⟨i,hi,_⟩ := sound h e
        exact ⟨i,Nat.le_of_eq hi⟩
      · rw [request,ite_eq_right e];exact Count.zero _
    · intro i
      obtain ⟨n,_,hn,_⟩ := complete h w i
      exact ⟨n,hn⟩
  · apply max_lock (kill_ready hc) (request_ready hc ready_r) h0
      (Z:=P.V) (w:=w) _ _ (fun n e => (fin n e).2)
    · intro n
      by_cases e : grant p (source a w) n=true
      · obtain ⟨i,_,hi,_⟩ := sound h e
        exact ⟨i,Nat.le_of_eq hi⟩
      · rw [request,ite_eq_right e];exact Count.zero _
    · intro i
      obtain ⟨n,_,_,hn,_⟩ := complete h w i
      exact ⟨n,hn⟩

end Moving.Registry
