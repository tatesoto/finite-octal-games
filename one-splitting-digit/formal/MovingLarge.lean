import MovingTags

/-! Infinitely many violations for every effective candidate onset
bound. The theorem even allows bounds computed from the input, not
just from the terminal digit position. -/
namespace Moving.Degrees
open StopOctal Binary Effective
open StopOctal.Second.Universal (unrank unrank_rank)

variable {α : Type} {f : Bits → Nat → α} {C : Bits → Nat}

def OftenLate (f : Bits → Nat → α) :=
  ∀ B : Bits → Nat, Scalar B → ∀ M, ∃ w i, M≤rankBits w ∧ Onset (f w) i ∧ B w<i

theorem lower_bound (notco : ¬Transducer.SigmaOne (fun w => ¬EP (f w)))
    (pos : ∀ w, 0<C w) (hp : ∀ w, EP (f w) → Per (f w) (C w))
    {m : Test} (hn : Checks m) (hm : ∀ w t, m w t=true ↔ f w t≠f w (t+C w)) :
    OftenLate f := by
  intro B hb M
  apply Classical.byContradiction
  intro h
  have init (w : Bits) (hM : M≤rankBits w) (e : EP (f w)) : Starts (f w) (B w) := by
    obtain ⟨i,hi⟩ := earliest e
    exact Classical.byContradiction fun neg => h ⟨w,i,hM,hi,(hi.after _).mp neg⟩
  have outside (w : Bits) (hM : M≤rankBits w) :
      ¬EP (f w) ↔ ∃ n, B w≤n ∧ m w n=true := by
    constructor
    · intro he
      apply Classical.byContradiction
      intro h1
      have hper : PeriodFrom (f w) (B w) (C w) := fun n hn =>
        Classical.byContradiction fun h2 => h1 ⟨n,hn,(hm w n).mpr h2⟩
      exact he ⟨B w,C w,pos w,hper⟩
    · rintro ⟨n,hb',he⟩ ep
      exact ((hm w n).mp he) ((starts_at (hp w ep) _).mp (init w hM ep) n hb')
  obtain ⟨a,ha,he⟩ := Reference.table (fun i => ¬EP (f (unrank i))) M
  let test : Test := fun w n =>
    if decide (rankBits w<M) then a (rankBits w) else decide (B w ≤ n) && m w n
  apply notco
  apply checked_one.mpr
  refine ⟨test,?_,fun w => ?_⟩
  · intro X D w n hw ht
    exact Boolean.ite bit (u:=fun x => a (rankBits (w x)))
      (v:=fun x => decide (B (w x)≤n x) && m (w x) (n x))
      (hw.rank.lt (numer _ M)) (ha hw hw.rank) ((hb hw).le ht |>.conj (hn hw ht))
  · by_cases lt : rankBits w<M
    · simp only [test,decide_eq_true_eq,ite_eq_left lt,exists_const,he _ lt,unrank_rank]
    · simp only [test,decide_eq_true_eq,ite_eq_right lt,Bool.and_eq_true]
      exact outside w (by omega)

theorem sg_often {G : Family} (he : Emits G)
    (notco : ¬Transducer.SigmaOne (fun w => ¬EP (SG G w)))
    (hc : Scalar C) (pos : ∀ w, 0<C w)
    (hp : ∀ w, EP (SG G w) → Per (SG G w) (C w)) : OftenLate (SG G) := by
  apply lower_bound (m:=fun w t => !decide (SG G w t=SG G w (t+C w))) notco pos hp
  · exact fun hw ht => ((he.sg hw ht).equals (he.sg hw (ht.add (hc hw)))).neg
  · intro w t; simp

theorem loss_often {G : Family} {c : Nat} (he : Emits G)
    (notco : ¬Transducer.SigmaOne (fun w => ¬EP (Loss (SG G w))))
    (pos : 0<c) (hp : ∀ w, EP (Loss (SG G w)) → Per (Loss (SG G w)) c) :
    OftenLate (fun w => Loss (SG G w)) := by
  apply lower_bound (C:=fun _ => c) (m:=fun w t =>
      !decide (decide (SG G w t=0)=decide (SG G w (t+c)=0))) notco (fun _ => pos) hp
  · intro X D w t hw ht
    have l : Gets D (fun x => decide (SG G (w x) (t x)=0)) :=
      (he.sg hw ht).equals (numer D 0)
    have r : Gets D (fun x => decide (SG G (w x) (t x+c)=0)) :=
      (he.sg hw (ht.add (numer _ c))).equals (numer D 0)
    exact (l.equals r).bool.neg
  · intro w t
    simp only [Loss,Ne,Bool.not_eq_true',decide_eq_false_iff_not,decide_eq_decide]
    exact not_congr ⟨propext,Iff.of_eq⟩

theorem complete_progression {L : Line} {E : Nat → Stats} (h : Physical L E)
    (u : Universal E) :
    ∃ a, allComplete (L.family (code a)) ∧ OftenLate (SG (L.family (code a))) ∧
      OftenLate (fun w => Loss (SG (L.family (code a)) w)) := by
  obtain ⟨a,ha⟩ := joint_complete (h.implements u)
  let P (w : Bits) := L.a.period (L.s (code a (rankBits w)))
  have hP : Scalar P := by
    intro X D w hw
    have hf := (L.physical a).2.1.ready hw.rank
    exact (numer D L.a.C).mul (hf.mul hf.inc)
  have pos (w : Bits) : 0<P w := Nat.mul_pos L.a.pos
    (Nat.mul_pos (L.a.frame _).1 (Nat.succ_pos _))
  have he := L.emit (code_affine a)
  exact ⟨a,ha,sg_often he ha.1.2.1 hP pos (fun w ep =>
    ((h.events (code a (rankBits w))).least_sg ep).1),
    loss_often he ha.2.2.2.2.2.1 L.a.pos (fun w ep =>
    ((h.events (code a (rankBits w))).least_loss ep).1)⟩

theorem OftenLate.position (h : OftenLate f) (L : Line) (a : Nat)
    (b : Nat → Nat) (hb : ∀ {X : Type} {D : Context X} {n : X → Nat},
      Number D n → Number D (fun x => b (n x))) (M : Nat) :
    ∃ w i, M≤rankBits w ∧ Onset (f w) i ∧ b (L.pos (code a (rankBits w)))<i :=
  h _ (fun hw => hb ((L.physical a).1.ready hw.rank)) M

end Moving.Degrees
