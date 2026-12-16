import MovingFeedArc

/-! Complete the tape-level read of one more bit. The scan stops at
the first byte not yet fully read. It marks that byte only on its last
bit and overwrites exactly cell zero of the work track on return. -/
namespace Moving.Feed
open StopOctal Binary Listed

variable (T : Program) (L n : Nat) (w : Int → Fin T.a)

theorem passive (u v : State T) (x y : Int) (t : Int → Symbol T)
    (m : Tape.Move) (he : instruction T u (t x)=(v,t x,m))
    (hx : x+Tape.delta m=y) :
    step T ⟨u,x,t⟩=⟨v,y,t⟩ := by
  change Single.act ⟨u,x,t⟩ (instruction T u (t x))=_
  rw [he,Single.act]
  simp only [put_same,hx]

def search (i : Nat) : Config T := ⟨(clock n,.seek),i,zip T L n w⟩
def returning (i : Nat) : Config T :=
  ⟨(clock n,.back (digit L n)),i,zip T L (n+1) w⟩

theorem seek_step (i : Nat) (hi : i<page n) :
    step T (search T L n w i)=search T L n w (i+1) := by
  apply passive T _ _ _ _ _ .right
  · have hb : (mark L n (i:Int)).2.1=true := by
      by_cases hz : i=0
      · subst i;rfl
      · simp [mark,hz,show ¬ (i:Int)<0 by omega,hi]
    have H : ∀ (z : Fin T.a) (t : Tag), t.2.1=true →
        instruction T (clock n,.seek) (z,t)=((clock n,.seek),(z,t),.right) := by
      rintro z ⟨a,b,u⟩ e
      change b=true at e
      subst b;rfl
    exact H _ _ hb
  · simp [Tape.delta]

theorem search_arc (i : Nat) (hi : i≤page n) :
    Arc (search T L n w 0) (search T L n w i) := by
  induction i with
  | zero => exact Arc.same _
  | succ i ih =>
    exact (ih (by omega)).trans (Arc.one (fun _ => rfl) (seek_step T L n w i hi))

theorem page_mark : mark L n (page n)=(false,false,data L (page n)) := by
  have h : 0<page n := Nat.succ_pos _
  simp [mark,Nat.ne_of_gt h,show ¬ (page n:Int)<0 by omega]

theorem turn_mark : mark L (n+1) (page n)=(false,decide ((clock n).val%8=7),data L (page n)) := by
  have h : 0<page n := Nat.succ_pos _
  have e : page n<page (n+1) ↔ (clock n).val%8=7 := by
    unfold page clock
    simp only
    omega
  simp [mark,Nat.ne_of_gt h,show ¬ (page n:Int)<0 by omega,e]

theorem elsewhere (x : Int) (h : x≠(page n:Int)) :
    mark L n x=mark L (n+1) x := by
  have e : x<(page n:Int) ↔ x<(page (n+1):Int) := by
    unfold page at *
    omega
  simp only [mark,e]

theorem scanned :
    step T (search T L n w (page n))=returning T L n w (n/8) := by
  let t := zip T L n w
  have he : instruction T (clock n,.seek) (t (page n)) =
      ((clock n,.back (digit L n)),(w (page n),mark L (n+1) (page n)),.left) := by
    simp only [t,zip,page_mark,turn_mark,instruction,ite_false,Bool.false_eq_true,clock_slot]
    rfl
  have hw : put t (page n) (w (page n),mark L (n+1) (page n))=zip T L (n+1) w := by
    funext i
    by_cases e : i=(page n:Int)
    · subst i;simp [put,zip]
    · simp only [put,e,ite_false,t,zip,elsewhere L n i e]
  change Single.act ⟨(clock n,.seek),page n,t⟩
    (instruction T (clock n,.seek) (t (page n)))=_
  rw [he,Single.act]
  simp only [hw,returning,Tape.delta]
  congr 1
  unfold page
  omega

theorem return_step (i : Nat) :
    step T (returning T L n w (i+1))=returning T L n w i := by
  apply passive T _ _ _ _ _ .left
  · simp [zip,instruction,mark,show (i:Int)+1≠0 by omega,show ¬ (i:Int)+1<0 by omega]
  · simp [Tape.delta];omega

theorem return_arc (i : Nat) :
    Arc (returning T L n w i) (returning T L n w 0) := by
  induction i with
  | zero => exact Arc.same _
  | succ i ih => exact (Arc.one (fun _ => rfl) (return_step T L n w i)).trans ih

def core (c : Tape.Config T.q T.a) : Config T :=
  ⟨(clock n,.cpu c.state),c.head,zip T L (n+1) c.tape⟩

theorem load (z : Fin T.a) :
    step T (returning T L n (ready T (word L n) z) 0) =
      core T L n (Partial.initial T.control.spec (T.input (word L (n+1)))) := by
  change Single.act _ _=_
  simp only [Single.act,instruction,returning,zip,mark,home,ite_true,Tape.delta,
    Int.natCast_zero,Int.add_zero]
  change Single.Conf.mk (clock n,Mode.cpu T.control.spec.start) 0
    (put (zip T L (n+1) (ready T (word L n) z)) 0
    (Transducer.symbol T (digit L n),home))=_
  rw [overwrite]
  rfl

theorem begin_round (z : Fin T.a) :
    Arc (search T L n (ready T (word L n) z) 0)
      (core T L n (Partial.initial T.control.spec (T.input (word L (n+1))))) :=
  (search_arc T L n _ (page n) (Nat.le_refl _)).trans
    ((Arc.one (fun _ => rfl) (scanned T L n _)).trans
      ((return_arc T L n _ (n/8)).trans (Arc.one (fun _ => rfl) (load T L n z))))

end Moving.Feed
