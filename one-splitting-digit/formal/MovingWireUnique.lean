import MovingWireTag

/-! No incidental directed contacts. Only primary T indices may feed a
simple wire; the master index is never a T, and auxiliary raise indices
are never primary. These restrictions are used in the two collisions
left open by the coarse test. -/
namespace Moving.Addr
open Moving.Catalogue
variable {n i j : Nat} {a b v w : Mark}

inductive Lead (n : Nat) : Mark → Mark → Prop
  | seed (i : Nat) : Lead n (.Y i) (.X 1)
  | reveal (i : Nat) : Lead n (.X i) (.U i)
  | simple (i j : Nat) (hp : Primary n j) : Lead n (.Y i) (.T j)
  | sum (i j k : Nat) : Lead n (.Y i) (.B j k)
  | first : Lead n (.R true) (.S false)
  | second : Lead n (.S true) (.R false)

def yProbe : Atom → Int
  | .Y i => i
  | _ => 0

def xProbe : Atom → Int
  | .X i => i
  | _ => 0

def evalMark (n : Nat) (z : Mark) (f : Atom → Int) := (z.recipe n).eval f

def Match (n : Nat) (v w a b : Mark) :=
  ∀ f : Atom → Int, evalMark n v f-evalMark n w f=evalMark n a f-evalMark n b f

theorem Match.flip (h : Match n v w a b) : Match n w v b a := by
  intro f; have := h f;omega

theorem Match.stamped (h : Match n v w a b) :
    stamp n v-stamp n w=stamp n a-stamp n b := h fingerprint

theorem Match.cancel (hn : 15≤n) (hw : w.valid n) (hb : b.valid n)
    (wn : w≠.N) (bn : b≠.N) (hm : Match n a w a b) : w=b := by
  have he : (fun f => (w.recipe n).eval f) = (fun f => (b.recipe n).eval f) := by
    funext f
    change evalMark n w f=evalMark n b f
    have := hm f;omega
  rw [←regular_eq w wn,←regular_eq b bn,←recover_mark hn w hw,←recover_mark hn b hb,he]

theorem match_of_column (hn : 15≤n) (ha : a.valid n) (hb : b.valid n)
    (hv : v.valid n) (hw : w.valid n)
    (h : (v.addr n-w.addr n)%R (ell n)=(a.addr n-b.addr n)%R (ell n)) :
    Match n v w a b := by
  have small : ∀ x y : Mark, (x.recipe n-y.recipe n).size≤31 := by
    intro x y
    change (x.recipe n).size+(y.recipe n).size≤31
    have := x.small n; have := y.small n;omega
  have hvw : (v.recipe n-w.recipe n).valid n := ⟨v.good hn hv,w.good hn hw⟩
  have hab : (a.recipe n-b.recipe n).valid n := ⟨a.good hn ha,b.good hn hb⟩
  have hc := (Term.column hn hvw hab (small v w) (small a b)).mp h
  exact Term.same_eval hn hvw hab hc

theorem no_split_difference (hn : 15≤n) (hv : v.valid n) (hw : w.valid n) :
    (v.addr n-w.addr n)%R (ell n) ≠ split n%R (ell n) := by
  intro h
  have small : (v.recipe n-w.recipe n).size≤31 := by
    change (v.recipe n).size+(w.recipe n).size≤31
    have := v.small n; have := w.small n;omega
  have hvw : (v.recipe n-w.recipe n).valid n := ⟨v.good hn hv,w.good hn hw⟩
  have ha : Term.valid n (.point .split) := trivial
  have hc := (Term.column hn hvw ha small (of_decide_eq_true rfl)).mp h
  exact split_filter n v w (Term.same_eval hn hvw ha hc fingerprint)

theorem Match.seed (hm : Match n v w (.Y i) (.X 1)) (hw : w.valid n) :
    v=.Y i ∧ w=.X 1 := by
  have hs : stamp n v-stamp n w= -1008 := hm.stamped
  rcases stamp_seed hs with ⟨z,u,rfl,rfl⟩ | ⟨z,u,rfl,rfl⟩
  · have a := hm xProbe; have b := hm yProbe
    change 0-(u:Int)=0-1 at a
    change (z:Int)-0=(i:Int)-0 at b
    exact ⟨congrArg Mark.Y (by omega),congrArg Mark.X (by omega)⟩
  · have a := hm xProbe
    change 0-(u:Int)=0-1 at a
    change u<n ∧ u≠1 at hw
    omega

theorem Match.reveal (hm : Match n v w (.X i) (.U i)) :
    v=.X i ∧ w=.U i := by
  have hs : stamp n v-stamp n w=755 := hm.stamped
  obtain ⟨z,u,rfl,rfl⟩ := stamp_reveal hs
  have a := hm xProbe; have b := hm yProbe
  change (z:Int)-0=(i:Int)-0 at a
  change 0-(u:Int)=0-(i:Int) at b
  exact ⟨congrArg Mark.X (by omega),congrArg Mark.U (by omega)⟩

theorem Match.simple (hn : 15≤n) (odd : n%2=1)
    (hm : Match n v w (.Y i) (.T j)) (hp : Primary n j) :
    v=.Y i ∧ w=.T j := by
  have hs : stamp n v-stamp n w= -1261 := hm.stamped
  rcases stamp_simple hs with ⟨z,u,rfl,rfl⟩ | ⟨z,u,rfl,rfl⟩
  · have a := hm xProbe; have b := hm yProbe
    change 0-(u:Int)=0-(j:Int) at a
    change (z:Int)-0=(i:Int)-0 at b
    exact ⟨congrArg Mark.Y (by omega),congrArg Mark.T (by omega)⟩
  · have a := hm xProbe
    change 0-(chosen n u:Int)=0-(j:Int) at a
    unfold Primary at hp;unfold chosen at a
    split at a <;> omega

theorem Match.sum (hn : 15≤n) {k : Nat}
    (hm : Match n v w (.Y i) (.B j k)) (hb : Mark.valid n (.B j k)) (hw : w.valid n) :
    v=.Y i ∧ w=.B j k := by
  have hs : stamp n v-stamp n w= -2254 := hm.stamped
  obtain ⟨z,u,t,rfl,rfl⟩ := stamp_sum hs
  have b := hm yProbe
  change (z:Int)-0=(i:Int)-0 at b
  have hz : z=i := by omega
  subst z
  exact ⟨rfl,Match.cancel hn hw hb (by simp) (by simp) hm⟩

theorem choice_injective (hn : 15≤n) {i j : Bool} (h : chosen n i=chosen n j) : i=j := by
  cases i <;> cases j <;> first | rfl | simp [chosen] at h;omega

theorem Match.terminal (hn : 15≤n) {k l : Bool}
    (hm : Match n v w (.R k) (.S l)) : v=.R k ∧ w=.S l := by
  have hs : stamp n v-stamp n w= -564 := hm.stamped
  obtain ⟨z,u,rfl,rfl⟩ := stamp_terminal hs
  have a := hm xProbe;have b := hm yProbe
  change 0-(chosen n u:Int)=0-(chosen n l:Int) at a
  change (chosen n z:Int)-0=(chosen n k:Int)-0 at b
  exact ⟨congrArg Mark.R (choice_injective hn (by omega)),
         congrArg Mark.S (choice_injective hn (by omega))⟩

theorem Lead.unique (hn : 15≤n) (odd : n%2=1) (hab : Lead n a b)
    (ha : a.valid n) (hb : b.valid n) (hv : v.valid n) (hw : w.valid n)
    (h : (v.addr n-w.addr n)%R (ell n)=(a.addr n-b.addr n)%R (ell n)) :
    v=a ∧ w=b := by
  have hh := match_of_column hn ha hb hv hw h
  cases hab with
  | seed _ => exact hh.seed hw
  | reveal _ => exact hh.reveal
  | simple _ _ hp => exact hh.simple hn odd hp
  | sum _ _ _ => exact hh.sum hn hb hw
  | first => exact hh.terminal hn
  | second => exact And.symm (hh.flip.terminal hn)


end Moving.Addr
