import MovingDemandRoles

/-! Check arbitrary demands by the role-independent linear functional χ.
The hexadecimal integer is the characteristic bit mask of the even
classes tested as colour zero; it has no role in any octal move. -/
namespace Moving.Addr.Demand
open Moving.Catalogue
variable {n : Nat} {x y z : Mark}

def white : Nat := 0x108000004000000000000000000000000008004000000000000000000000008400000000000000000000000000000000000000000000000000000000000000000000000000c000000000000000000000000000000000000000000020000000401000004000000000000000000000800400000000000100000000000000000000300000000000001000000000000000000000000000000000000000000000003180200000001800000000000000020080000000000000000000000000001080000000000000000000000000000000140000000000002000000000000000000000000000802000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000100000000000000000000001020000000000000000000008080000000000000000000004000100100000000000000000000000000000000200000100000c200000000000080100000000000000000000000000000000000000800000000000000000000000001000000001800000000000000000000000000000000000000800000000000000000000000001000000000000000000000000004200000000000000000000000000000000000000000000000000000043000000000000000000000000000000000000000000000000000000001021000000000400000000000000001000000000000210000000000000000000000000000000000000000000000000000000001000000000000040000000c000000000000000000000000000000000000008000000000000000000004000000000000000002000000000000000000000000040000021000000000400000000000000040000000000000000000000000000000000000000000200000000000000000000002000000000000000000000000000000000000000000000010000000000000100000000000030000000000000004000000000000000000000000000000000002000000000000020010000000000000000000000004000000000000000000000000000000000000000000000000000000060000000000000000004200000400000000000000002000000000010000000000000000000000000000000021000000000006200000000000000000000000000000000000000000000000000000000000002004

def value (t : Int) := if white.testBit (t%6959).toNat then (0:Int) else 2

def Fits (p h t c : Int) :=
  0≤c ∧ c≤3 ∧ p%2=c%2 ∧ t%6959≠0 ∧
  (c%2=1 → 10000*(c/2)<h%20000 ∧ h%20000<10000*(c/2+1)) ∧
  (c%2=0 → c=value t)

instance (p h t c : Int) : Decidable (Fits p h t c) := by
  unfold Fits;infer_instance

variable {p h t c d : Int}

theorem Fits.unique (a : Fits p h t c) (b : Fits p h t d) : c=d := by
  unfold Fits at *
  omega

theorem Fits.relabel {q : Int} (a : Fits p h t c) (b : q%2=p%2) :
    Fits q h t c := ⟨a.1,a.2.1,b.trans a.2.2.1,a.2.2.2⟩

def Safe (n : Nat) (v : List Int) (c : Int) :=
  ∃ t : Term, t.valid n ∧ t.size≤31 ∧ coords n t=v ∧
    Fits (t.eval Atom.parity) (t.eval (Atom.phase n)) (t.eval (χ n)) c

theorem goals_of_safe (hn : 15≤n) {ask : List Int → Int → Prop}
    (hs : ∀ v c, ask v c → Safe n v c) : Goals (board n) (ell n) ask where
  len := by
    intro v c hw
    obtain ⟨t,ht,_,rfl,_⟩ := hs v c hw
    exact (Term.coords_bound hn ht).1
  small := by
    intro v c hw
    obtain ⟨t,ht,hl,rfl,_⟩ := hs v c hw
    exact Nat.le_trans (Term.coords_bound hn ht).2 hl
  nonzero := by
    intro v c hw e
    obtain ⟨t,ht,_,rfl,hf⟩ := hs v c hw
    have hq := dot_of_null e (deck n (χ n))
    rw [Term.dot_eval hn ht] at hq
    exact hf.2.2.2.1 (by rw [hq]; decide)
  range := by
    intro v c hw
    obtain ⟨_,_,_,_,hf⟩ := hs v c hw
    exact ⟨hf.1,hf.2.1⟩
  sign := by
    intro v c hw
    obtain ⟨t,ht,_,rfl,hf⟩ := hs v c hw
    change dot _ (deck n Atom.parity)%2=_
    rw [Term.dot_eval hn ht]
    exact hf.2.2.1
  phase := by
    intro v c hw hy
    obtain ⟨t,ht,_,rfl,hf⟩ := hs v c hw
    change 10000*(c/2)<dot _ (deck n (Atom.phase n))%20000 ∧
      dot _ (deck n (Atom.phase n))%20000<_
    rw [Term.dot_eval hn ht]
    exact hf.2.2.2.2.1 hy
  consistent := by
    intro v c d hc hd
    obtain ⟨t,ht,_,rfl,hf⟩ := hs v c hc
    obtain ⟨u,hu,_,he,hg⟩ := hs _ d hd
    have heq := Term.same_eval hn hu ht he
    rw [heq,heq,heq] at hg
    exact hf.unique hg

theorem accepted (a : Role) : 
    Fits (info a).base (info a).phi (info a).test (info a).base := by
  cases a <;> decide +kernel

theorem safe_asks (hn : 15≤n) (ho : n%2=1) {v : List Int} (h : asks n v c) :
    Safe n v c := by
  obtain ⟨z,hz,rfl,rfl⟩ := h
  refine ⟨z.recipe n,z.good hn hz,Nat.le_trans (z.small n) (by decide),rfl,?_⟩
  obtain ⟨a,b,e⟩ := reads hn ho hz
  change Fits _ (z.lowPhase n) _ _
  rw [a,b,e]
  exact (accepted (role n z)).relabel ((z.ground_parity n).trans (by rw [e]))


def pair (n : Nat) (up : Bool) (x y : Mark) :=
  if up then x.recipe n+y.recipe n+Term.point .split
  else x.recipe n-y.recipe n-Term.point .split

def combine (up : Bool) (a b : Int) : Int :=
  if up then a+b+15000 else a-b-15000

def FitsPair (up : Bool) (a b : Role) (c : Int) :=
  Fits ((info a).base+(info b).base+1)
    (combine up (info a).phi (info b).phi)
    (combine up (info a).test (info b).test) c

instance (up : Bool) (a b : Role) (c : Int) : Decidable (FitsPair up a b c) := by
  unfold FitsPair; infer_instance

theorem safe_pair (hn : 15≤n) (ho : n%2=1) (hx : x.valid n) (hy : y.valid n)
    {up : Bool} (ha : FitsPair up (role n x) (role n y) c) :
    Safe n (coords n (pair n up x y)) c := by
  have h : (pair n up x y).valid n := by
    cases up <;> exact ⟨⟨x.good hn hx,y.good hn hy⟩,trivial⟩
  have hl : (pair n up x y).size≤31 := by
    have := x.small n; have := y.small n
    cases up <;> change (x.recipe n).size+(y.recipe n).size+1≤31 <;> omega
  refine ⟨_,h,hl,rfl,?_⟩
  obtain ⟨px,tx,ex⟩ := reads hn ho hx
  obtain ⟨py,ty,ey⟩ := reads hn ho hy
  have sx := x.ground_parity n
  have sy := y.ground_parity n
  rw [ex] at sx; rw [ey] at sy
  unfold Mark.parity at sx sy
  unfold Mark.lowPhase at px py
  apply Fits.relabel (p := (info (role n x)).base+(info (role n y)).base+1)
  · unfold FitsPair at ha
    rw [←px,←py,←tx,←ty] at ha
    cases up <;> exact ha
  · cases up
    · change ((x.recipe n).eval Atom.parity-(y.recipe n).eval Atom.parity-1)%2=_
      omega
    · change ((x.recipe n).eval Atom.parity+(y.recipe n).eval Atom.parity+1)%2=_
      omega

open Moving.AddressBook

theorem safe_requests (hn : 15≤n) (ho : n%2=1) {v : List Int} (h : requests n v c) :
    Safe n v c := by
  obtain ⟨a,b,q,u,rfl,rfl⟩ := h
  exact safe_pair hn ho (tip_valid n a b) (tip_valid n q u) (up := false)
    (by cases a <;> cases b <;> cases q <;> cases u <;> simp [tip,role] <;> decide +kernel)

theorem safe_basic (hn : 15≤n) (ho : n%2=1) {v : List Int} (h : basic n v c) :
    Safe n v c := h.elim (safe_asks hn ho) (safe_requests hn ho)

end Moving.Addr.Demand
