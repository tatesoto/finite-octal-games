import MovingDemands
import MovingTerminalOracle

/-! Concrete consequences of the full Appendix C request certificate. -/
namespace Moving.Addr.Demand
open Moving.Catalogue
variable {n : Nat} {x y z : Mark}

def J (n : Nat) := flips (board n) (ell n) (all_asks n)
noncomputable def color (n : Nat) := bg (ell n) (J n)

theorem palette (hn : 15≤n) (ho : n%2=1) :
    J n 4 ∧ ¬J n 2 ∧ (∀ r, J n r → r%2=0) :=
  ⟨.inl rfl,(goals hn ho).two,fun _ h => (goals hn ho).even h⟩

theorem real (hn : 15≤n) (ho : n%2=1) {t : Term} (ht : t.valid n) {c : Int}
    (h : all_asks n (coords n t) c) : color n (t.eval (Atom.addr n))=c := by
  rw [←Term.value_eq hn ht]
  exact (goals hn ho).solve h

theorem at_mark (hn : 15≤n) (ho : n%2=1) (hz : z.valid n) :
    color n (z.addr n)=z.ground :=
  real (t:=z.recipe n) hn ho (z.good hn hz) (.inl (.inl ⟨z,hz,rfl,rfl⟩))

theorem at_tips (hn : 15≤n) (ho : n%2=1) (a b q u : Bool) :
    color n ((Moving.AddressBook.tip a b).addr n -
      (Moving.AddressBook.tip q u).addr n - split n)=Moving.AddressBook.shade a q :=
  real (t:=Moving.AddressBook.partner n a b q u) hn ho (Moving.AddressBook.partner_valid hn a b q u)
    (.inl (.inr ⟨a,b,q,u,rfl,rfl⟩))

theorem at_exclusion (hn : 15≤n) (ho : n%2=1) (hx : x.valid n) (hy : y.valid n)
    {up : Bool} {u v : Nat} (hu : labelled n x u) (hv : labelled n y v)
    (hp : permitted up (role n x) (role n y)) (hr : relevant (role n x) (role n y) u v) :
    color n ((pair n up x y).eval (Atom.addr n))
      = low (role n x) (role n y) u v := by
  have ht : (pair n up x y).valid n := by
    cases up <;> exact ⟨⟨x.good hn hx,y.good hn hy⟩,trivial⟩
  have hh : all_asks n (coords n (pair n up x y)) (low (role n x) (role n y) u v) :=
    .inr (.inl ⟨up,x,y,u,v,hx,hy,hu,hv,hp,hr,rfl,rfl⟩)
  exact real hn ho ht hh

theorem at_donor (hn : 15≤n) (ho : n%2=1) (hx : x.valid n)
    {k : Nat} {b : Role} (he : (k,b)∈supply (role n x)) (hm : x=.X 1 → k≤7) :
    color n (x.addr n-(donor b).addr n-split n)=request k b := by
  have hd := (fixed_sound n b (entry_ok _ _ he).1).1
  have ht : (pair n false x (donor b)).valid n :=
    ⟨⟨x.good hn hx,(donor b).good hn hd⟩,trivial⟩
  exact real (t:=pair n false x (donor b)) (c:=request k b) hn ho ht (.inr (.inr ⟨x,k,b,hx,he,hm,rfl,rfl⟩))


theorem book (hn : 15≤n) (ho : n%2=1) : Moving.AddressBook.Book n (J n) :=
  Moving.AddressBook.book_from_goals hn (goals hn ho) (fun _ _ => basic_sub)

end Moving.Addr.Demand
