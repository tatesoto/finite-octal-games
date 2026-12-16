import MovingDye
import MovingWireCut

/-! Both direct parts of the terminal ledger follow from the actual
permission masks and the positions alone. -/
namespace Moving.AddressBook
open StopOctal Moving.Addr Moving.Bands Moving.Terminal Moving.Catalogue
variable {ι : Type} {d r t : ι} {A : Index d r t} {β k x n : Nat}
    {N : Switch.Program ι} {a b q u : Bool} {F : Rules}

def tip (a b : Bool) : Mark := if a then .R b else .S b

theorem tip_valid (n : Nat) (a b : Bool) : (tip a b).valid n := by cases a <;> trivial

theorem tip_named (_n : Nat) (a b : Bool) : tip a b≠.N := by
  cases a <;> simp [tip]

theorem at_tip (h : 15≤n) (s i : Nat) (a b : Bool) :
    (groups n h).site s i a b=loc n (tip a b)+(i-10*s)*span n := rfl

theorem direct_tip (h : longLink A β N (tip a b) (tip q u) k) :
    b=true ∧ q=(!a) ∧ u=false ∧ (k:Int)=(tip a b).addr A.n-(tip q u).addr A.n := by
  rcases h with ⟨δ,p,e⟩|⟨c,i,z,δ,_,hz,_⟩
  · cases a <;> cases q <;> simp only [tip,Bool.false_eq_true,ite_true,ite_false] at p <;>
      cases p <;> simp [tip] at e ⊢ <;> exact e
  · cases a <;> simp [tip,target] at hz

theorem tip_positive (h : 15≤n) (a b : Bool) : 0<loc n (tip a b) := by
  have := (address (geometry h) (tip_valid n a b)).1
  unfold loc
  omega

variable {s y : Nat} {E : Nat → Prop} {f : Nat → Nat}

theorem arrow (h : 15≤n) (a : Bool) :
    loc n (tip (!a) false)<loc n (tip a true) := by
  have v := (groups n h).order
  change loc n (tip false false)<loc n (tip true false) ∧
    loc n (tip true false)<loc n (tip false true) ∧
    loc n (tip false true)<loc n (tip true true) at v
  cases a
  · exact v.2.1
  · exact Nat.lt_trans v.1 (Nat.lt_trans v.2.1 v.2.2)

theorem crossed
    (one : ∀ k, allow F 1 k ↔ unary A.n (leads A β N) k)
    (s i : Nat) (a : Bool) :
    ∃ k, allow F 1 k ∧ k<(groups A.n A.many).site s i a true ∧
    (groups A.n A.many).site s i a true-k=(groups A.n A.many).site s i (!a) false := by
  have lt := arrow A.many a
  have pos := tip_positive A.many (!a) false
  have v : FixedLink A.n (tip a true) (tip (!a) false) 0 := by
    cases a
    · exact .mid
    · exact .top
  refine ⟨loc A.n (tip a true)-loc A.n (tip (!a) false),
    (one _).mpr (.inr (.inr (.inr (.inl ⟨_,_,_,v,?_⟩)))),?_,?_⟩
  · rw [Int.natCast_sub (Nat.le_of_lt lt),loc_ok A.many (tip_valid A.n a true),
       loc_ok A.many (tip_valid A.n (!a) false)]
    simp
  · rw [at_tip];omega
  · rw [at_tip,at_tip];omega

theorem terminal_only
    (one : ∀ k, allow F 1 k ↔ unary A.n (leads A β N) k)
    (D : Dye (groups A.n A.many) s E f)
    (hk : allow F 1 k)
    (lt : k<(groups A.n A.many).site s y a b)
    (hot : 16≤f ((groups A.n A.many).site s y a b-k)) :
    b=true ∧ (groups A.n A.many).site s y a b-k=(groups A.n A.many).site s y (!a) false := by
  obtain ⟨i,_,q,u,e⟩ := D.outside _ (show 14<f ((groups A.n A.many).site s y a b-k) by omega)
  rw [at_tip] at lt
  rw [at_tip,at_tip] at e
  have p := only_long ((one k).mp hk) (tip_valid A.n a b) (tip_valid A.n q u)
     (tip_named A.n a b) (tip_named A.n q u)
     (i:=y-10*s) (j:=i-10*s) (by omega)
  obtain ⟨hb,q',u',eq'⟩ := direct_tip p
  subst b
  rw [q',u',←loc_ok A.many (tip_valid A.n a true),
      ←loc_ok A.many (tip_valid A.n (!a) false)] at eq'
  rw [at_tip,at_tip]
  exact ⟨rfl,by omega⟩

end Moving.AddressBook
