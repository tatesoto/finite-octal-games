import MovingFeedFinal
import MovingPress
import MovingContacts

/-!
One common physical prefix. No source machine, Boolean table, circuit,
gate numbering, constants, prefix, reference period, placement or
terminal contact remains to be chosen after the natural input e.
The final implication requires the explicit capped colour diagram at
all indices. Existence of that complete diagram is NOT claimed here.
-/
namespace Moving.AddressBook
open StopOctal Binary WordCode Moving.Serial Moving.Lattice Moving.Uniform

def settings (n β : Nat) (h : top n<β) : Parameters where
  seed := 9
  installed := by decide
  C := span n
  Z := loc n .Z
  d := move n
  M := 256
  beta := β
  pos := span_pos n
  multiplier := by decide
  offset := by omega

variable {ι : Type} {D : Design ι}

def Issued (K : Fabric D) (A : Catalogue.Index K.erase (K.raise false) (K.raise true))
    (J : Int → Prop) (β : Nat) (h : top A.n<β) (U : OctalWord)
    (B k : Nat) (L : Line) :=
  Nonempty (Plate K A J L) ∧ L.a=settings A.n β h ∧ L.U=U ∧
  L.reference=reference A.n J ∧ L.s=Feed.stretch L.a k ∧ ParametersOK L ∧
  (∀ e, B<L.s e ∧ top A.n+10<L.s e ∧ 32*β<L.s e) ∧
  (∀ x, game (parse L.U) x≤5) ∧ game (parse L.U) (crown A.n)=5 ∧
  Least L.reference L.a.C ∧
  ∀ e, Mask.Fixed (whole A.n (fun x => J x) (pad A.n))
    (unary A.n (leads A β (atBias β K.program))) (parse (L.word e 4)) (L.pos e)

theorem issue (K : Fabric D) (A : Catalogue.Index K.erase (K.raise false) (K.raise true))
    {J : Int → Prop} (g : Book A.n J) (β : Nat) (h : top A.n<β) :
    ∃ U, Clean U ∧ ∀ B, ∃ k₀, ∀ k, k₀≤k → ∃ L, Issued K A J β h U B k L := by
  obtain ⟨p⟩ := prefix_exists (geometry A.many) h K.covers g.colors (atBias β K.program)
  let a := settings A.n β h
  have hb : 1<a.beta := by change 1<β;unfold top at h;omega
  refine ⟨p.U,p.clean,fun B => ?_⟩
  obtain ⟨k₀,q⟩ := Feed.prepare a p.U p.clean (reference A.n J) rfl rfl hb
    (B+top A.n+10+32*β)
  refine ⟨k₀,fun k hk => ?_⟩
  obtain ⟨L,ha,hu,hr,hs,hp,b⟩ := q k hk
  have hb' : L.a.beta=β := by rw [ha];rfl
  have copy : ∃ w : Prefix A L.a.beta (atBias L.a.beta K.program) (fun x => J x),
      w.U=p.U := by rw [hb'];exact ⟨p,rfl⟩
  obtain ⟨w,hw⟩ := copy
  let p' : Plate K A J L := ⟨g,by rw [ha];rfl,by rw [ha];rfl,by rw [ha];rfl,
      hr,w,hu.trans hw.symm⟩
  refine ⟨L,⟨p'⟩,ha,hu,hr,by rw [ha,hs],hp,fun i => ?_,p'.plain.1,p'.plain.2,
    p'.period,fun e => ?_⟩
  · have := b i;omega
  · have eq := p'.actual e
    rw [hb'] at eq
    exact eq

/-- The classification uses a single bounded-colour diagram condition,
not the values of the resulting unbounded games. The Book quantifier
allows adding any number of additional consistent colour requests. -/
theorem physical :
    ∃ (Q : Pulse) (M : Binary.Program), Pulse.realizes M Q ∧ Lookup.Preserves Q ∧
    ∃ (q a : Nat) (d : Device q a), d.Interpreter Q ∧
    ∃ (K : Fabric d.design) (A : Catalogue.Index K.erase (K.raise false) (K.raise true)),
      (∃ J, Book A.n J) ∧
      ∀ J, Book A.n J → ∀ β (h : top A.n<β), ∃ U, Clean U ∧
      ∀ B, ∃ k₀, ∀ k, k₀≤k → ∃ L, Issued K A J β h U B k L ∧
        (Remaining K A J L → Feed.Conclusions Q L) := by
  obtain ⟨Q,M,r,h,q,a,d,g,K,t⟩ := Feed.fixed_interpreter
  obtain ⟨A⟩ := Catalogue.catalogue K
  refine ⟨Q,M,r,h,q,a,d,g,K,A,book_exists A.many,fun J b β hb => ?_⟩
  obtain ⟨U,clean,p⟩ := issue K A b β hb
  refine ⟨U,clean,fun B => ?_⟩
  obtain ⟨k₀,e⟩ := p B
  refine ⟨k₀,fun k hk => ?_⟩
  obtain ⟨L,w⟩ := e k hk
  refine ⟨L,w,fun j => ?_⟩
  obtain ⟨P⟩ := w.1
  exact t L w.2.2.2.2.2.1 ⟨P.palette j⟩

end Moving.AddressBook
