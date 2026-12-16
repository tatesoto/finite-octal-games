import MovingStrokeOutcome
import MovingStrokeFixed

/-!
All fields of the previous bounded diagram, except its local option
checks, follow from a single explicitly defined function of a circuit
solution. No choice of a new colouring or of a time threshold remains.
-/
namespace Moving.AddressBook
open StopOctal WordCode Moving.Uniform Moving.Catalogue Moving.Early

variable {ι : Type} {D : Design ι} {K : Fabric D} {L : Line}
  {A : Index K.erase (K.raise false) (K.raise true)}
  {G : Int → Prop} {e : Nat} {V : K.κ → Sig}

def Checks (K : Fabric D) (A : Index K.erase (K.raise false) (K.raise true))
    (G : Int → Prop) (L : Line) :=
  ∀ e V, Switch.Solves (27*L.s e) (8*(L.s e+L.a.beta)) (atBias L.a.beta K.program) V →
    Bands.Paint (parse (L.word e 4)) (render A.n G (system A (L.s e) V))
      (radix A.n) (depth A.n*radix A.n) (move A.n+L.s e*span A.n)

noncomputable def constructed (P : Plate K A G L) (hs : top A.n<L.s e)
    (h : Switch.Solves (27*L.s e) (8*(L.s e+L.a.beta)) (atBias L.a.beta K.program) V)
    (q : Bands.Paint (parse (L.word e 4)) (render A.n G (system A (L.s e) V))
      (radix A.n) (depth A.n*radix A.n) (move A.n+L.s e*span A.n)) :
    Diagram L e K A G V where
  f := render A.n G (system A (L.s e) V)
  paint := q
  ordinary := render_ordinary _ _ _
  dye := terminal_dye A.many P.book (system A (L.s e) V)
    (show 0<L.s e by omega) (fun y t => ((h (K.raise false) y).mp t).1)
  face := by rw [P.z_eq];exact main_face P.book _ _
  swatches := swatches A.many P.book _
  fixed := by
    rw [P.z_eq]
    exact stationary (I:=system A (L.s e) V) A hs
  outside := by
    rw [P.z_eq,P.span_eq]
    exact outside (I:=system A (L.s e) V) A.many hs P.book

theorem remaining (P : Plate K A G L) (hs : ∀ e, top A.n<L.s e)
    (test : Checks K A G L) : Remaining K A G L :=
  fun e V p => ⟨constructed P (hs e) p (test e V p)⟩

open Binary Moving.Serial Moving.Lattice

theorem rendered :
    ∃ (Q : Pulse) (M : Binary.Program), Pulse.realizes M Q ∧ Lookup.Preserves Q ∧
    ∃ (q a : Nat) (d : Device q a), d.Interpreter Q ∧
    ∃ (K : Fabric d.design) (A : Catalogue.Index K.erase (K.raise false) (K.raise true)),
      (∃ J, Book A.n J) ∧
      ∀ J, Book A.n J → ∀ β (h : top A.n<β), ∃ U, Clean U ∧
      ∀ B, ∃ k₀, ∀ k, k₀≤k → ∃ L, Issued K A J β h U B k L ∧
        (Checks K A J L → Feed.Conclusions Q L) := by
  obtain ⟨Q,M,u,f,q,a,d,p,K,A,b,g⟩ := physical
  refine ⟨Q,M,u,f,q,a,d,p,K,A,b,fun J w β hb => ?_⟩
  obtain ⟨U,c,r⟩ := g J w β hb
  refine ⟨U,c,fun B => ?_⟩
  obtain ⟨k₀,t⟩ := r B
  refine ⟨k₀,fun k hk => ?_⟩
  obtain ⟨L,m,j⟩ := t k hk
  refine ⟨L,m,fun v => ?_⟩
  obtain ⟨P⟩ := m.1
  exact j (remaining P (fun e => by have := m.2.2.2.2.2.2.1 e;omega) v)

end Moving.AddressBook
