import MovingTerminalOracle
import MovingPalette
import MovingChoose

/-! All geometric data except the proposed local painting are now
fixed. From one ordinary background and the capped diagram on the
marked columns derive the former Uniform.Palette interface. -/
namespace Moving.AddressBook
open StopOctal WordCode Moving.Uniform Moving.Bands Moving.Early

variable {ι : Type} {D : Design ι} {K : Fabric D} {L : Line}
  {A : Catalogue.Index K.erase (K.raise false) (K.raise true)}
  {J : Int → Prop}

structure Plate (K : Fabric D) (A : Catalogue.Index K.erase (K.raise false) (K.raise true))
    (J : Int → Prop) (L : Line) where
  book : Book A.n J
  span_eq : L.a.C=span A.n
  split_eq : L.a.d=move A.n
  z_eq : L.a.Z=loc A.n .Z
  ref_eq : L.reference=reference A.n J
  pre : Prefix A L.a.beta (atBias L.a.beta K.program) (fun x => J x)
  same : L.U=pre.U

theorem Plate.pos (P : Plate K A J L) (e : Nat) :
    L.pos e=move A.n+L.s e*span A.n := by
  rw [Line.pos,Parameters.r,P.split_eq,P.span_eq]

theorem Plate.actual (P : Plate K A J L) (e : Nat) :
    Mask.Fixed (whole A.n (fun x => J x) (pad A.n))
      (unary A.n (leads A L.a.beta (atBias L.a.beta K.program)))
      (parse (L.word e 4)) (L.pos e) := by
  have b := L.beyond e
  change L.U.length<L.pos e at b
  rw [P.pos,P.same] at b
  rw [Line.word,P.pos,P.same]
  exact P.pre.append _ b

theorem Plate.plain (P : Plate K A J L) :
    (∀ x, game (parse L.U) x≤5) ∧ game (parse L.U) (crown A.n)=5 := by
  rw [P.same]
  exact ⟨P.pre.small,P.pre.peak⟩

theorem Plate.period (P : Plate K A J L) : Least L.reference L.a.C := by
  rw [P.ref_eq,P.span_eq]
  exact reference_least A.many (P.book.x1 A.many)

structure Diagram (L : Line) (e : Nat) (K : Fabric D)
    (A : Catalogue.Index K.erase (K.raise false) (K.raise true))
    (J : Int → Prop) (V : K.κ → Sig) where
  f : Nat → Nat
  paint : Bands.Paint (parse (L.word e 4)) f (radix A.n) (depth A.n*radix A.n)
    (move A.n+L.s e*span A.n)
  ordinary : Ordinary A.n J f
  dye : Dye (groups A.n A.many) (L.s e) (V (K.raise false)) f
  face : Face V (places A) (L.s e) L.a.Z K.erase f
  swatches : Swatches f
  fixed : Switch.Fixed (places A) L.a.Z (L.s e) (groups A.n A.many) (V (K.raise false)) f
  outside : ∀ x, L.a.Z+30*L.s e*L.a.C≤x → (¬∃ j, x=L.a.Z+j*L.a.C) →
    (Loss f x ↔ reference A.n J x)

def Remaining (K : Fabric D) (A : Catalogue.Index K.erase (K.raise false) (K.raise true))
    (J : Int → Prop) (L : Line) :=
  ∀ e V, Switch.Solves (27*L.s e) (8*(L.s e+L.a.beta)) (atBias L.a.beta K.program) V →
    Nonempty (Diagram L e K A J V)

def Diagram.stencil {e : Nat} {V : K.κ → Sig}
    (q : Diagram L e K A J V) (P : Plate K A J L) :
    Stencil L e K (places A) (groups A.n A.many) (radix A.n) (depth A.n*radix A.n) V where
  f := q.f
  paint := q.paint
  rails := rails P.book q.ordinary (P.actual e).one q.dye
  face := q.face
  isolated := by
    rw [P.pos]
    exact isolate A.many _ q.paint.grid.parity (q.ordinary.close q.paint.start.origin)
  swatches := q.swatches
  fixed := q.fixed
  background := by
    rw [P.ref_eq]
    exact comparison A.many (P.book.x1 A.many) P.book.z P.span_eq P.z_eq q.outside

def Plate.palette (P : Plate K A J L) (boards : Remaining K A J L) : Palette L D K where
  r := radix A.n
  m := depth A.n*radix A.n
  places := places A
  groups := groups A.n A.many
  scale := P.span_eq.symm
  terminal_scale := P.span_eq.symm
  terminal_split := P.split_eq.symm
  base := game (parse L.U)
  simple := by rw [P.same];exact P.pre.base
  small := P.plain.1
  five := ⟨_,P.plain.2⟩
  reference := by rw [P.ref_eq,P.span_eq];exact reference_period _ _
  boards := by
    intro e V h
    obtain ⟨q⟩ := boards e V h
    exact ⟨q.stencil P⟩

end Moving.AddressBook
