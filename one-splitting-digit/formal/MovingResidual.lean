import MovingDonorSupply
import MovingStrokeHH

/-! A canonical complete request book and a canonical candidate.  The
remaining two local implications concern the low same-column pattern
and the exclusion of a particular mixed XOR, respectively. -/
namespace Moving.AddressBook
open StopOctal WordCode Moving.Addr Moving.Uniform Moving.Early Moving.Catalogue

variable {ι : Type} {D : Design ι} {K : Fabric D} {L : Line}
  {A : Index K.erase (K.raise false) (K.raise true)} {e : Nat} {V : K.κ → Sig}

def Windows (n : Nat) (R : Rules) (I : Ink) :=
  ∀ x, 2*radix n<x → Bands.Window R (render n (Demand.J n) I)
    (radix n) (depth n*radix n) (move n+I.s*span n) x

def Mixed (n : Nat) (I : Ink) :=
  let f := render n (Demand.J n) I
  let d := move n+I.s*span n
  ∀ x, 4≤f x → f x<16 → ∀ y, 0<y → 0<d → y+d<x →
    f y/4=f x/4 → (f y ^^^ f x)%2=(x-(y+d))%2 →
    4≤f (x-(y+d)) ∨ f (x-(y+d))=((f y ^^^ f x) ^^^ 2)

def LocalChecks (K : Fabric D) (A : Index K.erase (K.raise false) (K.raise true))
    (L : Line) :=
  ∀ e V, Switch.Solves (27*L.s e) (8*(L.s e+L.a.beta)) (atBias L.a.beta K.program) V →
    Windows A.n (parse (L.word e 4)) (system A (L.s e) V) ∧
    Mixed A.n (system A (L.s e) V)

theorem Plate.complete_shell (P : Plate K A (Demand.J A.n) L)
    (hb : top A.n<L.a.beta) (hs : top A.n<L.s e)
    (h : Switch.Solves (27*L.s e) (8*(L.s e+L.a.beta)) (atBias L.a.beta K.program) V)
    (w : Windows A.n (parse (L.word e 4)) (system A (L.s e) V))
    (u : Mixed A.n (system A (L.s e) V)) :
    Bands.Shell (parse (L.word e 4)) (render A.n (Demand.J A.n) (system A (L.s e) V))
      (radix A.n) (depth A.n*radix A.n) (move A.n+L.s e*span A.n) :=
  ⟨cap _ _ _,P.grid hb e _,P.start_check e _,w,Demand.supply_actual P hb hs h,
    P.odd_direct h,split_direct A.many A.odd (awake A h),u⟩

theorem local_checks (P : Plate K A (Demand.J A.n) L)
    (hb : top A.n<L.a.beta) (hs : ∀ e,top A.n<L.s e) (q : LocalChecks K A L) :
    Checks K A (Demand.J A.n) L :=
  fun e V h => (P.complete_shell hb (hs e) h (q e V h).1 (q e V h).2).paint

open Binary Moving.Serial Moving.Lattice

theorem canonical :
    ∃ (Q : Pulse) (M : Binary.Program), Pulse.realizes M Q ∧ Lookup.Preserves Q ∧
    ∃ (q a : Nat) (d : Device q a), d.Interpreter Q ∧
    ∃ (K : Fabric d.design) (A : Catalogue.Index K.erase (K.raise false) (K.raise true)),
      ∀ β (h : top A.n<β), ∃ U, Clean U ∧
      ∀ B, ∃ k₀, ∀ k, k₀≤k → ∃ L, Issued K A (Demand.J A.n) β h U B k L ∧
        (LocalChecks K A L → Feed.Conclusions Q L) := by
  obtain ⟨Q,M,u,f,q,a,d,p,K,A,_,g⟩ := rendered
  refine ⟨Q,M,u,f,q,a,d,p,K,A,fun β hb => ?_⟩
  obtain ⟨U,c,r⟩ := g _ (Demand.book A.many A.odd) β hb
  refine ⟨U,c,fun B => ?_⟩
  obtain ⟨k₀,t⟩ := r B
  refine ⟨k₀,fun k hk => ?_⟩
  obtain ⟨L,m,j⟩ := t k hk
  refine ⟨L,m,fun v => ?_⟩
  obtain ⟨P⟩ := m.1
  exact j (local_checks P (by rw [m.2.1];exact hb)
    (fun e => by have := m.2.2.2.2.2.2.1 e;omega) v)

end Moving.AddressBook
