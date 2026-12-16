import MovingCheckPulse
import MovingStartWitness

/-! Match the bounded painting against all moves of an actual issued
word.  Both the local mark tests and the unrestricted mex checks are
discharged here, without any finite inspection hypothesis. -/
namespace Moving.AddressBook
open StopOctal Moving.Addr Moving.Early Moving.Catalogue
variable {n x y w i j k l a b u v r t : Nat} {p : Int} {X Y z : Mark} {I : Ink} {F : Rules}

theorem filtered (hn : 15≤n) (ho : n%2=1) (c : Coherent n I)
    (hw : allow F 0 x ↔ whole n (fun k => Demand.J n k) (pad n) x)
    (hz : z.valid n) (zn : z≠.N) (zq : z≠.Q) (h : Page n z x p) (hx : radix n<x) :
    Filtered n F I z x p := by
  rintro d par (⟨w,rfl⟩|⟨y,w,_,_,_,e,hy,hv,hb,rfl⟩)
  · obtain ⟨g,m⟩ := pad_lit hn hz zn zq h hx I (hw.mp w)
    exact ⟨g.symm,m⟩
  obtain ⟨X,i,j,q⟩ := high_spot hn ho c.toAwake hy
  obtain ⟨Y,a,b,s⟩ := high_spot hn ho c.toAwake hv
  have hit := hit_columns hn ho q.valid s.valid hz (q.column hn) (s.column hn) h.column e
  have f := h.arrival hn hz q s hit e
  have t := check_contact hn ho c hz q s hit (par.trans (base_low hn hz h).parity.symm) hb
  exact ⟨t.1,i+a+I.s,j+b,f,.inl t.2⟩

theorem mark_windows (hn : 15≤n) (ho : n%2=1) (c : Coherent n I)
    (hw : ∀ x,allow F 0 x ↔ whole n (fun k => Demand.J n k) (pad n) x)
    (g : Bands.Grid F (render n (Demand.J n) I) (radix n) (depth n*radix n) (move n+I.s*span n)) :
    MarkWindows n F I := by
  intro x hx z hz zn zq p h
  have := g.far
  exact fired_window hn ho c.toAwake g hz zn zq h hx
    (witnesses hn ho c (hw x) hz zn zq h)
    (filtered hn ho c (hw x) hz zn zq h (by omega))

open Moving.Uniform
variable {ι : Type} {D : Design ι} {K : Fabric D} {L : Line}
  {A : Index K.erase (K.raise false) (K.raise true)}

theorem Plate.mark_check (P : Plate K A (Demand.J A.n) L) (hβ : top A.n<L.a.beta) :
    MarkCheck K A L := by
  intro e V h
  exact mark_windows A.many A.odd (coherent A h) (P.actual e).zero (P.grid hβ e (system A (L.s e) V))

theorem Plate.complete_checks (P : Plate K A (Demand.J A.n) L)
    (hβ : top A.n<L.a.beta) (hs : ∀ e,top A.n<L.s e) : LocalChecks K A L :=
  local_from_marks P hs (P.mark_check hβ)

end Moving.AddressBook
