import MovingFiniteSignals
import MovingUniversalClock

/-! Geometry of events on a single-head path. The physical equations
include the initial interval. No initial hit is counted as an output. -/
namespace Moving.Assembly
open StopOctal Moving.Early Moving.Frame Moving.Reset Moving.Serial

structure Path where
  H : Grid.Head
  step : Nat → Nat
  rises : Expands step

namespace Path

def reading (r : Path) (t : Nat) := 51*r.H.address (r.step t)
def cell (r : Path) (L t : Nat) := atSlot L (r.reading t) 128
def logical (r : Path) (x : Nat → Bool) : Sig :=
  fun n => ∃ t, r.reading t=n ∧ x t=true

variable (r : Path) {s β A L b t : Nat} {x : Nat → Bool}

theorem first (t : Nat) : 51≤r.reading t := by
  have := Nat.pow_pos (n:=r.H.I (r.step t)) (by decide : 0<(16:Nat))
  unfold reading Grid.Head.address Grid.index
  omega

theorem late (L t : Nat) : 50*(256*L)≤r.cell L t := by
  have h := r.first t
  have e := Nat.mul_le_mul_right (256*L) (show 50≤r.reading t-1 by omega)
  unfold cell atSlot
  omega

theorem grows (hl : 0<L) : Expands (r.cell L) := by
  intro i j hij
  exact Grid.Rapid.strict (r.H.fast (by omega : 0<256*L) (128*L)) (r.rises hij)

theorem sparse {S : Sig} (hl : 0<L) (h : ∀ n, S n → ∃ t, r.cell L t=n) :
    Sparse S := by
  apply r.H.sparse (by omega : 0<256*L) (128*L)
  intro n hn
  obtain ⟨t,ht⟩ := h n hn
  exact ⟨r.step t,ht⟩

theorem stored (h : Fits s β A L b) (n : Nat) :
    Tail (50*(256*L)) (store A L 128 (r.logical x)) n ↔
      ∃ t, r.cell L t=n ∧ x t=true := by
  have := h.ha
  have := h.hl
  constructor
  · rintro ⟨hn,he|⟨m,_,⟨t,rfl,hx⟩,rfl⟩⟩
    · omega
    · exact ⟨t,rfl,hx⟩
  · rintro ⟨t,rfl,hx⟩
    exact ⟨r.late _ _,Or.inr ⟨r.reading t,r.first t,⟨t,rfl,hx⟩,rfl⟩⟩

theorem measure (h : Fits s β A L b) (x : Nat → Bool) :
    size (Tail (50*(256*L)) (store A L 128 (r.logical x))) =
      size (fun t => x t=true) := by
  classical
  let S := Tail (50*(256*L)) (store A L 128 (r.logical x))
  let y (n : Nat) := decide (S n)
  have e : Lookup.Delay (r.cell L) x y := by
    intro n
    exact decide_eq_true_eq.to_iff.trans (r.stored h n)
  have eq : (fun n => y n=true)=S := funext (fun _ => decide_eq_true_eq)
  rw [show Tail (50*(256*L)) (store A L 128 (r.logical x))=S by rfl,←eq]
  exact e.cardinal (r.grows (by have := h.hbound;omega))

theorem spread (h : Fits s β A L b) (x : Nat → Bool) :
    Sparse (Tail (50*(256*L)) (store A L 128 (r.logical x))) := by
  apply r.sparse (by have := h.hbound;omega : 0<L)
  intro n hn
  obtain ⟨t,ht,_⟩ := (r.stored h n).mp hn
  exact ⟨t,ht⟩

theorem ranks (h : Fits s β A L b) (x : Nat → Bool) :
    packing s (store A L 128 (r.logical x)) = Count.add 9 (size (fun t => x t=true)) := by
  have := h.ha
  have := h.hl
  have hg := block_bounds h.ha h.hl h.hβ h.hs
  rw [←r.measure h x]
  apply pack_nine (W:=50*(256*L)) (A:=A) hg.2.2.1 hg.2.2.2 (by omega)
  · intro n hn
    constructor
    · rintro (e|⟨m,_,⟨t,rfl,_⟩,rfl⟩)
      · exact e
      · exact False.elim (Nat.not_lt_of_ge (r.late _ _) hn)
    · exact Or.inl
  · intro i j hi hj
    obtain ⟨t,rfl,_⟩ := (r.stored h i).mp hi
    obtain ⟨u,rfl,_⟩ := (r.stored h j).mp hj
    exact slot_spacing (t:=128*L) (by omega : s<256*L)
      ⟨r.reading t-1,rfl⟩ ⟨r.reading u-1,rfl⟩

end Path
end Moving.Assembly
