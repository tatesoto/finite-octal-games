import ShortBridge
import ShortGeometry
import ShortRoutes
/-! The literal whole-removal mask. Both Q and N refer to the same physical
column. Its lower odd slots are specified by the finite tower interval,
not by a periodic extension. -/
namespace Octal.Binary.Short.Board.Literal
open Timing Timing.Numerical

variable (w : Nat)

noncomputable def mask (n : Nat) : Bool :=
  Bool.xor (J w n) (decide ((n:Int)=crownCol w))

theorem mask_fields :
    mask w 2=false ∧ mask w 4=true ∧ ∀ n, mask w n=true → n%2=0 := by
  obtain ⟨h₂,h₄,he,_⟩ := column_ledger w
  obtain ⟨_,_,_,hp,hc,_⟩ := crown_bounds w
  refine ⟨?_,?_,?_⟩
  · simp [mask,h₂,show (2:Int)≠crownCol w by omega]
  · simp [mask,h₄,show (4:Int)≠crownCol w by omega]
  · intro n h
    by_cases hn : (n:Int)=crownCol w
    · omega
    · have g : J w n=true := by simpa [mask,hn] using h
      have := he n g
      omega

def Down (R C m k : Int) : Prop :=
  ∃ i : Int, m+2≤i ∧ i*R<2*C ∧ i%2=1 ∧ k= -(i*R)

def AtOffset (R C m : Int) (s : Shape) (k : Int) : Prop :=
  match s with
  | .Q => k=0 ∨ Down R C m k
  | .padM | .padL _ | .J | .I | .ra | .rb | .rc => k=0
  | .lane .X _ => k=0 ∨ k=C-2*R
  | .lane .padY _ => k=0 ∨ k=C-2*R ∨ k=C-R
  | _ => False

def WholeAt (s : Shape) (k : Int) : Prop :=
  AtOffset (layout w).R (layout w).C (periodIndex w) (physical s) k

def Late (x : Int) : Prop :=
  ∃ a : Site w, legal a ∧ WholeAt w a.tag (x-addr w a)

def Whole (n : Nat) : Prop :=
  (0<n ∧ (n:Int)≤(layout w).R ∧ (n%2=1 ∨ mask w n=true)) ∨ Late w n

theorem down_iff (k : Int) :
    Down (layout w).R (layout w).C (periodIndex w) k ↔
      ∃ i : Int, periodIndex w+2≤i ∧ i≤2*periodIndex w+1 ∧ i%2=1 ∧ k= -(i*(layout w).R) := by
  simp only [Down,tower_range w]

private theorem offset_cases {R C m k : Int} {s : Shape} (h : AtOffset R C m s k) :
    k=0 ∨ k=C-2*R ∨ k=C-R ∨ Down R C m k := by
  unfold AtOffset at h
  split at h <;> grind

theorem whole_offset {s : Shape} {k : Int} (h : WholeAt w s k) :
    -(2*(layout w).C)≤k ∧ k≤(layout w).C ∧ ∃ i:Int,k=i*(layout w).R := by
  have hr := width w
  have hm := period_size w
  have hl := long_exact w
  have ht := split_bounds w
  rcases offset_cases h with e|e|e|⟨i,hi,hu,_,e⟩
  · exact ⟨by omega,by omega,0,by rw [Int.zero_mul];omega⟩
  · exact ⟨by omega,by omega,periodIndex w-1,e.trans hl.2.symm⟩
  · exact ⟨by omega,by omega,periodIndex w,e.trans hl.1.symm⟩
  · have := Int.mul_nonneg (show 0≤i by omega) (Int.le_of_lt (layout w).rpos)
    exact ⟨by omega,by omega,-i,by rw [Int.neg_mul];exact e⟩

theorem late_range {x : Int} (h : Late w x) :
    removal w<x ∧ x<2*(origin w*(layout w).C) := by
  obtain ⟨a,ha,hk⟩ := h
  obtain ⟨lo,hi,_⟩ := whole_offset w hk
  have := late_bounds w ha lo hi
  omega

theorem whole_range {n : Nat} (h : Whole w n) :
    0<n ∧ (n:Int)≠removal w ∧ (n:Int)<2*(origin w*(layout w).C) := by
  have := width w
  have := split_bounds w
  have := origin_span w
  rcases h with ⟨_,_,_⟩|hl
  · omega
  · have := late_range w hl
    omega

/-- At each designated column all possible late whole moves have exactly the
listed displacements. In particular, unrelated tags cannot contribute. -/
theorem late_iff_at (a : Site w) (ha : legal a) (k : Int) (hk : ∃ i:Int,k=i*(layout w).R) :
    Late w (addr w a+k) ↔ WholeAt w a.tag k := by
  constructor
  · rintro ⟨b,hb,h⟩
    obtain ⟨i,hi⟩ := hk
    obtain ⟨j,hj⟩ := (whole_offset w h).2.2
    have same := col_value w a b ha hb (same_col w (k:=i) (j:=j) (by omega))
    have eq := (mark_unique ha hb same).1
    have ea : addr w a=addr w b := same _ _ _
    unfold WholeAt at *
    rw [eq]
    rwa [show addr w a+k-addr w b=k by omega] at h
  · intro h
    exact ⟨a,ha,by rwa [show addr w a+k-addr w a=k by omega]⟩

theorem whole_iff_at {n : Nat} (hn : (layout w).R<(n:Int)) (a : Site w) (ha : legal a)
    (hc : col w n=col w (addr w a)) :
    Whole w n ↔ WholeAt w a.tag ((n:Int)-addr w a) := by
  have hk : ∃ i:Int,(n:Int)-addr w a=i*(layout w).R := by
    refine ⟨page (layout w).R n-page (layout w).R (addr w a),?_⟩
    have e₁ := rejoin (layout w).R n
    have e₂ := rejoin (layout w).R (addr w a)
    unfold col at hc
    rw [Int.mul_comm,Int.mul_sub]
    omega
  have e := late_iff_at w a ha _ hk
  rw [show addr w a+((n:Int)-addr w a)=(n:Int) by omega] at e
  unfold Whole
  exact (or_iff_right (fun h => (Int.not_le_of_gt hn) h.2.1)).trans e

end Octal.Binary.Short.Board.Literal

