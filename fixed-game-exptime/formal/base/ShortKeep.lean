import ShortRaw
import XCells

/-! Pattern data for columns that survive deletion of the split.
    A retained occurrence is present for every setting of the gates. -/
namespace FixedOctal.Board

open Octal.Binary.Short Octal.Binary.Short.Board Octal.Binary.Short.Board.Literal
open Octal.Binary.Short.Board.Timing Numerical
open Moving.Bands (ends center pad repair propagated Pattern isolated repaired)

variable {w n : Nat} {a : Site w} {i : Int}

theorem main_page (w : Nat) (i : Int) :
    Main (layout w).C (i*(layout w).R) ↔ 0≤i ∧ periodIndex w+1 ∣ i := by
  have h := period_size w
  have p : 0<periodIndex w+1 := by omega
  constructor
  · rintro ⟨j,hj,eq⟩
    rw [span,←Int.mul_assoc, Int.mul_comm j (periodIndex w+1)] at eq
    have e := Int.eq_of_mul_eq_mul_right (Int.ne_of_gt (layout w).rpos) eq
    exact ⟨e.symm ▸ Int.mul_nonneg (Int.le_of_lt p) hj, j,e⟩
  · rintro ⟨hi,j,eq⟩
    have q : 0≤j := by
      have r : 0*(periodIndex w+1)≤j*(periodIndex w+1) := by
        rw [Int.zero_mul,Int.mul_comm j];omega
      exact (Int.mul_le_mul_right p).mp r
    exact ⟨j,q,by rw [eq,span,←Int.mul_assoc,Int.mul_comm j]⟩

theorem twin_page (w : Nat) (i : Int) :
    Twin (layout w).R (layout w).C (i*(layout w).R) ↔ 0≤i ∧ periodIndex w+1 ∣ i+2 := by
  have h := period_size w
  have p : 0<periodIndex w+1 := by omega
  constructor
  · rintro ⟨j,hj,eq⟩
    have eq' : (i+2)*(layout w).R = j*(layout w).C := by rw [Int.add_mul];omega
    rw [span,←Int.mul_assoc, Int.mul_comm j (periodIndex w+1)] at eq'
    have e := Int.eq_of_mul_eq_mul_right (Int.ne_of_gt (layout w).rpos) eq'
    have u := Int.mul_le_mul_of_nonneg_left hj (Int.le_of_lt p)
    rw [Int.mul_one] at u
    exact ⟨by omega,j,e⟩
  · rintro ⟨hi,j,eq⟩
    have q : 1≤j := by
      have r : 0*(periodIndex w+1)<j*(periodIndex w+1) := by
        rw [Int.zero_mul,Int.mul_comm j];omega
      have := (Int.mul_lt_mul_right p).mp r
      omega
    refine ⟨j,q,?_⟩
    rw [span,←Int.mul_assoc,Int.mul_comm j,←eq,Int.add_mul]
    omega

theorem pair_page (w : Nat) (i : Int) :
    Pair (layout w).R (layout w).C (i*(layout w).R) ↔ ends (periodIndex w) i := by
  rw [Pair,main_page,twin_page,ends]
  exact and_or_left.symm

theorem active_certain (S : Signals w) (hc : certain a.tag=true) (i : Int) :
    Active S a i ↔ Occurs (layout w).R (layout w).C a.tag (i*(layout w).R) :=
  ⟨fun ⟨_,v⟩ => paintValue_occ S v,fun h => certain_high S hc h⟩

theorem active_paired (S : Signals w) (hp : paired a.tag=true) (i : Int) :
    Active S a i ↔ ends (periodIndex w) i := by
  have info : certain a.tag=true ∧
      (Occurs (layout w).R (layout w).C a.tag (i*(layout w).R) ↔
        Pair (layout w).R (layout w).C (i*(layout w).R)) := by
    generalize a.tag = t at hp ⊢
    unfold paired at hp
    split at hp <;> first | contradiction | exact ⟨rfl,Iff.rfl⟩ |
      exact ⟨rfl,or_congr Iff.rfl (and_iff_right rfl)⟩
  exact (active_certain S info.1 i).trans (info.2.trans (pair_page w i))

theorem active_single (S : Signals w) (hs : single a.tag=true) (hn : a.tag≠.N)
    (i : Int) : Active S a i ↔ i=0 := by
  have hc := (minimum a.tag).2.2.1 ((minimum a.tag).2.1 hs)
  rw [active_certain S hc]
  constructor
  · intro h
    have z := (h.range.resolve_left fun u => hn u.1).2.2 hs
    apply Int.eq_of_mul_eq_mul_right (Int.ne_of_gt (layout w).rpos)
    rw [Int.zero_mul,z]
  · rintro rfl
    rw [Int.zero_mul]
    have u := (ready_site ((minimum a.tag).2.1 hs) (frame w)).2.1
    rwa [chosen,ite_eq_right hn] at u

theorem page_zero (w : Nat) (i : Int) : i*(layout w).R=0 ↔ i=0 := by
  have h := Int.ne_of_gt (layout w).rpos
  exact ⟨fun e => Int.eq_of_mul_eq_mul_right h (show i*(layout w).R=0*(layout w).R by rw [e,Int.zero_mul]),fun e => by rw [e,Int.zero_mul]⟩

theorem page_pad (w : Nat) (i : Int) :
    i*(layout w).R=(layout w).C-2*(layout w).R ↔ i=periodIndex w-1 := by
  rw [←(long_exact w).2]
  exact ⟨Int.eq_of_mul_eq_mul_right (Int.ne_of_gt (layout w).rpos),
    fun h => by rw [h]⟩

theorem page_repair (w : Nat) (i : Int) :
    i*(layout w).R=(layout w).C-(layout w).R ↔ i=periodIndex w := by
  rw [←(long_exact w).1]
  exact ⟨Int.eq_of_mul_eq_mul_right (Int.ne_of_gt (layout w).rpos),
    fun h => by rw [h]⟩

theorem active_pad (S : Signals w) {r : Role} (hp : a.tag=.lane .padY r)
    (i : Int) : Active S a i ↔ pad (periodIndex w) i := by
  rw [active_certain S (by rw [hp];rfl),hp]
  change i*(layout w).R=0 ∨ i*(layout w).R=(layout w).C-2*(layout w).R ↔ _
  rw [page_zero,page_pad]
  rfl

theorem whole_X {r : Role} (hp : a.tag=.lane .X r) (i : Int) :
    WholeAt w a.tag (i*(layout w).R) ↔ pad (periodIndex w) i := by
  rw [hp]
  change i*(layout w).R=0 ∨ i*(layout w).R=(layout w).C-2*(layout w).R ↔ _
  rw [page_zero,page_pad]
  rfl

theorem whole_pad {r : Role} (hp : a.tag=.lane .padY r) (i : Int) :
    WholeAt w a.tag (i*(layout w).R) ↔ repair (periodIndex w) i := by
  rw [hp]
  change i*(layout w).R=0 ∨ i*(layout w).R=(layout w).C-2*(layout w).R ∨
    i*(layout w).R=(layout w).C-(layout w).R ↔ _
  rw [page_zero,page_pad,page_repair,repair,pad,or_assoc]

def retainedSingle (s : Shape) : Bool :=
  match s with
  | .padM | .padL _ | .J | .I | .ra | .rb | .rc => true
  | _ => false

theorem retained_cases {s : Shape} (hr : retain s=true) (nq : s≠.Q) (nn : s≠.N) :
    (∃r,s=.lane .X r) ∨ (∃r,s=.lane .padY r) ∨ retainedSingle s=true := by
  unfold retain at hr
  split at hr <;> first | contradiction | exact .inl ⟨_,rfl⟩ |
    exact .inr (.inl ⟨_,rfl⟩) | exact .inr (.inr rfl)

theorem retained_single {s : Shape} (h : retainedSingle s=true) :
    single s=true ∧ paired s=false ∧
      ∀ i:Int,WholeAt w s (i*(layout w).R) ↔ i=0 := by
  unfold retainedSingle at h
  split at h <;> first | contradiction | exact ⟨rfl,rfl,page_zero w⟩

end FixedOctal.Board
