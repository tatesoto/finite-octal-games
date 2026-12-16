import SeriesMaximal
import PaperStatements
import Peaks

/-!
Exhaustive profiles for ordinary finite octal codes, starting from the
empty position in normal play. For the two rows with bounded, nonperiodic
nim-sequences, `adjacent` fixes the single splitting digit and varies the
position of the final digit 2. The proof uses no machine simulation.
-/
namespace StopOctal.Profile
open WordCode One17

def Bounded (f : Nat → Nat) := ∃ b, ∀ n, f n ≤ b

/-- A row gives, in order, Grundy eventual periodicity, boundedness,
    and eventual periodicity of one-heap losses. -/
def Row (w : OctalWord) (s b p : Bool) :=
  (EventuallyPeriodic (game (parse w)) ↔ s=true) ∧
  (Bounded (game (parse w)) ↔ b=true) ∧
  (EventuallyPeriodic (One17.Loss (parse w)) ↔ p=true)

private theorem cap (f : Nat → Nat) (k : Nat) :
    ∃ b, ∀ n, n<k → f n≤b := by
  induction k with
  | zero => exact ⟨0,fun _ h => False.elim (Nat.not_lt_zero _ h)⟩
  | succ k ih =>
    obtain ⟨b,h⟩ := ih
    refine ⟨b+f k,fun n hn => ?_⟩
    by_cases hnk : n=k
    · subst n;omega
    · have := h n (by omega);omega

theorem ep_bounded {f : Nat → Nat} (he : EventuallyPeriodic f) : Bounded f := by
  obtain ⟨t,p,hp,h⟩ := he
  obtain ⟨b,hb⟩ := cap f (t+p)
  refine ⟨b,fun n => ?_⟩
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hn : n<t+p
    · exact hb n hn
    · have e := h (n-p) (by omega)
      rw [Nat.sub_add_cancel (by omega : p≤n)] at e
      rw [←e]; exact ih _ (by omega)

theorem ep_outcome (R : Rules) (h : EventuallyPeriodic (game R)) :
    EventuallyPeriodic (One17.Loss R) := by
  obtain ⟨t,p,hp,h⟩ := h
  refine ⟨t,p,hp,fun n hn => ?_⟩
  apply propext
  simp only [One17.Loss,NormalPlay.single,h n hn]

theorem forward {s b p : Bool} {w : OctalWord} (h : Row w s b p) :
    s=true → b=true ∧ p=true := by
  intro hs
  have he := h.1.mpr hs
  exact ⟨h.2.1.mp (ep_bounded he),h.2.2.mp (ep_outcome _ he)⟩

theorem subtraction : game (parse [3]) = fun n => n%2 := by
  symm
  apply funext
  apply game_unique
  intro n
  have bits (i d : Nat) : allow (parse [3]) i d ↔ d=1 ∧ (3:Nat).testBit i=true := by
    constructor
    · intro h
      have hp := h.1
      have hu := h.2.1
      change d ≤ 1 at hu
      have he : d=1 := by omega
      subst d; exact ⟨rfl,h.2.2⟩
    · rintro ⟨rfl,h⟩;exact ⟨by decide,by decide,h⟩
  simp only [IsMex,MoveValue,bits,show (3:Nat).testBit 0=true by decide,
      show (3:Nat).testBit 1=true by decide,show (3:Nat).testBit 2=false by decide,
      Bool.false_eq_true, and_false, false_and, and_true,exists_false, or_false]
  constructor
  · rintro (⟨_,_⟩|⟨d,hd,_,_⟩)
    · omega
    · subst d;omega
  · intro w hw
    by_cases h : n=1
    · exact .inl ⟨h,by omega⟩
    · exact .inr ⟨1,rfl,by omega,by omega⟩

theorem row_yes : Row [3] true true true := by
  have h : EventuallyPeriodic (game (parse [3])) := by
    rw [subtraction]
    exact ⟨0,2,by decide,fun n _ => by dsimp;omega⟩
  exact ⟨iff_of_true h rfl,iff_of_true (ep_bounded h) rfl,iff_of_true (ep_outcome _ h) rfl⟩

theorem outcome_digits (R : Rules) : One17.Loss (parse (digits R)) = One17.Loss R := by
  funext n
  apply propext
  simp only [One17.Loss,NormalPlay.single,parse_game]

theorem row_unbounded (R : Rules) (h : ∀ b, ∃ n, 0<n ∧ b<game R n)
    (p : Bool) (hp : EventuallyPeriodic (One17.Loss R) ↔ p=true) :
    Row (digits R) false false p := by
  have hn : ¬Bounded (game R) := by
    rintro ⟨b,hb⟩
    obtain ⟨n,_,h⟩ := h b
    exact Nat.not_lt_of_ge (hb n) h
  rw [Row,outcome_digits,parse_game]
  exact ⟨iff_of_false (mt ep_bounded hn) (by decide),iff_of_false hn (by decide),hp⟩

theorem row286 : Row (digits Small286.rules) false false false := by
  apply row_unbounded _ Small286.unbounded
  refine iff_of_false ?_ (by decide)
  rintro ⟨t,p,hp,h⟩
  exact Small286.nonperiodic_outcomes ⟨t,p,hp,fun n hn => Iff.of_eq (h n hn).symm⟩

theorem row286_family {S : Nat} (hr : S%40=0) :
    Row (digits (Shift286.rules S)) false false false := by
  apply row_unbounded _ (Shift286.unbounded hr)
  refine iff_of_false ?_ (by decide)
  rintro ⟨t,p,hp,h⟩
  exact Shift286.nonperiodic_outcomes hr ⟨t,p,hp,fun n hn => Iff.of_eq (h n hn).symm⟩

theorem row466_family {S : Nat} (hr : S%64=0) :
    Row (digits (Shift466.rules S)) false false true := by
  apply row_unbounded _ (Shift466.unbounded hr)
  exact iff_of_true ⟨467+S,64,by decide,
    fun n hn => propext ((Shift466.exact_outcomes hr).1 n hn).symm⟩ rfl

theorem row466 : Row (digits Small466.rules) false false true := by
  simpa only [Shift466.base_rules] using row466_family (S:=0) (by decide)

theorem bounded_row {w : OctalWord} {M : Nat} (hf : Facts (parse w) M)
    (p : Bool) (hp : WinningProblem w ↔ p=true) : Row w false true p :=
  ⟨iff_of_false hf.never (by decide),iff_of_true ⟨529,hf.maximum.1⟩ rfl,hp⟩

/-- A single family of codes u 0^(tP) 2. Arbitrarily late adjacent inputs
    t,t+1 realize the two bounded nonperiodic rows, respectively. Both
    have exactly the same maximum 529 and sole split amount 77225. -/
theorem adjacent : ∃ u M, 0<M ∧
    (∀ t, Facts (parse (rulerWord u (M*C) t)) M) ∧
    ∀ B, ∃ t, B≤t ∧
      Row (rulerWord u (M*C) t) false true false ∧
      Row (rulerWord u (M*C) (t+1)) false true true := by
  obtain ⟨u,M,hc,_,_,_,_,_,hf,_⟩ := maximal
  refine ⟨u,M,hc.2.1,hc.2.2.1,fun B => ?_⟩
  obtain ⟨t,ht,hn⟩ := large_failure hf (B+1)
  have hy : letters u (M*C) (t+1) := by
    apply Classical.byContradiction
    intro h
    have h01 := near_unique hc (s:=t) (i:=0) (j:=1) (by omega) (by omega) hn h
    omega
  exact ⟨t,by omega,bounded_row (hc.2.2.1 t) _ (iff_of_false hn (by decide)),
    bounded_row (hc.2.2.1 (t+1)) _ (iff_of_true hy rfl)⟩

/-- No other relation holds between the three truth values. -/
theorem five (s b p : Bool) :
    (∃ w : List (Fin 8), Row w s b p) ↔ (s=true → b=true ∧ p=true) := by
  refine ⟨fun ⟨_,h⟩ => forward h,fun h => ?_⟩
  obtain ⟨u,M,_,_,hh⟩ := adjacent
  obtain ⟨t,_,h0,h1⟩ := hh 0
  cases s with
  | true =>
    obtain ⟨rfl,rfl⟩ := h rfl
    exact ⟨_,row_yes⟩
  | false =>
    cases b <;> cases p
    · exact ⟨_,row286⟩
    · exact ⟨_,row466⟩
    · exact ⟨_,h0⟩
    · exact ⟨_,h1⟩

#print axioms ep_bounded
#print axioms ep_outcome
#print axioms forward
#print axioms subtraction
#print axioms row_yes
#print axioms row286
#print axioms row286_family
#print axioms row466
#print axioms row466_family
#print axioms adjacent
#print axioms five
end StopOctal.Profile

