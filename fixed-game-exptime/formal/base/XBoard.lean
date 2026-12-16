import ShortOdd
import Std.Tactic

namespace FixedOctal.Board
open Octal.Binary.Short Octal.Binary.Short.Board Octal.Binary.Short.Board.Literal
open Octal.Binary.Short.Board.Timing

/-- A phase-labelled description of marks before any game values are known. -/
structure Paint (w : Nat) where
  value : Site w → Int → Option Nat
  occurrence : ∀ x k z, value x k=some z →
    Occurs (layout w).R (layout w).C x.tag k
  range : ∀ x k z, value x k=some z → 4≤z ∧ z≤14
  low : Nat → Nat
  low_range : ∀ n, low n<4
  low_par : ∀ n, low n%2=n%2

namespace Paint
variable {w : Nat} (P : Paint w)

def highAt (n z : Nat) :=
  ∃ x : Site w, legal x ∧ P.value x ((n:Int)-addr w x)=some z

theorem high_unique {n z v : Nat} (h : P.highAt n z) (g : P.highAt n v) : z=v := by
  obtain ⟨a,ha,pa⟩ := h
  obtain ⟨b,hb,pb⟩ := g
  have u := Numerical.high_unique w ha hb (P.occurrence _ _ _ pa) (P.occurrence _ _ _ pb) (by omega)
  have ab := u.1
  subst b
  rw [pa] at pb
  exact Option.some.inj pb

theorem high_past {n z : Nat} (h : P.highAt n z) : 2*(layout w).C<(n:Int) := by
  obtain ⟨a,ha,hv⟩ := h
  have t := (Numerical.timed w a ha).site (Numerical.frame w) (P.occurrence _ _ _ hv)
  omega

noncomputable def label (n : Nat) : Nat := by
  classical
  exact if p : ∃ z,P.highAt n z then Classical.choose p else P.low n

theorem marked {n z : Nat} (h : P.highAt n z) : P.label n=z := by
  classical
  have e : ∃ u,P.highAt n u := ⟨z,h⟩
  rw [label,dite_eq_left e]
  exact P.high_unique (Classical.choose_spec e) h

theorem unmarked {n : Nat} (h : ¬∃ z,P.highAt n z) : P.label n=P.low n := by
  classical
  simp [label,h]

theorem label_high {n : Nat} (h : 4≤P.label n) : P.highAt n (P.label n) := by
  by_cases q : ∃ z,P.highAt n z
  · obtain ⟨z,hz⟩ := q
    rw [P.marked hz]
    exact hz
  · have u := P.low_range n
    rw [P.unmarked q] at h
    omega

theorem bounds (n : Nat) : P.label n≤14 := by
  by_cases q : 4≤P.label n
  · obtain ⟨a,_,h⟩ := P.label_high q
    exact (P.range a _ _ h).2
  · omega

theorem parity {n : Nat} (h : P.label n<4) : P.label n%2=n%2 := by
  have u : ¬∃ z,P.highAt n z := by
    rintro ⟨z,p⟩
    have k := P.marked p
    obtain ⟨a,_,g⟩ := p
    have := (P.range a _ _ g).1
    omega
  rw [P.unmarked u]
  exact P.low_par n

theorem short_odd_no_high {n k : Nat} (hk : k<2*(layout w).R.toNat) (ho : k%2=1)
    (p : k<n) (h : 4≤P.label n) : P.label (n-k)<4 := by
  by_cases u : P.label (n-k)<4
  · exact u
  exfalso
  obtain ⟨a,ha,pa⟩ := P.label_high h
  obtain ⟨b,hb,pb⟩ := P.label_high (by omega : 4≤P.label (n-k))
  have e : addr w a+((n:Int)-addr w a)-(addr w b+((↑(n-k):Int)-addr w b))=(k:Int) := by omega
  have o : (k:Int)%2=1 := by omega
  have q := Numerical.short_odd w ha hb (P.occurrence _ _ _ pa) (P.occurrence _ _ _ pb) (by rw [e];exact o)
  rw [e] at q
  have r := (layout w).rpos
  exact q ⟨by omega,by omega⟩

end Paint
end FixedOctal.Board
