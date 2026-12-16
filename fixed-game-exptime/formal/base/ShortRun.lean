import ShortClock

/-! Boolean constraints visible at the repeated high positions. These
equations describe the internal rails only; the actual NOR and copy
laws are certified separately by Flow. -/
namespace FixedOctal.Board
open Octal.Binary.Short Octal.Binary.Short.Board Octal.Binary.Short.Board.Literal

def outputSite (w : Nat) : Site w := ⟨.Z,none,none⟩

structure Run {w : Nat} (S : Signals w) : Prop where
  master : ∀ n, S.on (lane w .T (.key .master)) n=true
  u : ∀ (t : Port w) (n : Nat), t≠.key .master →
    S.on (lane w .U t) n = S.bit (lane w .Y t) n
  t : ∀ (i : Port w) (n : Nat), i≠.key .master →
    S.on (lane w .T i) n = S.bit (lane w .X i) n
  reserveU : ∀ j n,S.on (lane w .U (.key (.reserve j))) n=false
  reserveT : ∀ j n,S.on (lane w .T (.key (.reserve j))) n=false
  k : ∀ (i : Port w) (j : A w) (n : Nat), isPrimary w i=true →
    (S.on (sumSite w false i j) n=true ↔
      ∃ h l : Nat,h+l=n ∧ S.on (lane w .T i) h=true ∧ S.on (lane w .T (.aux j)) l=true)
  b : ∀ (i : Port w) (j : A w) (n : Nat), isPrimary w i=true →
    S.on (joinSite w i j) n = S.on (sumSite w false i j) n
  z : ∀ n,S.on (outputSite w) n = S.bit (lane w .X (.key .final)) n
  seed : ∃ j : A w,S.on (lane w .T (.aux j)) 0=true

end FixedOctal.Board

