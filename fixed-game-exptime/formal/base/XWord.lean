import ShortClock

namespace FixedOctal.Board
open Octal.Binary.Short Octal.Binary.Short.Board Octal.Binary.Short.Board.Literal
open Octal.Binary.Short.Board.Timing Numerical
open StopOctal

def digits (L s : Nat) (f g : Nat→Bool) : List Nat :=
  (List.range L).map fun i => digit (f (i+1)) (g (i+1)) (decide (i+1=s))

def appendDigit (v : List Nat) (T : Nat) : List Nat :=
  v ++ List.replicate (T-v.length-1) 0 ++ [2]

def parseWord (v : List Nat) : Rules :=
  ⟨v.length,fun d => v[d-1]?.getD 0⟩

theorem digits_length (L s : Nat) (f g : Nat→Bool) : (digits L s f g).length=L := by
  simp [digits]

theorem append_length {v : List Nat} {T : Nat} (h : v.length<T) :
    (appendDigit v T).length=T := by simp [appendDigit];omega

theorem appendix_digit {e : Edits} {L n : Nat} (hn : 0<n) (ht : n≤e.terminal)
    (he : L<e.terminal) (hs : e.split≤L) (hw : ∀i,L<i→e.whole i=false)
    (hu : ∀i,L<i→e.unary i=false) :
    (parseWord (appendDigit (digits L e.split e.whole e.unary) e.terminal)).digit n=
       (e.rules true true).digit n := by
  let v := digits L e.split e.whole e.unary
  have vl : v.length=L := digits_length _ _ _ _
  change (appendDigit v e.terminal)[n-1]?.getD 0=_
  by_cases h : n≤L
  · unfold appendDigit
    rw [List.getElem?_append_left (by simp only [List.length_append,List.length_replicate,vl];omega),
      List.getElem?_append_left (by rw [vl];omega)]
    change ((List.range L).map _)[n-1]?.getD 0=_
    rw [List.getElem?_map,List.getElem?_range (by omega)]
    change digit (e.whole (n-1+1)) (e.unary (n-1+1)) (decide (n-1+1=e.split))=_
    rw [show n-1+1=n by omega]
    simp [Edits.rules,show n≠e.terminal by omega]
  · unfold appendDigit
    by_cases u : n=e.terminal
    · subst n
      rw [List.getElem?_append_right (by simp only [List.length_append,List.length_replicate,vl];omega)]
      simp only [List.length_append,List.length_replicate,vl]
      rw [show e.terminal-1-(L+(e.terminal-L-1))=0 by omega]
      exact (e.terminal_digit true).symm
    · rw [List.getElem?_append_left (by simp only [List.length_append,List.length_replicate,vl];omega),
        List.getElem?_append_right (by rw [vl];omega),vl,List.getElem?_replicate]
      simp [Edits.rules,hw n (by omega),hu n (by omega),u,digit,show n≠e.split by omega]
      split <;> rfl

theorem appendix_game {e : Edits} {L : Nat} (he : L<e.terminal) (hs : e.split≤L)
    (hw : ∀i,L<i→e.whole i=false) (hu : ∀i,L<i→e.unary i=false) :
    game (parseWord (appendDigit (digits L e.split e.whole e.unary) e.terminal))=
      game (e.rules true true) := by
  let R := parseWord (appendDigit (digits L e.split e.whole e.unary) e.terminal)
  have l : R.width=e.terminal := append_length (by rw [digits_length];exact he)
  have a (k n : Nat) : allow R k n↔allow (e.rules true true) k n := by
    by_cases h : 0<n
    · by_cases t : n≤e.terminal
      · have p : R.digit n=(e.rules true true).digit n := appendix_digit h t he hs hw hu
        simp [allow,l,h,t,p,Edits.rules]
      · simp [allow,l,t,Edits.rules]
    · simp [allow,h]
  funext n
  apply game_unique
  intro k
  refine (game_spec _ _).convert (fun z => ?_)
  change MoveValue R (game R) k z ↔ MoveValue (e.rules true true) (game R) k z
  simp only [MoveValue,a]

def prefixLen (w : Nat) := (3*(origin w*(layout w).C)).toNat

noncomputable def fixedPrefix {w : Nat} (D : CircuitPins w) : List Nat :=
  digits (prefixLen w) (removal w).toNat (Wires.asBit (Whole w)) (Wires.asBit D.wires.Unary)

noncomputable def literalWord {w : Nat} (D : CircuitPins w) (c : Clock w) : List Nat :=
  appendDigit (fixedPrefix D) (D.edit c).terminal

theorem literal_game {w : Nat} (D : CircuitPins w) (c : Clock w) :
    game (parseWord (literalWord D c))=game ((D.edit c).rules true true) := by
  have span := origin_span w
  have scale := (frame w).scale
  have q := c.bounds.1
  unfold literalWord fixedPrefix
  rw [←D.fixed_split c,←D.fixed_whole c,←D.fixed_unary c]
  refine appendix_game ?_ ?_ ?_ ?_
  · rw [D.slot,prefixLen];omega
  · rw [D.fixed_split,prefixLen];omega
  · intro i hi
    rw [D.fixed_whole]
    cases h : Wires.asBit (Whole w) i
    · rfl
    · have := (whole_range w ((Wires.bit_iff _ _).mp h)).2.2
      unfold prefixLen at hi
      omega
  · intro i hi
    rw [D.fixed_unary]
    cases h : Wires.asBit D.wires.Unary i
    · rfl
    · have := (D.wires.unary_range ((Wires.bit_iff _ _).mp h)).2.2
      unfold prefixLen at hi
      omega

end FixedOctal.Board
