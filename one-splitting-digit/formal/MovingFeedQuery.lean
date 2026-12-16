import MovingFeedBits

/-! A clean transducer acts on every nonempty prefix. Its entire result
is one flag followed by that same prefix, ready for the next overwrite.
A bounded search uses only arithmetic on finite input. -/
namespace Moving.Feed
open StopOctal Binary Effective Moving.Serial
open StopOctal.Second.Universal (unrank unrank_ready)

def scan (n : Nat) (P : Nat → Bool) :=
  recur false (fun i v => v || P i) n

theorem scan_eq (n : Nat) (P : Nat → Bool) :
    scan n P=true ↔ ∃ i, i<n ∧ P i=true := by
  induction n with
  | zero => simp [scan,recur]
  | succ n ih =>
    change (scan n P || P n)=true ↔ _
    rw [Bool.or_eq_true,ih]
    constructor
    · rintro (⟨i,hi,ha⟩|ha)
      · exact ⟨i,by omega,ha⟩
      · exact ⟨n,by omega,ha⟩
    · rintro ⟨i,hi,ha⟩
      by_cases he : i=n
      · exact .inr (he ▸ ha)
      · exact .inl ⟨i,by omega,ha⟩

variable {X : Type} {C : Context X} {w : X → Bits} {p e n : X → Nat}

theorem scan_ready (hn : Number C n) {P : X → Nat → Bool}
    (hp : ∀ j, C.size≤j → Boolean (C.extend (prodCode num bit) j)
      (fun z => P z.1 z.2.1)) :
    Boolean C (fun x => scan (n x) (P x)) := by
  exact primitive bit (z:=fun _ => false) (s:=fun x i v => v || P x i)
    hn (bool C false) (fun j hj => Boolean.disj (current_value C bit j) (hp j hj))

theorem binary_ready (hw : Computes C w) : Number C (fun x => binary (w x)) :=
  hw.rank.inc.sub ((numer C 2).pow (Source.length_bits hw))

theorem fits_ready (hw : Computes C w) (hn : Number C n) :
    Boolean C (fun x => fitsDen (w x) (n x)) := by
  have a := binary_ready hw
  have b := (numer C 51).mul ((numer C 2).pow (Source.length_bits hw))
  exact ((hn.le a).conj ((a.mul hn).le b)).conj (b.lt (a.inc.mul hn))

def label (P : Pulse) (e t j : Nat) :=
  (decide (j=0) && P.R (unrank e) t) ||
  (decide (j=1) && P.D (unrank e) t) ||
  (decide (j=2) && P.H (unrank e) t)

def ticket (P : Pulse) (w : Bits) (p e : Nat) :=
  let y := den (width p e)
  fitsDen w y && decide (y*y≤w.length/3) &&
    label P e (w.length/3-y*y) (w.length%3)

def fires (P : Pulse) (w : Bits) :=
  scan w.length fun p => scan w.length fun e => ticket P w p e

theorem residue (hn : Number C n) : Number C (fun x => n x%3) := by
  apply (hn.sub ((numer _ 3).mul (Ground.third hn))).eq
  intro x
  dsimp only
  rw [Nat.mod_def]

theorem ticket_ready (P : Pulse) (hw : Computes C w) (hp : Number C p) (he : Number C e) :
    Boolean C (fun x => ticket P (w x) (p x) (e x)) := by
  have a := ((numer C 2).pow hp).mul (((numer C 2).mul he).inc)
  have y := ((numer C 256).mul a).inc
  have l := Source.length_bits hw
  have t := (Ground.third l).sub (y.mul y)
  have j := residue l
  have r := unrank_ready he
  have o := ((j.equals (numer C 0)).conj (P.hr r t)).disj
    ((j.equals (numer C 1)).conj (P.hd r t))
  exact ((fits_ready hw y).conj ((y.mul y).le (Ground.third l))).conj
    (o.disj ((j.equals (numer C 2)).conj (P.hh r t)))

theorem fires_ready (P : Pulse) (hw : Computes C w) :
    Boolean C (fun x => fires P (w x)) := by
  unfold fires
  apply scan_ready (Source.length_bits hw)
  intro i _
  have w' := hw.lift (prodCode num bit) i
  apply scan_ready (Source.length_bits w')
  intro j _
  exact ticket_ready P (w'.lift (prodCode num bit) j)
    ((current_count C bit i).lift (prodCode num bit) j) (current_count _ bit j)

def result (P : Pulse) (w : Bits) := fires P w :: w

theorem processor (P : Pulse) : Transducer.Computes (result P) := by
  have h := input_value (id : Bits → Bits)
  apply Transducer.of_effective
  apply ((fires_ready P h).cond (h.cons true) (h.cons false)).eq
  intro v
  simp [result]
  cases fires P v <;> rfl

end Moving.Feed
