import DataFold

/-! Elementary bounded list computations over input-dependent types. -/
namespace StopOctal.Effective
open StopOctal.Binary

variable {X : Type} {C : Context X}
variable {A B : X → Type} [∀ x, Serial (A x)] [∀ x, Serial (B x)]
variable {s t : ∀ x, List (A x)}

theorem Gets.reverse (hs : Gets C s) : Gets C (fun x => (s x).reverse) := by
  apply (hs.foldl (Gets.nil C (A:=A)) (fun _ l a => a::l)
    (fun _ _ _ hl ha => ha.cons hl)).eq
  intro x
  simp

theorem Gets.foldr {z : ∀ x, B x} (hs : Gets C s) (hz : Gets C z)
    (op : ∀ x, A x → B x → B x)
    (hop : ∀ {Y : Type} {D : Context Y} {p : Y → X}, Extends C D p →
      ∀ (a : ∀ y, A (p y)) (b : ∀ y, B (p y)), Gets D a → Gets D b →
        Gets D (fun y => op (p y) (a y) (b y))) :
    Gets C (fun x => (s x).foldr (op x) (z x)) :=
  (hs.reverse.foldl hz (fun x b a => op x a b)
    (fun e b a hb ha => hop e a b ha hb)).eq (fun _ => List.foldl_reverse)

theorem Gets.append (hs : Gets C s) (ht : Gets C t) :
    Gets C (fun x => s x ++ t x) := by
  apply (hs.foldr ht (fun _ a l => a::l) (fun _ _ _ ha hl => ha.cons hl)).eq
  intro x
  induction s x with
  | nil => rfl
  | cons a l ih => simp [ih]

theorem Gets.map (hs : Gets C s) (op : ∀ x, A x → B x)
    (hop : ∀ {Y : Type} {D : Context Y} {p : Y → X}, Extends C D p →
      ∀ a : ∀ y, A (p y), Gets D a → Gets D (fun y => op (p y) (a y))) :
    Gets C (fun x => (s x).map (op x)) := by
  apply (hs.foldr (Gets.nil C (A:=B)) (fun x a l => op x a::l)
    (fun e a _ ha hl => (hop e a ha).cons hl)).eq
  intro x
  simp

theorem Gets.flatMap (hs : Gets C s) (op : ∀ x, A x → List (B x))
    (hop : ∀ {Y : Type} {D : Context Y} {p : Y → X}, Extends C D p →
      ∀ a : ∀ y, A (p y), Gets D a → Gets D (fun y => op (p y) (a y))) :
    Gets C (fun x => (s x).flatMap (op x)) := by
  apply (hs.foldr (Gets.nil C (A:=B)) (fun x a l => op x a++l)
    (fun e a _ ha hl => (hop e a ha).append hl)).eq
  intro x
  simp [List.flatMap_def]

theorem Gets.filter (hs : Gets C s) (op : ∀ x, A x → Bool)
    (hop : ∀ {Y : Type} {D : Context Y} {p : Y → X}, Extends C D p →
      ∀ a : ∀ y, A (p y), Gets D a → Gets D (fun y => op (p y) (a y))) :
    Gets C (fun x => (s x).filter (op x)) := by
  apply (hs.foldr (Gets.nil C (A:=A)) (fun x a l => if op x a then a::l else l)
    (fun e a _ ha hl => (hop e a ha).cond (ha.cons hl) hl)).eq
  intro x
  induction s x with
  | nil => rfl
  | cons a l ih => rw [List.foldr_cons,List.filter_cons,ih]

theorem Gets.any (hs : Gets C s) (op : ∀ x, A x → Bool)
    (hop : ∀ {Y : Type} {D : Context Y} {p : Y → X}, Extends C D p →
      ∀ a : ∀ y, A (p y), Gets D a → Gets D (fun y => op (p y) (a y))) :
    Gets C (fun x => (s x).any (op x)) := by
  apply (hs.foldr (known C false) (fun x a l => op x a || l)
    (fun e a _ ha hl => (hop e a ha).bool.disj hl.bool)).eq
  intro x
  induction s x with
  | nil => rfl
  | cons a l ih => simp [ih]

theorem Gets.contains [∀ x, DecidableEq (A x)] (hs : Gets C s)
    {a : ∀ x, A x} (ha : Gets C a) :
    Gets C (fun x => (s x).contains (a x)) := by
  apply (hs.any (fun x b => decide (b=a x))
    (fun e _ hb => hb.equals (ha.weaken e))).eq
  intro x
  apply Bool.eq_iff_iff.mpr
  simp

theorem Gets.idxOf [∀ x, DecidableEq (A x)] (hs : Gets C s)
    {a : ∀ x, A x} (ha : Gets C a) :
    Gets C (fun x => (s x).idxOf (a x)) := by
  apply (hs.foldr (known C (0:Nat))
    (fun x b n => if decide (b=a x) then 0 else n+1)
    (fun e _ _ hb hn => (hb.equals (ha.weaken e)).cond (known _ _) hn.nat.inc)).eq
  intro x
  induction s x with
  | nil => rfl
  | cons b l ih => rw [List.foldr_cons,ih,List.idxOf_cons];simp

theorem Gets.length (hs : Gets C s) : Gets C (fun x => (s x).length) := by
  apply (hs.foldr (known C (0:Nat)) (fun _ _ n => n+1)
    (fun _ _ _ _ hn => hn.nat.inc)).eq
  intro x
  induction s x with
  | nil => rfl
  | cons b l ih => simp [ih]

theorem Gets.sum {l : X → List Nat} (h : Gets C l) : Gets C (fun x => (l x).sum) := by
  apply (h.foldr (known C (0:Nat)) (fun _ a n => a+n)
    (fun _ _ _ ha hn => ha.nat.add hn.nat)).eq
  intro x
  induction l x with
  | nil => rfl
  | cons b l ih => simp [ih]

theorem Gets.range {n : X → Nat} (h : Gets C n) :
    Gets C (fun x => List.range (n x)) := by
  have he : Computes C (fun x => pack (recur ([] : List Nat)
      (fun i l => l ++ [i]) (n x))) := by
    apply primitive (A:=List Nat) pack (s:=fun _ i l => l ++ [i])
      (z:=fun _ => []) h.nat (constant C _)
    intro k _
    let D := C.extend (prodCode num (pack (A:=List Nat))) k
    have hu : Gets D (fun p => p.2.2) := current_value _ _ _
    have hi : Gets D (fun p => p.2.1) := current_count _ _ _
    exact hu.append (hi.cons (Gets.nil D))
  apply Gets.eq (f:=fun x => recur ([] : List Nat) (fun i l => l ++ [i]) (n x)) he
  intro x
  induction n x with
  | zero => rfl
  | succ i ih => rw [recur,ih,List.range_succ]

theorem fin_list_pack {n : Nat} (s : List (Fin n)) :
    pack s=pack (s.map Fin.val) := by
  induction s with
  | nil => rfl
  | cons x s ih =>
    change pair (finNum x) (pack s)=pair (num x.val) (pack (s.map Fin.val))
    rw [ih]
    rfl

theorem Gets.finRange {n : X → Nat} (h : Gets C n) :
    Gets C (fun x => List.finRange (n x)) := by
  apply h.range.bits.eq
  intro x
  rw [fin_list_pack]
  apply congrArg pack
  apply List.ext_getElem (by simp)
  intro i hi hj
  simp

end StopOctal.Effective


