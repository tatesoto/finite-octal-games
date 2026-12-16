import EffectiveChain

/-! Faithful data representations and register realizability with
input-dependent types, including variable-size finite domains. -/
namespace StopOctal.Effective
open StopOctal.Binary

class Serial (A : Type) where
  pack : A → Bits
  inj : ∀ {x y : A}, pack x=pack y → x=y

export Serial (pack)

theorem pair_inj (a b c d : Bits) :
    pair a b=pair c d ↔ a=c ∧ b=d := by
  induction a generalizing c with
  | nil => cases c <;> simp [pair_nil,pair_cons]
  | cons x xs ih =>
    cases c with
    | nil => simp [pair_cons,pair_nil]
    | cons y ys => simp [pair_cons,ih,and_assoc]

theorem pack_inj {A : Type} [Serial A] {x y : A} : pack x=pack y ↔ x=y :=
  ⟨Serial.inj,congrArg _⟩

theorem num_inj {x y : Nat} (h : num x=num y) : x=y := by
  simpa [num] using congrArg List.length h

instance : Serial Nat := ⟨num,num_inj⟩

instance : Serial Bool where
  pack := bit
  inj := by intro x y h;simpa [bit] using h

instance (n : Nat) : Serial (Fin n) where
  pack := finNum
  inj := by intro x y h;exact Fin.ext (num_inj h)

instance {A B : Type} [Serial A] [Serial B] : Serial (A × B) where
  pack v := pair (pack v.1) (pack v.2)
  inj := by
    intro x y h
    obtain ⟨h1,h2⟩ := (pair_inj _ _ _ _).mp h
    exact Prod.ext (Serial.inj h1) (Serial.inj h2)

instance {A : Type} [Serial A] : Serial (Option A) where
  pack
    | none => []
    | some a => true::pack a
  inj := by
    intro x y h
    cases x <;> cases y <;> simp [pack_inj] at h ⊢
    exact h

theorem chain_inj {A : Type} [Serial A] {x y : List A} :
    chain pack x=chain pack y → x=y := by
  induction x generalizing y with
  | nil =>
    cases y with
    | nil => exact fun _ => rfl
    | cons a t =>
      intro h
      exact False.elim (chain_ne _ _ ((pair_inj _ _ _ _).mp h).2.symm)
  | cons a t ih =>
    cases y with
    | nil =>
      intro h
      exact False.elim (chain_ne _ _ ((pair_inj _ _ _ _).mp h).2)
    | cons b u =>
      intro h
      obtain ⟨ha,ht⟩ := (pair_inj _ _ _ _).mp h
      rw [Serial.inj ha,ih ht]

instance {A : Type} [Serial A] : Serial (List A) := ⟨chain pack,chain_inj⟩

variable {X Y : Type} {C : Context X} {D : Context Y}
variable {A B : X → Type} [∀ x, Serial (A x)] [∀ x, Serial (B x)]

def Gets (C : Context X) {A : X → Type} [∀ x, Serial (A x)] (f : ∀ x, A x) :=
  Computes C (fun x => pack (f x))

variable {f g : ∀ x, A x}

theorem Gets.bits (h : Gets C f) : Computes C (fun x => pack (f x)) := h

theorem Gets.eq (h : Gets C f) (e : ∀ x, f x=g x) : Gets C g :=
  (funext e : f=g) ▸ h

theorem Gets.weaken {p : Y → X} (h : Gets C f) (e : Extends C D p) :
    Gets D (fun y => f (p y)) := h.bits.weaken e

theorem known {V : Type} [Serial V] (C : Context X) (v : V) :
    Gets C (fun _ => v) := constant C (pack v)

theorem Gets.prod (h : Gets C f) {g : ∀ x, B x} (k : Gets C g) :
    Gets C (fun x => (f x,g x)) := h.bits.pair k.bits

theorem Gets.fst {v : ∀ x, A x × B x} (h : Gets C v) :
    Gets C (fun x => (v x).1) :=
  first_pair (g:=fun x => pack (v x).2) h.bits

theorem Gets.snd {v : ∀ x, A x × B x} (h : Gets C v) :
    Gets C (fun x => (v x).2) :=
  second_pair (f:=fun x => pack (v x).1) h.bits

theorem Gets.some (h : Gets C f) : Gets C (fun x => some (f x)) := h.bits.cons true

theorem Gets.nil (C : Context X) : Gets C (fun x => ([] : List (A x))) :=
  constant C (pair [] [])

theorem Gets.cons (h : Gets C f) {t : ∀ x, List (A x)} (k : Gets C t) :
    Gets C (fun x => f x::t x) := h.bits.pair k.bits

theorem Gets.enum {k : X → Nat} {i : ∀ x, Fin (k x)} (h : Gets C i) :
    Gets C (fun x => (i x).val) := h

theorem Gets.fin {k : X → Nat} {i : ∀ x, Fin (k x)} (h : Gets C (fun x => (i x).val)) :
    Gets C i := h

theorem Gets.nat {u : X → Nat} (h : Gets C u) : Number C u := h

theorem Gets.bool {u : X → Bool} (h : Gets C u) : Boolean C u := h

theorem Gets.cond {b : X → Bool} (hb : Gets C b) (h : Gets C f) (k : Gets C g) :
    Gets C (fun x => if b x then f x else g x) :=
  (hb.bool.cond h.bits k.bits).eq (fun x => by dsimp only; cases b x <;> rfl)

theorem Gets.pull (h : Gets C f) (p : Y → X) :
    Gets (C.pull p) (fun y => f (p y)) := h.bits.pull p

theorem extends_pull (C : Context X) (p : Y → X) :
    Extends C (C.pull p) p := ⟨Nat.le_refl _,fun h => h⟩

def rankBits : Bits → Nat
  | [] => 0
  | false::t => rankBits t*2+1
  | true::t => rankBits t*2+2

theorem rankBits_inj {s t : Bits} (h : rankBits s=rankBits t) : s=t := by
  induction s generalizing t with
  | nil =>
    cases t with
    | nil => rfl
    | cons b t => cases b <;> simp [rankBits] at h
  | cons b s ih =>
    cases t with
    | nil => cases b <;> simp [rankBits] at h
    | cons c t =>
      cases b <;> cases c <;> simp only [rankBits] at h <;>
        first | omega | exact congrArg _ (ih (t:=t) (by omega))

theorem Computes.rank {u : X → Bits} (hu : Computes C u) :
    Number C (fun x => rankBits (u x)) := by
  let op (_ : X) (n : Nat) (b : Bool) := n*2+(if b then 2 else 1)
  have h := fold (repr:=num) (init:=fun _ => 0) (step:=op)
    hu.reverse (numer C 0) (fun n _ b =>
      Number.add (Number.mul (current _ _ _) (numer _ 2)) (numer _ (if b then 2 else 1)))
  apply h.eq
  intro x
  apply congrArg num
  dsimp only
  induction u x with
  | nil => rfl
  | cons b xs ih =>
    rw [List.reverse_cons,List.foldl_append,ih]
    cases b <;> rfl

theorem Gets.equals [∀ x, DecidableEq (A x)] (h : Gets C f) (k : Gets C g) :
    Gets C (fun x => decide (f x=g x)) := by
  apply (h.bits.rank.equals k.bits.rank).eq
  intro x
  apply congrArg bit
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  exact ⟨fun he => Serial.inj (rankBits_inj he),fun he => by rw [he]⟩

/-- Branch bodies are required only on their valid domains. -/
theorem by_test {P : X → Prop} [∀ x, Decidable (P x)]
    (hp : Gets C (fun x => decide (P x)))
    (yes : ∀ {Y : Type} {D : Context Y} {p : Y → X},
      Extends C D p → (∀ y, P (p y)) → Gets D (fun y => f (p y)))
    (no : ∀ {Y : Type} {D : Context Y} {p : Y → X},
      Extends C D p → (∀ y, ¬P (p y)) → Gets D (fun y => f (p y))) :
    Gets C f := by
  intro n hn
  obtain ⟨B,hB⟩ := hp.bool n hn
  have hy := yes (extends_pull C (Subtype.val : {x // P x} → X)) (fun y => y.property)
  have ho := no (extends_pull C (Subtype.val : {x // ¬P x} → X)) (fun y => y.property)
  obtain ⟨T,hT⟩ := hy.bits n hn
  obtain ⟨F,hF⟩ := ho.bits n hn
  refine ⟨Assembler.seq B (Assembler.branch n Assembler.skip F T),?_⟩
  intro x s hx hs
  apply (hB x s hx hs).seq
  apply Assembler.branch_bit (Assembler.set_here _ _ _) _ Assembler.skip
  rw [Assembler.overwrite,Assembler.restore hs.absent]
  dsimp only
  by_cases hh : P x
  · simp [hh]
    exact hT ⟨x,hh⟩ s hx hs
  · simp [hh]
    exact hF ⟨x,hh⟩ s hx hs

end StopOctal.Effective


