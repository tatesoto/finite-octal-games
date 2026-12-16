import ShortStencil

/-! Compiling any finite alphabet update. Components at different sites
are allowed to reference a common unknown field only through predecessor
translations; all truth tables are ordinary same-site finite disjunctions. -/
namespace FixedOctal.Synthesis
open Pack

class Alphabet (A : Type) where
  values : List A
  complete : ∀ a,a∈values

namespace Alphabet
variable {A B : Type}

instance (n : Nat) : Alphabet (Fin n) := ⟨List.finRange n,fun _ => by simp⟩
instance : Alphabet Bool := ⟨[false,true],fun b => by cases b <;> simp⟩
instance [Alphabet A] : Alphabet (Option A) :=
  ⟨none::(values (A:=A)).map some,by
    intro a
    cases a with
    | none => simp
    | some a => exact .tail _ (List.mem_map.mpr ⟨a,complete a,rfl⟩)⟩
instance [Alphabet A] [Alphabet B] : Alphabet (A × B) :=
  ⟨(values (A:=A)).flatMap (fun a => (values (A:=B)).map (fun b => (a,b))),by
    rintro ⟨a,b⟩
    exact List.mem_flatMap.mpr ⟨a,complete a,List.mem_map.mpr ⟨b,complete b,rfl⟩⟩⟩
end Alphabet

variable {P A B : Type} {τ : P → Nat} {Γ : List (Lang P)}

def Codes (τ : P → Nat) (Γ : List (Lang P)) (f : Point → A) : Prop :=
  ∀ a,Region τ Γ (fun x => f x=a)

def names [Alphabet A] (f : Point → A) : List (Lang P) :=
  Alphabet.values.map (fun a => mark (fun x => f x=a))

namespace Codes

variable {f : Point → A} {g : Point → B}

theorem congr {f' : Point → A} (h : Codes τ Γ f) (e : ∀ x,f x=f' x) :
    Codes τ Γ f' := (funext e) ▸ h

theorem pair (h : Codes τ Γ f) (k : Codes τ Γ g) :
    Codes τ Γ (fun x => (f x,g x)) := by
  rintro ⟨a,b⟩
  exact Region.congr (Region.and (h a) (k b)) (fun _ => by simp)

theorem truth (H : World τ) (p : Prop) : Region τ Γ (fun _ => p) := by
  by_cases h : p
  · exact Region.congr (Region.top H) (fun _ => by simp [h])
  · exact Region.congr Region.bot (fun _ => by simp [h])

theorem test [Alphabet A] (h : Codes τ Γ f) (T : A→Prop) :
    Region τ Γ (fun x => T (f x)) := by
  classical
  let l := Alphabet.values.filter (fun a => decide (T a))
  apply Region.congr (Region.union l (f:=fun a x => f x=a) (fun a _ => h a))
  intro x
  simp [l,Alphabet.complete]

theorem map [Alphabet A] (h : Codes τ Γ f) (u : A → B) :
    Codes τ Γ (fun x => u (f x)) :=
  fun b => h.test (fun a => u a=b)

theorem bool (H : World τ) {b : Point → Bool} (h : Region τ Γ (fun x => b x=true)) :
    Codes τ Γ b := by
  intro v
  cases v
  · exact Region.congr (Region.not H h) (fun x => by cases b x <;> decide)
  · exact h

theorem flag (H : World τ) {p : Point → Prop} [d : DecidablePred p] (h : Region τ Γ p) :
    Codes τ Γ (fun x => decide (p x)) :=
  bool H (Region.congr h (fun _ => by simp))

theorem member [Alphabet A] (f : Point → A) (a : A) :
    mark (P:=P) (fun x => f x=a)∈names f :=
  List.mem_map.mpr ⟨a,Alphabet.complete a,rfl⟩

theorem tie [Alphabet A] (h : Codes τ (names f) f) : Codes τ [] f := by
  have p : ∀ c∈names f, Ready τ (names f) c := by
    intro c hc
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hc
    exact h a
  exact fun a => Synthesis.tie p _ (member f a)

def backI (f : Point → Option A) (x : Point) : Option A :=
  if 0<x.i then f ⟨x.i-1,x.j,x.r⟩ else none
def backJ (f : Point → Option A) (x : Point) : Option A :=
  if 0<x.j then f ⟨x.i,x.j-1,x.r⟩ else none

theorem left {b : Point → Option A} (H : World τ)
    (h : ∀ a,mark (fun x => b x=a)∈Γ ∨ Region τ Γ (fun x => b x=a)) :
    Codes τ Γ (backI b) := by
  intro a
  cases a with
  | none =>
    apply Region.congr (Region.or (Region.zeroI H) (Region.prevI H (h none)))
    intro x
    by_cases e : 0<x.i
    · simp [backI,e,Region.ShiftI,Nat.ne_of_gt e]
    · simp [backI,Region.ShiftI,show x.i=0 by omega]
  | some a =>
    apply Region.congr (Region.prevI H (h (some a)))
    intro x
    by_cases e : 0<x.i <;> simp [backI,e,Region.ShiftI]

theorem up {b : Point → Option A} (H : World τ)
    (h : ∀ a,mark (fun x => b x=a)∈Γ ∨ Region τ Γ (fun x => b x=a)) :
    Codes τ Γ (backJ b) := by
  intro a
  cases a with
  | none =>
    apply Region.congr (Region.or (Region.zeroJ H) (Region.prevJ H (h none)))
    intro x
    by_cases e : 0<x.j
    · simp [backJ,e,Region.ShiftJ,Nat.ne_of_gt e]
    · simp [backJ,Region.ShiftJ,show x.j=0 by omega]
  | some a =>
    apply Region.congr (Region.prevJ H (h (some a)))
    intro x
    by_cases e : 0<x.j <;> simp [backJ,e,Region.ShiftJ]

end Codes

end FixedOctal.Synthesis

