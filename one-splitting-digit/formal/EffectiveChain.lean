import EffectiveNat

/-! Typed lists as chains of self-delimiting pairs. Empty has the
code pair [] []; every child list has a nonempty code, so the second
projection distinguishes empty without assumptions on element codes. -/
namespace StopOctal.Effective
open StopOctal.Binary

variable {X A B : Type} {C : Context X} {ra : A → Bits} {rb : B → Bits}

def chain (ra : A → Bits) : List A → Bits
  | [] => pair [] []
  | a::t => pair (ra a) (chain ra t)

def headCode (ra : A → Bits) : List A → Bits
  | [] => []
  | a::_ => ra a

def tailCode (ra : A → Bits) : List A → Bits
  | [] => []
  | _::t => chain ra t

theorem expose (ra : A → Bits) (s : List A) :
    chain ra s=pair (headCode ra s) (tailCode ra s) := by cases s <;> rfl

theorem pair_ne (x y : Bits) : pair x y≠[] := by
  cases x <;> simp [pair_nil,pair_cons]

theorem chain_ne (ra : A → Bits) (s : List A) : chain ra s≠[] :=
  expose ra s ▸ pair_ne _ _

abbrev Many (C : Context X) (ra : A → Bits) (f : X → List A) :=
  Computes C (fun x => chain ra (f x))

variable {f : X → List A} {g : X → A}

theorem Many.cons (h : Many C ra f) (v : Computes C (fun x => ra (g x))) :
    Many C ra (fun x => g x::f x) := v.pair h

theorem Many.fields (h : Many C ra f) :
    Computes C (fun x => headCode ra (f x)) ∧ Computes C (fun x => tailCode ra (f x)) :=
  pair_iff.mp (h.eq (fun _ => expose _ _))

theorem choose_nonempty {xs : Bits} (h : xs≠[]) (x y : Bits) : choose xs x y y=y := by
  cases xs with
  | nil => contradiction
  | cons b _ => cases b <;> rfl

theorem Many.tail (h : Many C ra f) : Many C ra (fun x => (f x).tail) := by
  have t := (Many.fields h).2
  apply (t.choose (constant C (chain ra [])) t t).eq
  intro x
  dsimp only
  cases f x with
  | nil => rfl
  | cons a s => exact choose_nonempty (chain_ne _ _) _ _

theorem Many.headD (h : Many C ra f) (v : Computes C (fun x => ra (g x))) :
    Computes C (fun x => ra ((f x).headD (g x))) := by
  obtain ⟨a,t⟩ := Many.fields h
  apply (t.choose v a a).eq
  intro x
  cases f x with
  | nil => rfl
  | cons a s => exact choose_nonempty (chain_ne _ _) _ _

theorem Many.empty (h : Many C ra f) : Boolean C (fun x => (f x).isEmpty) := by
  have t := (Many.fields h).2
  apply (t.choose (bool C true) (bool C false) (bool C false)).eq
  intro x
  dsimp only
  cases f x with
  | nil => rfl
  | cons a s => exact choose_nonempty (chain_ne _ _) _ _

theorem bitMap {u : X → Bits} (hu : Computes C u) (ra : A → Bits) (g : Bool → A) :
    Many C ra (fun x => (u x).map g) := by
  have h := foldr_bits (fun _ b v => pair (ra (g b)) v) hu (constant C (chain ra []))
    (fun n _ b => (constant _ _).pair (current C id n))
  apply h.eq
  intro x
  dsimp only
  induction u x with
  | nil => rfl
  | cons b t ih => rw [List.foldr_cons,List.map_cons,ih,chain]

def finNum {n : Nat} (i : Fin n) := num i.val

theorem finite_cases {n : Nat} {i : X → Fin n}
    (hi : Computes C (fun x => finNum (i x))) (body : Fin n → X → Bits)
    (h : ∀ k, Computes C (body k)) :
    Computes C (fun x => body (i x) x) := by
  have a : ∀ l : List (Fin n), ∃ u, Computes C u ∧
      ∀ x, i x∈l → u x=body (i x) x := by
    intro l
    induction l with
    | nil => exact ⟨_,empty C,by simp⟩
    | cons k l ih =>
      obtain ⟨u,hu,he⟩ := ih
      have hm : Number C (fun x => (i x).val) := hi
      refine ⟨_,(hm.equals (numer C k.val)).cond (h k) hu,?_⟩
      intro x hx
      by_cases hk : i x=k
      · simp [hk]
      · have hn : (i x).val≠k.val := fun h => hk (Fin.ext h)
        simpa [hn] using he x ((List.mem_cons.mp hx).resolve_left hk)
  obtain ⟨u,hu,he⟩ := a (List.finRange n)
  exact hu.eq (fun x => he x (List.mem_finRange _))

end StopOctal.Effective


