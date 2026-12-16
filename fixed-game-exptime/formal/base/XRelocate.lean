import XCostCore
import EffectiveSearch

set_option autoImplicit false
namespace FixedOctal.Cost
open StopOctal Effective Stack Listed Assembler Timed

variable {X A : Type} {C : Context X} {f : X×A → Binary.Bits} {T : X×A → Nat}

def Local (C : Context X) := ∀ x s t, C.holds x s →
  (∀ i, i<C.size → s i=t i) → C.holds x t

theorem Local.extends (h : Local C) (repr : A → Binary.Bits) (n : Nat) :
    Local (C.extend repr n) := by
  intro x s t hx he
  exact ⟨h x.1 s t hx.1 (fun i hi => he i (Nat.lt_of_lt_of_le hi (Nat.le_max_left _ _))),
    (he n (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_max_right _ _))).symm.trans hx.2⟩

theorem input_local {X : Type} (repr : X → Binary.Bits) : Local (inputCtx repr) :=
  fun _ _ _ h e => (e 0 (by change 0<1;decide)).symm.trans h

def reindex (B : Block) (e : Nat → Nat) : Block where
  Label := B.Label
  first := B.first
  cmd q := (B.cmd q).mapReg e

noncomputable def overlay (e : Nat → Nat) (fallback source : Memory) : Memory :=
  fun i => @dite _ (∃ j,e j=i) (Classical.propDecidable _) (fun h => source (Classical.choose h)) (fun _ => fallback i)

theorem overlay_at {e : Nat → Nat} (inj : ∀ {a b}, e a=e b → a=b) (s t : Memory) (i : Nat) :
    overlay e s t (e i)=t i := by
  unfold overlay
  let h : ∃ j,e j=e i := ⟨i,rfl⟩
  rw [dite_eq_left h]
  exact congrArg t (inj (Classical.choose_spec h))

theorem overlay_same (e : Nat → Nat) (s : Memory) :
    overlay e s (s ∘ e)=s := by
  funext i
  unfold overlay
  split
  · rename_i h
    exact congrArg s (Classical.choose_spec h)
  · rfl

theorem overlay_set {e : Nat → Nat} (inj : ∀ {a b}, e a=e b → a=b)
    (s t : Memory) (p : Nat) (v : Binary.Bits) :
    overlay e s (put t p v)=put (overlay e s t) (e p) v := by
  funext i
  by_cases h : i=e p
  · subst i
    simp [overlay_at inj,put]
  · by_cases ex : ∃ j,e j=i
    · obtain ⟨j,rfl⟩ := ex
      have hj : j≠p := fun hj => h (congrArg e hj)
      rw [set_other _ _ _ h,overlay_at inj,overlay_at inj,set_other _ _ _ hj]
    · simp [overlay,ex,set_other _ _ _ h]

theorem renamed_act {e : Nat → Nat} (inj : ∀ {a b}, e a=e b → a=b)
    {Q : Type} (s t : Memory) (q : Command Q Nat) :
    act (overlay e s t) (q.mapReg e)=(act t q).map (fun (q,t) => (q,overlay e s t)) := by
  cases q with
  | halt | goto => rfl
  | push r b q => simp [act,Command.mapReg,overlay_at inj,overlay_set inj]
  | pop r e x y =>
    simp only [act,Command.mapReg,overlay_at inj]
    cases t r with
    | nil => rfl
    | cons b xs => simp [overlay_set inj]

theorem renamed_time {B : Block} {e : Nat → Nat} (inj : ∀ {a b},e a=e b → a=b)
    {s t : Memory} {n : Nat} (z : Memory) (h : InTime B s t n) :
    InTime (reindex B e) (overlay e z s) (overlay e z t) n := by
  obtain ⟨m,hm,he⟩ := h
  refine ⟨m,hm,lift_iter (fun x : B.State => ((x.1,overlay e z x.2) : (reindex B e).State)) ?_ he⟩
  rintro ⟨q,s⟩ y hn
  cases q with
  | none => cases hn
  | some q =>
    change act s (B.cmd q)=some y at hn
    change act (overlay e z s) ((B.cmd q).mapReg e)=_
    rw [renamed_act inj,hn]
    rfl

def shift (base new i : Nat) := if i<base then i else i+(new-base)

theorem shift_inj {base new : Nat} (_h : base≤new) {i j : Nat}
    (he : shift base new i=shift base new j) : i=j := by
  unfold shift at he
  split at he <;> split at he <;> omega

theorem uniform (hC : Local C) (repr : A → Binary.Bits)
    (h : Runs (C.extend repr C.size) f T) (j : Nat) (h' : C.size≤j) :
    Runs (C.extend repr j) f T := by
  intro d hd
  have E : j+1≤d := Nat.le_trans (Nat.le_max_right _ _) hd
  let k := C.size+(d-j)
  have hs : (C.extend repr C.size).size≤k := by
    change max C.size (C.size+1)≤C.size+(d-j)
    rw [Nat.max_eq_right (by omega)]
    omega
  obtain ⟨B,hB⟩ := h k hs
  refine ⟨reindex B (shift C.size j),fun x s hx hf => ?_⟩
  let e := shift C.size j
  have sh : e k=d := by
    change shift C.size j (C.size+(d-j))=d
    simp only [shift,show ¬C.size+(d-j)<C.size by omega,ite_false]
    omega
  have atJ : e C.size=j := by
    change shift C.size j C.size=j
    simp only [shift,Nat.lt_irrefl,ite_false];omega
  have c : (C.extend repr C.size).holds x (s ∘ e) := by
    refine ⟨hC x.1 s (s ∘ e) hx.1 (fun i hi => ?_),?_⟩
    · simp [e,shift,hi]
    · change s (e C.size)=_
      rw [atJ];exact hx.2
  have fresh : Fresh (s ∘ e) k := by
    intro i hi
    change s (e i)=[]
    exact hf _ (by
      change d≤shift C.size j i
      simp only [shift,show ¬i<C.size by dsimp only [k] at hi;omega,ite_false]
      dsimp only [k] at hi;omega)
  have v := renamed_time (shift_inj h') s (hB x (s ∘ e) c fresh)
  change InTime _ (overlay e s (s ∘ e)) (overlay e s (put (s ∘ e) k (f x))) _ at v
  rw [overlay_set (shift_inj (base:=C.size) (new:=j) h'),overlay_same] at v
  change InTime (reindex B e) s (put s (e k) (f x)) (T x) at v
  rw [sh] at v
  exact v

end FixedOctal.Cost

