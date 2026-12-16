import Std

/-! Elementary finite enumerations, including finite tape-track vectors.
No choice operator is needed for naming states or symbols. -/
namespace StopOctal

class Listed (α : Type) where
  all : List α
  mem (x : α) : x∈all

namespace Listed

variable {α β : Type}

def size (α : Type) [Listed α] := (all (α:=α)).length

def code [Listed α] [DecidableEq α] (x : α) : Fin (size α) :=
  ⟨all.idxOf x,List.idxOf_lt_length_iff.mpr (mem x)⟩

def decode [Listed α] (i : Fin (size α)) : α := all.get i

theorem decode_code [Listed α] [DecidableEq α] (x : α) : decode (code x) = x :=
  List.getElem_idxOf (List.idxOf_lt_length_iff.mpr (mem x))

instance : Listed Bool where
  all := [false,true]
  mem b := by cases b <;> simp

instance : Listed Unit where
  all := [()]
  mem x := by cases x; simp

instance (n : Nat) : Listed (Fin n) where
  all := List.finRange n
  mem i := List.mem_finRange i

instance [Listed α] : Listed (Option α) where
  all := none::all.map some
  mem x := by cases x <;> simp [mem]

instance [Listed α] [Listed β] : Listed (α × β) where
  all := (all (α:=α)).flatMap (fun x => (all (α:=β)).map (x,·))
  mem x := by
    exact List.mem_flatMap.mpr ⟨x.1,mem _,List.mem_map.mpr ⟨x.2,mem _,rfl⟩⟩

instance [Listed α] [Listed β] : Listed (Sum α β) where
  all := all.map Sum.inl ++ all.map Sum.inr
  mem x := by cases x <;> simp [mem]

def put [DecidableEq α] (m : α → β) (x : α) (b : β) : α → β :=
  fun y => if y=x then b else m y

theorem put_same [DecidableEq α] (m : α → β) (x : α) : put m x (m x)=m := by
  funext y
  by_cases h : y=x <;> simp [put,h]

def assignments [DecidableEq α] [Listed β] [Inhabited β] :
    List α → List (α → β)
  | [] => [fun _ => default]
  | x::xs => (assignments xs : List (α → β)).flatMap (fun m => all.map (put m x))

theorem covers [DecidableEq α] [Listed β] [Inhabited β]
    (f : α → β) (xs : List α) :
    ∃ m∈assignments xs, ∀ x∈xs, m x=f x := by
  induction xs with
  | nil => exact ⟨fun _ => default,by simp [assignments],by simp⟩
  | cons x xs ih =>
    obtain ⟨m,hm,h⟩ := ih
    refine ⟨put m x (f x),?_,?_⟩
    · rw [assignments]
      exact List.mem_flatMap.mpr ⟨m,hm,List.mem_map.mpr ⟨f x,mem _,rfl⟩⟩
    · intro y hy
      by_cases he : y=x
      · simp [put,he]
      · exact (ite_eq_right he).trans (h y ((List.mem_cons.mp hy).resolve_left he))

instance [Listed α] [DecidableEq α] [Listed β] [Inhabited β] : Listed (α → β) where
  all := assignments all
  mem f := by
    obtain ⟨m,hm,h⟩ := covers f all
    have he : m=f := funext (fun x => h x (mem _))
    exact he ▸ hm

scoped instance [Listed α] [DecidableEq β] : DecidableEq (α → β) :=
  fun f g => decidable_of_iff ((all (α:=α)).all (fun x => decide (f x=g x))=true) (by
    rw [List.all_eq_true]
    constructor
    · intro h
      exact funext (fun x => of_decide_eq_true (h x (mem _)))
    · rintro rfl x _
      simp)

end Listed
end StopOctal


