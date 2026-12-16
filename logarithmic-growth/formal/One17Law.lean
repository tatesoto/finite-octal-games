import One17Run
import One17Terminals

namespace StopOctal.One17.Plan
open Site Track

def MaskHit (m : Rows.Mask) (z : Nat) :=
  ∃ b : Bool, m=some b ∧ z=if b then 10 else 12

structure LawAt (s : Plan) (ws : List Wire) (k : Nat) (on : Bool) (m : Rows.Mask) : Prop where
  first : s.before k=none → on=false ∧ m=none
  step : s.rows k=Rows.row (s.before k) on m
  off : on=false → ∀ p, 13≤p → p≤15 → s.block ws k p
  no13 : s.block ws k 13 → on=false
  masked : ∀ z, MaskHit m z → ∀ p, p=10 ∨ p=11 → s.shade ws k p z
  no10 : ∀ z, s.shade ws k 10 z → MaskHit m z

def Law (s : Plan) (ws : List Wire) :=
  ∀ k, 1≤k → ∃ on m, s.LawAt ws k on m

variable {s : Plan} {ws : List Wire} {k n i z : Nat} {p : Fin 17}
  {on : Bool} {m : Rows.Mask}

theorem off_mem : z∈Rows.offWord on i ↔ on=false ∧ 13≤i ∧ i≤15 ∧ z=13 := by
  unfold Rows.offWord
  split <;> simp_all only [List.mem_cons,List.not_mem_nil,or_false] <;> grind

theorem mask_mem : z∈Rows.maskWord m i ↔ (i=10 ∨ i=11) ∧ MaskHit m z := by
  cases m <;> simp [Rows.maskWord,MaskHit] <;> split <;> simp_all

theorem opt13 (h : i=14 ∨ i=15) : 13∈Rows.optional i := by
  simp [Rows.optional,h]

theorem opt11 (h : s.shade ws k i z) : i=10 ∨ (i=11 ∧ z∈Rows.optional i) := by
  obtain ⟨_,q,_,_,he,_,_,rfl⟩ := h
  by_cases hi : i=10
  · exact .inl hi
  have hh : i=11 := by omega
  exact .inr ⟨hh,by simp [Rows.optional,hh,label]⟩

theorem LawAt.mex (law : s.LawAt ws k on m) (ha : (Site.row .run p).At k n) :
    IsMex (Unary (rules ws) s.word n) (s.label (.row .run p) k) := by
  simp only [label,law.step]
  apply Rows.transition law.first p.isLt
  constructor
  · intro z hz
    rw [run_iff s ws ha,law.step]
    simp only [Rows.ops,List.mem_append,off_mem,mask_mem] at hz
    rcases hz with ((hz|hz)|⟨he,hp,hq,rfl⟩)|⟨hp,hm⟩
    · exact .inl hz
    · exact .inr (.inl hz)
    · exact .inr (.inr (.inl ⟨hp,hq,rfl,law.off he _ hp hq⟩))
    · exact .inr (.inr (.inr (law.masked z hm _ hp)))
  · intro z hz
    rw [run_iff s ws ha,law.step] at hz
    simp only [Rows.ops,List.mem_append,off_mem,mask_mem]
    rcases hz with hz|hz|⟨hp,hq,rfl,hb⟩|hs
    · exact .inl (.inl (.inl (.inl hz)))
    · exact .inl (.inl (.inl (.inr hz)))
    · by_cases hi : p.val=13
      · rw [hi] at hb
        exact .inl (.inl (.inr ⟨law.no13 hb,hp,hq,rfl⟩))
      · exact .inr (opt13 (by omega))
    · rcases opt11 hs with hi|⟨_,he⟩
      · rw [hi] at hs
        exact .inl (.inr ⟨.inl hi,law.no10 _ hs⟩)
      · exact .inr he

theorem Law.labels (h : s.Law ws) : Labels (rules ws) s.word := by
  intro n z he
  obtain ⟨a,k,ha,_,rfl⟩ := word_event he
  cases a with
  | clock => exact s.zero ws ha (.inl rfl)
  | out => exact s.zero ws ha (.inr (.inr rfl))
  | y =>
    have : 2≤k := ha.1.1
    exact s.gate ws (k:=k-1) ha (.inl ⟨rfl,by omega⟩)
  | yfr => exact s.gate ws (k:=k) ha (.inr ⟨rfl,rfl⟩)
  | ytr => exact s.reporter ws ha
  | row t p =>
    cases t with
    | run =>
      obtain ⟨_,_,law⟩ := h k ha.1.1
      exact law.mex ha
    | _ => exact s.terminal ws ha rfl
  | _ => exact s.terminal ws ha rfl

end StopOctal.One17.Plan
