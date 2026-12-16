import XDFAPrefix

namespace FixedOctal.FiniteRead
open Bits

abbrev flagsCar (n : Nat) : Carrier where
  q := Fin n→Bool
  all := (words n).map fun w i => w[i.val]?.getD false
  cover f := by
    let w := List.ofFn f
    have h : w.length=n := List.length_ofFn
    refine List.mem_map.mpr ⟨w,words_cover n (by omega),?_⟩
    funext i
    have z : i.val<w.length := by rw [h];exact i.isLt
    rw [List.getElem?_eq_getElem z]
    exact List.getElem_ofFn _

noncomputable def suffixStep (D : DFA) (v : Word) (q : D.q × (Fin (v.length+1)→Bool))
    (b : Bool) : D.q × (Fin (v.length+1)→Bool) := by
  classical
  let p := D.step q.1 b
  exact (p,fun j => if h : j.val=0 then decide (D.yes p)
    else q.2 ⟨j.val-1,by omega⟩ && decide (b=v[j.val-1]'(by have := j.isLt;omega)))

noncomputable abbrev suffixDFA (D : DFA) (v : Word) : DFA := by
  classical
  exact {
    toCarrier := product D.toCarrier (flagsCar (v.length+1))
    start := (D.start,fun j => decide (j.val=0 ∧ D.yes D.start))
    step := suffixStep D v
    yes := fun q => q.2 ⟨v.length,by omega⟩=true
  }

theorem suffix_state (D : DFA) (v w : Word) :
    (walk (suffixDFA D v) (suffixDFA D v).start w).1=walk D D.start w := by
  induction w using snocInduction with
  | nil => rfl
  | append_singleton w b ih =>
    rw [walk_append,walk_append]
    change D.step (walk (suffixDFA D v) (suffixDFA D v).start w).1 b=D.step (walk D D.start w) b
    rw [ih]

theorem suffix_flags (D : DFA) (v w : Word) (j : Fin (v.length+1)) :
    (walk (suffixDFA D v) (suffixDFA D v).start w).2 j=true ↔
      ∃ x,w=x++v.take j.val ∧ accepts D x := by
  classical
  induction w using snocInduction generalizing j with
  | nil =>
    change decide (j.val=0 ∧ D.yes D.start)=true ↔ _
    by_cases b : j.val=0
    · simp [b,accepts,walk]
    · have l : 0<(v.take j.val).length := by simp;have := j.isLt;omega
      constructor
      · simp [b]
      · rintro ⟨x,xq,_⟩
        have u := congrArg List.length xq
        simp at u
        omega
  | append_singleton w b ih =>
    conv => lhs; rw [walk_append]
    change (suffixStep D v (walk (suffixDFA D v) (suffixDFA D v).start w) b).2 j=true ↔ _
    by_cases z : j.val=0
    · simp only [suffixStep,z,dite_true,decide_eq_true_eq,List.take_zero,List.append_nil]
      rw [show (walk (suffixDFA D v) (D.start,fun j => decide (j.val=0 ∧ D.yes D.start)) w).1=walk D D.start w from suffix_state D v w]
      constructor
      · intro p
        exact ⟨w++[b],rfl,by rw [accepts,walk_append];exact p⟩
      · rintro ⟨x,rfl,p⟩
        rw [accepts,walk_append] at p
        exact p
    · have p : j.val-1<v.length := by have := j.isLt;omega
      have qe : j.val-1+1=j.val := by omega
      have ss := List.take_succ_eq_append_getElem p
      rw [qe] at ss
      simp only [suffixStep,dite_eq_right z,Bool.and_eq_true_iff,ih ⟨j.val-1,by omega⟩,decide_eq_true_eq,ss]
      constructor
      · rintro ⟨⟨x,ex,hx⟩,bp⟩
        exact ⟨x,by rw [ex,bp,List.append_assoc],hx⟩
      · rintro ⟨x,ex,hx⟩
        rw [←List.append_assoc] at ex
        obtain ⟨s,t⟩ := List.append_inj' ex rfl
        exact ⟨⟨x,s,hx⟩,List.cons.inj t |>.1⟩

theorem suffix_closed {L : Word→Prop} (r : Regular L) (v : Word) :
    Regular (fun w => ∃ x,w=x++v ∧ L x) := by
  obtain ⟨D,d⟩ := r
  refine ⟨suffixDFA D v,fun w => ?_⟩
  change (walk (suffixDFA D v) (suffixDFA D v).start w).2 ⟨v.length,by omega⟩=true ↔ _
  rw [suffix_flags]
  simp [d]

end FixedOctal.FiniteRead
