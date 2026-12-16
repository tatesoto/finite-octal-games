import XDPUnary

/-! Decide the presence of a specified option. The digit loop is compiled
for the fixed rule, but the heap and split sizes use the actual run-time input. -/
set_option autoImplicit false
namespace FixedOctal.DP
open StopOctal Effective Assembler Listed FixedOctal Bits Cost

def splitTest (R : Rules) (d : Nat) (u : Word) (n z i : Nat) :=
  decide (allow R 2 d) && decide (0<i) && decide (i+d<n) &&
  decide ((atVal u i ^^^ atVal u (n-d-i))=z)

def atDigit (R : Rules) (u : Word) (n z d : Nat) :=
  (decide (allow R 0 d) && decide (n=d) && decide (z=0)) ||
  (decide (allow R 1 d) && decide (d<n) && decide (atVal u (n-d)=z)) ||
  (List.range n).any (splitTest R d u n z)

def has (R : Rules) (u : Word) (n z : Nat) :=
  (List.range (R.width+1)).any (atDigit R u n z)

theorem has_iff (R : Rules) (u : Word) (n z : Nat) :
    has R u n z = true ↔ MoveValue R (atVal u) n z := by
  simp only [has,atDigit,splitTest,List.any_eq_true,List.mem_range,
    Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨d,_,he⟩
    rcases he with (⟨⟨a,rfl⟩,b⟩ | ⟨⟨a,b⟩,e⟩) | ⟨i,_,⟨⟨a,b⟩,c⟩,e⟩
    · exact .inl ⟨a,b⟩
    · exact .inr (.inl ⟨d,a,b,e.symm⟩)
    · exact .inr (.inr ⟨d,i,n-d-i,a,b,by omega,by omega,e.symm⟩)
  · rintro (⟨a,b⟩|⟨d,a,b,e⟩|⟨d,i,j,a,b,c,t,e⟩)
    · exact ⟨n,Nat.lt_succ_of_le a.2.1,.inl (.inl ⟨⟨a,rfl⟩,b⟩)⟩
    · exact ⟨d,Nat.lt_succ_of_le a.2.1,.inl (.inr ⟨⟨a,b⟩,e.symm⟩)⟩
    · exact ⟨d,Nat.lt_succ_of_le a.2.1,.inr ⟨i,by omega,⟨⟨a,b⟩,by omega⟩,
        by rw [show n-d-i=j by omega,e]⟩⟩

theorem has_seek (R : Rules) (t : List Nat) (n z : Nat) :
    has R (packed t) n z = true ↔ z ∈ Table.seek R t n := by
  rw [has_iff,Table.seek,options_correct,show atVal (packed t) =
    (fun i => t[i]?.getD 0) from funext (at_packed t)]

variable {X : Type} {C : Context X} {s p z : X → Nat} {u : X → Word}

theorem poly_has (R : Rules) (l : Local C) (h : Poly C s u)
    (j : PolyN C s p) (k : PolyN C s z) :
    PolyB C s (fun x => has R (u x) (p x) (z x)) := by
  refine Poly.fixed_any (fun x d => atDigit R (u x) (p x) (z x) d)
    (List.range (R.width+1)) ?_
  intro d _
  have dn := Poly.numeral C s d
  have a := ((Poly.flag C s (decide (allow R 0 d))).and (j.equals dn)).and
    (k.equals (Poly.numeral C s 0))
  have b := ((Poly.flag C s (decide (allow R 1 d))).and (dn.lt j)).and
    ((poly_at l h (j.minus dn)).equals k)
  apply (a.or b).or
  refine Poly.any_below l j (fun x i => splitTest R d (u x) (p x) (z x) i) ?_
  have i := (Poly.current (C:=C) s counterRep C.size).left
  have l' := l.extends counterRep C.size
  have h' := lifted h counterRep
  have n' := lifted j counterRep
  have d' := lifted dn counterRep
  have k' := lifted k counterRep
  have test := ((Poly.flag (C.extend counterRep C.size) (wt s counterRep)
    (decide (allow R 2 d))).and i.pos).and ((i.plus d').lt n')
  exact test.and (xor_equals l' (poly_at l' h' i)
    (poly_at l' h' ((n'.minus d').minus i)) k')

end FixedOctal.DP
