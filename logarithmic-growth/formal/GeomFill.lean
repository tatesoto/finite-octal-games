import GeomModulo

/-! Three isolated fillers cover every missed residue; no search for
a covering family is needed. The principal calculation uses the
coefficient of just one filler in a three-term equality. -/
namespace StopOctal.One17.Geo.Space
open Atom Lane
variable {A B : Type} [DecidableEq A] {c : Space A B}
  {f g : A} {x y u v : Lane A B} {k : Nat}

def Miss (c : Space A B) (k : Nat) (f : A) (x y : Lane A B) :=
  EqM c.M (k+c.dist (norm f)+c.dist x) (c.dist y)

theorem miss {f : A} (h : ¬c.Free (k+c.dist (norm f))) :
    ∃ x y, c.Miss k f x y := by
  apply Classical.byContradiction
  intro he
  exact h (fun x y hh => he ⟨x,y,hh⟩)

theorem Miss.avoid (h : c.Miss k f x y) (hk : c.Outside k) : y≠norm f := by
  intro he;subst y
  exact hk x (EqM.cancel (k:=c.dist (norm f)) (by
    rw [Nat.zero_add,Nat.add_right_comm]
    exact h))

theorem Miss.relate (h : c.Miss k f x y) (r : c.Miss k g u v) :
    c.dist (norm f)+c.dist x+c.dist v=c.dist (norm g)+c.dist u+c.dist y := by
  unfold Miss at h r
  rw [Nat.add_assoc] at h r
  have he := EqM.cross h r
  have := c.range (norm f);have := c.range (norm g)
  have := c.range x;have := c.range y
  have := c.range u;have := c.range v
  exact he.small (by omega) (by omega)

variable [DecidableEq B]

theorem Miss.force (h : c.Miss k f x y) (r : c.Miss k g u v) (hk : c.Outside k)
    (hne : f≠g) : x=norm g := by
  have he := project_three (h.relate r) (.point g)
  have hn : (norm f : Lane A B)≠norm g := fun hf => hne (by simpa [norm] using hf)
  simp only [read_point,hn,r.avoid hk,ite_true,ite_false] at he
  split at he <;> try assumption
  omega

theorem Outside.free (h : c.Outside k) :
    ∃ f, c.Filler f ∧ c.Free (k+c.dist f) := by
  by_cases hf : c.Free (k+c.dist (norm c.f))
  · exact ⟨_,.inl rfl,hf⟩
  by_cases hg : c.Free (k+c.dist (norm c.g))
  · exact ⟨_,.inr (.inl rfl),hg⟩
  by_cases hh : c.Free (k+c.dist (norm c.h))
  · exact ⟨_,.inr (.inr rfl),hh⟩
  obtain ⟨x,y,hx⟩ := miss hf
  obtain ⟨_,_,hu⟩ := miss hg
  obtain ⟨_,_,hv⟩ := miss hh
  have he := (hx.force hu h c.fg).symm.trans (hx.force hv h c.fh)
  exact (c.gh (by simpa [norm] using he)).elim

theorem Outside.cover (h : c.Outside k) (hk : c.M<k) :
    ∃ f j i b, c.Filler f ∧ 0<j ∧ j<c.M ∧ c.Free j ∧ c.At f i b ∧ k=b+j := by
  obtain ⟨f,hf,hj⟩ := h.free
  let j := (k+c.dist f)%c.M
  have hlt : j<c.M := Nat.mod_lt _ (by have := c.width;omega)
  have hm : c.Meets (k-j) f := by
    apply EqM.cancel (k:=j)
    rw [Nat.zero_add,show k-j+c.dist f+j=k+c.dist f by omega]
    exact (EqM.mod c.M _).symm
  obtain ⟨i,hi⟩ := hm.index
  exact ⟨f,j,i,k-j,hf,hj.mod.positive,hlt,hj.mod,hi,by omega⟩

end StopOctal.One17.Geo.Space
