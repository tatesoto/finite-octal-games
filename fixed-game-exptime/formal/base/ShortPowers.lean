import ShortSites
import XPowers

/-! Construct the six simultaneous phase filters using only strict sums,
the available positive singleton, and same-address Boolean operators. -/
namespace FixedOctal.Synthesis
open PowFilter

variable {P : Type} {τ : P→Nat} {Γ : List (Lang P)} {A B : Lang P}

private theorem both_ready (a : A∈Γ ∨ Ready τ Γ A) (b : B∈Γ ∨ Ready τ Γ B)
    (ha : ∀p t,A p t→0<t) (hb : ∀p t,B p t→0<t) :
    Ready τ Γ (fun p t => both (A p) (B p) t) := by
  apply (Ready.add a b).congr
  intro p t _
  constructor
  · rintro ⟨u,v,_,_,e,f,g⟩
    exact ⟨u,v,f,g,e.symm⟩
  · rintro ⟨u,v,f,g,e⟩
    exact ⟨u,v,ha _ _ f,hb _ _ g,e.symm,f,g⟩

theorem Ready.assert (a : Ready τ Γ A) (E : Prop) :
    Ready τ Γ (fun p t => E ∧ A p t) := by
  by_cases e : E
  · exact a.congr (fun _ _ _ => by simp [e])
  · exact Ready.bot.congr (fun _ _ _ => by simp [e])

theorem powers_built {d:P→Nat} (unit : Built τ (fun p t=> t=d p)) (pos:∀p,0<d p) :
    Built τ (power d) := by
  let D : Nat→Lang P := fun i p => PowFilter.pure (d p) i
  let F : Nat→Lang P := fun i p => mixed (d p) i
  let L : List (Lang P) := ((List.range 6).map D) ++ ((List.range 6).map F)
  have md (i) (hi : i<6) : D i∈L := List.mem_append.mpr
    (.inl (List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩))
  have mf (i) (hi : i<6) : F i∈L := List.mem_append.mpr
    (.inr (List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩))
  have prev_ok (i) : prev i<6 := Nat.mod_lt _ (by decide)
  let addD : Nat→Lang P := fun i p => T (PowFilter.pure (d p)) i
  have first (i) : Ready τ L (addD i) :=
    both_ready (τ:=τ) (.inl (md _ (prev_ok i))) (.inl (md _ (prev_ok i)))
      (fun p => (solution (d p) (pos p)).1 _) (fun p => (solution (d p) (pos p)).1 _)
  have rejectR (i) : Ready τ L (fun p=>reject (d p) (PowFilter.pure (d p)) (mixed (d p)) i) := by
    have h := both_ready (.inl (mf _ (prev_ok i))) (.inr (first (prev i)))
      (fun p => (solution (d p) (pos p)).2.1 _)
      (fun p => T_pos (solution (d p) (pos p)).1 _)
    have g : Ready τ L (fun p => wire (d p) (T (PowFilter.pure (d p)) 0)) := by
      apply (Ready.plus (Built.lift unit) (first 0)).congr
      intro p t _
      constructor
      · rintro ⟨u,v,_,_,e,rfl,hv⟩
        exact ⟨v,hv,e.symm⟩
      · rintro ⟨v,hv,e⟩
        exact ⟨d p,v,pos p,T_pos (solution (d p) (pos p)).1 0 _ hv,e.symm,rfl,hv⟩
    exact h.or (g.assert (i=1))
  have good : ∀f∈L, Ready τ L f := by
    intro f mem
    rcases List.mem_append.mp mem with h|h
    · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp h
      apply (((first i).diff (rejectR i)).or ((Built.lift unit).assert (i=0))).congr
      exact fun p t _ => (partition (pos p) (List.mem_range.mp hi) t).1.symm
    · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp h
      apply ((first i).and (rejectR i)).congr
      exact fun p t _ => (partition (pos p) (List.mem_range.mp hi) t).2.symm
  exact (tie good (D 0) (md 0 (by decide))).congr
    (fun p t _ => powers (pos p) (solution (d p) (pos p)) t)

theorem const_power (τ : P→Nat) (d : Nat) (h : 0<d) :
    Built τ (power (fun _=>d)) := powers_built (Ready.single d) (fun _=>h)

end FixedOctal.Synthesis
