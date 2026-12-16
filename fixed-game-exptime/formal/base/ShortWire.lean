import ShortWireProbe

/-! Recovery of the original, unbounded indices. An eligible wire
uses opposite kinds of variables at its endpoints. Consequently merging
the indices within a role loses no information for collision detection. -/

namespace Octal.Binary.Short.Board

variable {P A V : Type}

theorem score_inj {x y : Option (V × Bool)}
    (h : ∀ p, score x p = score y p) : x = y := by
  classical
  cases x with
  | none =>
    cases y with
    | none => rfl
    | some b =>
      have e := h (fun _ _ => 1)
      simp [score] at e
  | some a =>
    cases y with
    | none =>
      have e := h (fun _ _ => 1)
      simp [score] at e
    | some b =>
      have e := h (fun x y => if (x,y)=a then 1 else 0)
      simp [score] at e
      exact congrArg some e.symm

private theorem score_cut (f : V → Bool → Int) (b : Option Bool) (x : Option (V × Bool)) :
    score x (fun p i => if some i = b then f p i else 0) =
      if x.map Prod.snd = b then score x f else 0 := by
  cases x <;> simp [score]

private theorem score_empty (f : V → Bool → Int) {x : Option (V × Bool)}
    (h : x.map Prod.snd = none) : score x f = 0 := by
  cases x <;> simp [score] at *

private theorem separate {s t x y : Option (V × Bool)}
    (hs : s.map Prod.snd = x.map Prod.snd)
    (ht : t.map Prod.snd = y.map Prod.snd)
    (hp : permit (s.map Prod.snd) (t.map Prod.snd) = true)
    (h : ∀ f, score t f - score s f = score y f - score x f) :
    s = x ∧ t = y := by
  have hx : s=x := by
    apply score_inj
    intro f
    by_cases he : s.map Prod.snd = t.map Prod.snd
    · have hn : s.map Prod.snd = none := by simpa [permit,←he] using hp
      rw [score_empty f hn,score_empty f (hs.symm.trans hn)]
    have u := h (fun p i => if some i = s.map Prod.snd then f p i else 0)
    simpa [score_cut,←hs,←ht,Ne.symm he] using u
  subst x
  refine ⟨rfl,score_inj (fun f => ?_)⟩
  have hh := h f
  omega

private theorem value0 (x : Mark P A) :
    value (fun _ => 0) (fun _ _ => 0) (fun _ _ => 0) x = 0 := by
  have h : core x.tag (fun _ => 0) = 0 := by
    cases x.tag with
    | lane k r => cases k <;> cases r <;> rfl
    | sum b s => cases b <;> cases s with
      | none => rfl
      | some j => cases j <;> rfl
    | _ => rfl
  unfold value
  rw [h]
  cases x.primary <;> cases x.auxiliary <;> rfl

theorem p_value (x : Mark P A) (f : P → Bool → Int) :
    value (fun _ => 0) f (fun _ _ => 0) x = score x.primary f := by
  have h := value0 x
  unfold value at *
  have u : score x.primary (fun _ _ => 0) = 0 := by cases x.primary <;> rfl
  omega

theorem a_value (x : Mark P A) (f : A → Bool → Int) :
    value (fun _ => 0) (fun _ _ => 0) f x = score x.auxiliary f := by
  have h := value0 x
  unfold value at *
  have u : score x.auxiliary (fun _ _ => 0) = 0 := by cases x.auxiliary <;> rfl
  omega

def SameMark (x y : Mark P A) : Prop := ∀ v p a, value v p a x = value v p a y

def SameDiff (s t x y : Mark P A) : Prop :=
  ∀ v p a, value v p a t - value v p a s = value v p a y - value v p a x

theorem diff_probe {s t x y : Mark P A} (hs : legal s) (ht : legal t)
    (hx : legal x) (hy : legal y) (e : SameDiff s t x y) : wd s.tag t.tag = wd x.tag y.tag := by
  have h := e probe.fixed (fun _ => probe.prim) (fun _ => probe.aux)
  simpa only [paint_value probe s hs,paint_value probe t ht,
    paint_value probe x hx,paint_value probe y hy,wd] using h

theorem row_eq {s t : Mark P A} (e : s.tag = t.tag)
    (f : s.primary = t.primary) (g : s.auxiliary = t.auxiliary) : s=t := by
  cases s; cases t
  exact Row.mk.injEq _ _ _ _ _ _ |>.mpr ⟨e,f,g⟩

theorem unique_wire {s t x y : Mark P A} (hs : legal s) (ht : legal t)
    (hx : legal x) (hy : legal y) (w : wire s.tag t.tag = true) (e : SameDiff s t x y) :
    s = x ∧ t = y := by
  obtain ⟨e₁,e₂⟩ := Prod.mk.inj (unique_shape w (diff_probe hs ht hx hy e))
  obtain ⟨_,hP,hA⟩ := wire_info w
  obtain ⟨p,p'⟩ : s.primary = x.primary ∧ t.primary = y.primary := by
    apply separate
    · rw [hs.1,hx.1,e₁]
    · rw [ht.1,hy.1,e₂]
    · rwa [hs.1,ht.1]
    · intro f
      simpa only [p_value] using e (fun _ => 0) f (fun _ _ => 0)
  obtain ⟨a,a'⟩ : s.auxiliary = x.auxiliary ∧ t.auxiliary = y.auxiliary := by
    apply separate
    · rw [hs.2,hx.2,e₁]
    · rw [ht.2,hy.2,e₂]
    · rwa [hs.2,ht.2]
    · intro f
      simpa only [a_value] using e (fun _ => 0) (fun _ _ => 0) f
  exact ⟨row_eq e₁ p a,row_eq e₂ p' a'⟩

end Octal.Binary.Short.Board
