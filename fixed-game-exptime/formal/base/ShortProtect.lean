import ShortReach

/-! The four marked partners needed for one-high exclusions. These
    identities use genuine sites, including the twin displacement
    on U₁. No behaviour of the gates is assumed here. -/
namespace Octal.Binary.Short.Board.Timing

variable {P A : Type} {R C τ d x y k l : Int} {t u s : Shape}

def retag (a : Mark P A) (s : Shape) : Mark P A :=
  ⟨s,a.primary,a.auxiliary⟩

private theorem protect_info (h : protects t u=some s) :
    pSlot t=pSlot s ∧ aSlot t=aSlot s ∧ pSlot u=none ∧ aSlot u=none ∧
    certain s=true ∧
    (∀ R C l, Occurs R C u l → l=0) ∧
    (∀ R C k, Occurs R C t k → Occurs R C s k) ∧
    ∀ v : Val, core t v=core s v+core u v+v .d := by
  unfold protects at h
  split at h
  · cases h
    refine ⟨rfl,rfl,rfl,rfl,rfl,fun _ _ _ hl => hl,fun _ _ _ hk => hk,?_⟩
    intro v
    simp only [core]
    omega
  · split at h
    · rename_i f g eq
      subst g
      cases h
      refine ⟨rfl,rfl,rfl,rfl,rfl,fun _ _ _ hl => hl,fun _ _ _ hk => hk,?_⟩
      intro v
      simp only [core]
      omega
    · contradiction
  · rename_i r
    cases h
    exact ⟨by cases r <;> rfl,by cases r <;> rfl,rfl,rfl,rfl,fun _ _ _ hl => hl,
      fun _ _ _ hk => .inl hk,fun _ => rfl⟩
  · rename_i r
    cases h
    exact ⟨by cases r <;> rfl,by cases r <;> rfl,rfl,rfl,rfl,fun _ _ _ hl => hl,
      fun _ _ _ hk => Or.imp_right And.right hk,fun _ => rfl⟩
  · contradiction

/-- The retagged target at the very same displacement is a guaranteed
    high occurrence. The other marked child has no possible displacement.
    In particular no low partner can occupy the missing split position. -/
theorem protects_actual {a b : Mark P A} (ha : legal a) (hb : legal b)
    (hp : protects a.tag b.tag=some s) (hk : Occurs R C a.tag k)
    (hl : Occurs R C b.tag l) :
    legal (retag a s) ∧ certain s=true ∧ Occurs R C s k ∧ l=0 ∧
      ∀ v f g, value v f g a + k =
        value v f g (retag a s) + k + (value v f g b + l) + v .d := by
  obtain ⟨p,q,r,u,hc,hz,ho,hv⟩ := protect_info hp
  have hx : b.primary=none := by simpa using hb.1.trans r
  have hy : b.auxiliary=none := by simpa using hb.2.trans u
  have h0 := hz _ _ _ hl
  refine ⟨⟨ha.1.trans p,ha.2.trans q⟩,hc,ho _ _ _ hk,h0,?_⟩
  intro v f g
  simp only [value,retag,hx,hy,score,hv v]
  omega

namespace Numerical
open Literal
variable (w : Nat)

/-- Specialization to the actual radix addresses. -/
theorem protected_partner {a b : Site w} (ha : legal a) (hb : legal b)
    (hp : protects a.tag b.tag=some s)
    (hk : Occurs (layout w).R (layout w).C a.tag k)
    (hl : Occurs (layout w).R (layout w).C b.tag l) :
    legal (retag a s) ∧ certain s=true ∧
    Occurs (layout w).R (layout w).C s k ∧
    2*(layout w).C < addr w (retag a s) + k ∧
    addr w a+k-(addr w b+l)-removal w = addr w (retag a s)+k := by
  obtain ⟨hm,hc,ho,_,he⟩ := protects_actual ha hb hp hk hl
  refine ⟨hm,hc,ho,(timed w _ hm).site (frame w) ho,?_⟩
  have eq : addr w a + k =
      addr w (retag a s) + k + (addr w b+l) + removal w :=
    he (fun t => (layout w).address (.fixed t))
       (fun i j => (layout w).address (.prim i j))
       (fun i j => (layout w).address (.aux i j))
  omega

end Numerical
end Octal.Binary.Short.Board.Timing
