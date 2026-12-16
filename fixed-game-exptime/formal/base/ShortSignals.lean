import ShortStride
import ShortIndex

namespace FixedOctal.Synthesis

def forbidden (c j : Nat) : Prop :=
  (¬((∃k,j=0+k*c) ∨ (∃k,j=(c-1)+k*c))) ∨ j=0 ∨ j=c

def miss (c n : Nat) : Prop :=
  (∃j,forbidden c j ∧ n=16*64^j) ∨ ∃ k, n=16*(64^c-1)*64^(c-1+k*c)

variable {P : Type} {c : P→Nat}

def clk (c:P→Nat) : P→Nat := fun p=>Block.threshold (c p)

theorem clk_pos (hc : ∀p,3≤c p) : ∀p,0<clk c p := fun p => by
  have := Block.threshold_ok (hc p)
  unfold clk
  omega

theorem clk_eq (hc : ∀p,3≤c p) (p:P) : 64^(c p)=4032*clk c p+64 := by
  have h := Block.position (c p)
  have q := Block.Q_scale (c:=c p) (by have := hc p;omega)
  rw [Block.Q_base] at q
  unfold clk
  omega

theorem line (hc : ∀p,3≤c p) :
    Built (clk c) (power (fun p=>64^(c p)+4)) := by
  apply powers_built
  · exact named _ (clk_pos hc) 4032 68 _ (fun p=>by have := clk_eq hc p;omega)
  · intro p;exact Nat.add_pos_right _ (by decide)

theorem start_meet (hc : ∀p,3≤c p) : Built (clk c) (meet c (fun _=>0)) :=
  walk_built (fun p=>by have := hc p;omega) (Ready.single 5) (line hc)

theorem end_meet (hc : ∀p,3≤c p) : Built (clk c) (meet c (fun p=>c p-1)) := by
  refine walk_built (fun p=>by have := hc p;omega) ?_ (line hc)
  apply named _ (clk_pos hc) 315 5
  intro p
  rw [←Block.radix,←Block.position]
  unfold clk;omega

theorem diag (hc : ∀p,3≤c p) :
    Built (fun p=>Block.threshold (c p)) (fun p t => ∃ k,2≤k ∧ t=5*64^(c p*k)) := by
  have h := named _ (clk_pos hc) 20160 320 (fun p=>5*64^(c p))
    (fun p=>by have := clk_eq hc p;omega)
  apply ((start_meet hc).diff ((Ready.single 5).or h)).congr
  intro p t _
  have g := hc p
  constructor
  · rintro ⟨⟨k,hk⟩,b⟩
    rw [Nat.zero_add,Nat.mul_comm k] at hk
    refine ⟨k,?_,hk⟩
    by_cases e : 2≤k
    · exact e
    exfalso
    apply b
    rcases (by omega : k=0 ∨ k=1) with rfl|rfl <;> simp [hk]
  · rintro ⟨k,hk,ht⟩
    refine ⟨⟨k,by rw [Nat.zero_add,Nat.mul_comm k];exact ht⟩,?_⟩
    have h := Nat.mul_lt_mul_of_pos_left (show 1<k by omega) (show 0<c p by omega)
    rw [Nat.mul_one] at h
    have a := Nat.pow_lt_pow_right (by decide : 1<64) h
    have u : 0<64^(c p) := Nat.pow_pos (by decide)
    omega

theorem power_eq {j k : Nat} : 16*64^j=16*64^k ↔ j=k := by
  constructor
  · intro h
    exact (Nat.pow_right_inj (by decide : 1<64)).mp (by omega)
  · rintro rfl;rfl

theorem miss_built (hc : ∀p,3≤c p) : Built (clk c) (fun p=>miss (c p)) := by
  have a := stride_built (D:=fun _=>16) (start_meet hc) (fun _=>by decide)
    (fun _=>by decide) (Ready.single 16) (Ready.single 11)
  have b := stride_built (D:=fun _=>16) (end_meet hc) (fun _=>by decide)
    (fun _=>by decide) (Ready.single 16) (Ready.single 11)
  let D := fun p=>16*(64^(c p)-1)
  have hg (p:P) : D p=64512*clk c p+1008 := by
    unfold D
    have := clk_eq hc p;omega
  have d := named _ (clk_pos hc) 64512 1008 D hg
  have e := named _ (clk_pos hc) 64512 1003 (fun p=>D p-5)
    (fun p=>by have := hg p;omega)
  have k := stride_built (end_meet hc)
    (fun p=>by have := hg p;omega) (fun p=>by have := hg p;omega) d e
  have q := named _ (clk_pos hc) 64512 1024 (fun p=>16*64^(c p))
    (fun p=>by have := clk_eq hc p;omega)
  apply ((((const_power _ 16 (by decide)).diff (a.or b)).or
    ((Ready.single 16).or q)).or k).congr
  intro p t _
  apply or_congr _ Iff.rfl
  constructor
  · rintro (⟨⟨j,rfl⟩,z⟩|h|h)
    · refine ⟨j,Or.inl ?_,rfl⟩
      rintro (⟨r,u⟩|⟨r,u⟩)
      · exact z (.inl ⟨r,power_eq.mpr u⟩)
      · exact z (.inr ⟨r,power_eq.mpr u⟩)
    · exact ⟨0,.inr (.inl rfl),h⟩
    · exact ⟨c p,.inr (.inr rfl),h⟩
  · rintro ⟨j,(h|rfl|rfl),rfl⟩
    · refine .inl ⟨⟨j,rfl⟩,?_⟩
      rintro (⟨r,u⟩|⟨r,u⟩)
      · exact h (.inl ⟨r,power_eq.mp u⟩)
      · exact h (.inr ⟨r,power_eq.mp u⟩)
    · exact .inr (.inl rfl)
    · exact .inr (.inr rfl)

end FixedOctal.Synthesis
