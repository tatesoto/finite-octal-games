import MovingStoneTail
import MovingStrokeBands

/-! For the constructed word, prove the loss law away from Z without
any assumptions about the Boolean computations, beyond the scale. -/
namespace Moving.AddressBook
open Moving.Addr Moving.Early Classical
variable {n x i j s a b : Nat} {c : Stone} {G : Int → Prop} {I : Ink} {z : Mark}

theorem not_paired (p : paired z=none) : ¬pair n z := by
  cases z <;> simp [pair,paired] at p ⊢
  all_goals rename_i k;cases k <;> simp at p ⊢

theorem pair_status (hz : z.valid n) (p : paired z=some (a,b)) :
    4≤b ∧ z.ground≤1 ∧ (pair n z ↔ z.ground=0) := by
  cases z <;> simp [Mark.ground,Mark.valid,paired,pair] at p hz ⊢ <;> try omega
  all_goals rename_i k;cases k <;> simp [Branch.valid] at p hz ⊢ <;> omega

theorem pair_late (h : 0<I.s) (p : paired z=some (a,b)) (hz : z.valid n)
    (e : 28*I.s≤i) (j low : Nat) :
    I.pairInk z a b i j low=0 ↔ j=1 ∧ z.ground=0 := by
  have v := (pair_status hz p).1
  have t := Nat.mul_le_mul_right I.s (only_paired p).2
  have g := z.ground_range
  unfold Ink.pairInk
  split
  · rw [ite_eq_left (show a*I.s≤i by omega)]
    split
    · unfold dropInk;split <;> omega
    · unfold dropInk;split <;> omega
    · omega
  · rw [ite_eq_left (show a*I.s<i by omega)]
    split <;> omega

theorem pulse_zero (I : Ink) (i : Nat) (z : Mark) (zn : z≠.Z) :
    I.pulse z i z.ground.toNat=0 ↔ z.ground.toNat=0 := by
  cases z <;> simp only [Ink.pulse,Mark.ground] <;> try rfl
  case Z => contradiction
  all_goals unfold dropInk;split <;> first | (solve | omega) | (split <;> omega)

theorem after_single (I : Ink) (hs : 0<I.s) (p : paired z=none)
    (e : 28*I.s≤i) (j low : Nat) (a : j=0 → low=z.ground.toNat)
    (b : j=0 → z≠.Z) : I.stripe z i j low=0 ↔ low=0 := by
  simp only [Ink.stripe,p]
  split
  · rename_i u v eq
    have t := Nat.mul_le_mul_right I.s (only_singles eq).2
    rw [ite_eq_right (by rintro (⟨_,g⟩|⟨_,g,_⟩) <;> omega)]
  · split
    · subst j;rw [a rfl];exact pulse_zero I i z (b rfl)
    · rfl

theorem default_positive (hz : z.ground≤1) (hp : z.ground≠0) (j : Nat) :
    (if j=1 then (2+2*(z.ground%2)-z.ground).toNat else z.ground.toNat)≠0 := by
  have := z.ground_range
  split <;> omega

theorem late_colours (h : 15≤n) (hs : top n<I.s) (g : Book n G) (e : c.At n x)
    (hx : 30*I.s*span n≤x) (no : ¬∃ j, x=loc n .Z+j*span n) :
    Loss (render n G I) x ↔ reference n G x := by
  have hi := e.late h hs hx
  have p : 0<I.s := by omega
  have bound := Nat.le_trans (Nat.mul_le_mul_right (span n)
    (show top n≤30*I.s by omega)) hx
  have zu : c.shift=0 → c.root≠.Z := by
    intro j z
    have a := e.2
    rw [j,z,Nat.zero_mul,Nat.add_zero] at a
    exact no ⟨_,a⟩
  unfold Loss
  rw [stroke h e,e.corrected h bound]
  cases pp : paired c.root with
  | none =>
    have he := not_paired (n:=n) pp
    rw [ite_eq_right he]
    exact after_single I p pp hi _ _ (fun j => by rw [g.here h e,j];simp) zu
  | some uv =>
    obtain ⟨a,b⟩ := uv
    have t := pair_status e.1.1 pp
    rw [Ink.stripe,pp]
    change I.pairInk c.root a b c.row c.shift (underlay n G x)=0 ↔ _
    rw [pair_late p pp e.1.1 hi]
    split
    · rename_i q
      rw [and_iff_left (t.2.2.mp q)]
    · rename_i q
      have r := mt t.2.2.mpr q
      rw [g.here h e]
      exact iff_of_false (fun l => r l.2) (default_positive t.2.1 r _)

theorem outside (h : 15≤n) (hs : top n<I.s) (g : Book n G) (x : Nat)
    (hx : loc n .Z+30*I.s*span n≤x) (no : ¬∃ j, x=loc n .Z+j*span n) :
    Loss (render n G I) x ↔ reference n G x := by
  have b : 30*I.s*span n≤x := by omega
  by_cases u : ∃ c : Stone, c.At n x
  · obtain ⟨c,e⟩ := u
    exact late_colours h hs g e b no
  · exact open_sky h (Nat.le_trans (Nat.mul_le_mul_right (span n)
      (show top n≤30*I.s by omega)) b) u

end Moving.AddressBook
