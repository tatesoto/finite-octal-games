import ShortPair

/-! Exact subtraction tests in the malformed-record filter. -/
namespace FixedOctal.Pack

theorem bit_on {x k:Nat} : bit x k=1 ↔ x.testBit k=true := by
  unfold bit
  cases x.testBit k <;> decide

theorem bit_off {x k:Nat} : bit x k=0 ↔ x.testBit k=false := by
  unfold bit
  cases x.testBit k <;> decide

theorem spread_bump {x k:Nat} (h : x.testBit k=false) :
    spread (x^^^(2^k)) = spread x+64^k := by
  obtain ⟨n,l,_,_⟩ := liftBdd ⟨x,2^k,x^^^(2^k)⟩ ⟨0,0,0⟩ k
  rw [←spread_pow,←eval_sixtyfour l.1,←eval_sixtyfour l.2.1,←eval_sixtyfour l.2.2,
      ←eval_add]
  apply eval_eq
  intro i _
  by_cases u : k=i
  · subst i
    simp [bit,h]
  · simp [bit,u]

theorem spread_drop {x k:Nat} (h : x.testBit k=true) :
    spread x = spread (x^^^(2^k))+64^k := by
  have u : (x^^^(2^k)).testBit k=false := by simp [h]
  simpa [Nat.xor_assoc] using spread_bump u

theorem single_test (x k : Nat) :
    (∃y,spread x=spread y+64^k) ↔ x.testBit k=true := by
  constructor
  · rintro ⟨y,e⟩
    obtain ⟨n,l,_,p⟩ := liftBdd ⟨x,y,2^k⟩ ⟨0,0,0⟩ k
    simp only [Bdd] at l
    rw [←spread_pow,←eval_sixtyfour l.1,←eval_sixtyfour l.2.1,←eval_sixtyfour l.2.2,
      ←eval_add] at e
    have q := eval_inj (by decide) (fun j _ => by
      have a := bit_bound x j
      have b := bit_bound y j
      have c := bit_bound (2^k) j
      omega) e k p
    rw [bit_pow k k,ite_eq_left rfl] at q
    have a := bit_bound x k
    have b := bit_bound y k
    exact bit_on.mp (by omega)
  · intro h
    exact ⟨_,spread_drop h⟩

theorem swap_test (x j k : Nat) (hjk : j<k) :
    (∃y,spread x=spread y+(64^k-64^j)) ↔ x.testBit k=true ∧ x.testBit j=false := by
  constructor
  · rintro ⟨y,e⟩
    obtain ⟨n,l,r,p⟩ := liftBdd ⟨x,y,2^k⟩ ⟨2^j,0,0⟩ k
    simp only [Bdd] at l r
    have g : spread x+spread (2^j)=spread y+spread (2^k) := by
      rw [spread_pow,spread_pow]; omega
    rw [←eval_sixtyfour l.1,←eval_sixtyfour r.1,←eval_sixtyfour l.2.1,←eval_sixtyfour l.2.2,
      ←eval_add,←eval_add] at g
    have q := eval_inj (by decide) (fun t _ => by
      have a := bit_bound x t
      have b := bit_bound y t
      have c := bit_bound (2^k) t
      have d := bit_bound (2^j) t
      omega) g
    have a := q k p
    have b := q j (by omega)
    rw [bit_pow j k,ite_eq_right (by omega),bit_pow k k,ite_eq_left rfl] at a
    rw [bit_pow j j,ite_eq_left rfl,bit_pow k j,ite_eq_right (by omega)] at b
    have a₁ := bit_bound x k
    have a₂ := bit_bound y k
    have b₁ := bit_bound x j
    have b₂ := bit_bound y j
    exact ⟨bit_on.mp (by omega),bit_off.mp (by omega)⟩
  · rintro ⟨hk,hj⟩
    have h : (x^^^(2^k)).testBit j = false := by
      simp [hj,show k≠j by omega]
    exact ⟨(x^^^(2^k))^^^(2^j),by rw [spread_drop hk,spread_bump h];omega⟩

end FixedOctal.Pack
