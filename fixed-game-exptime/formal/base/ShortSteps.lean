import ShortPair
import ShortPowers

/-! The two-power exponent grid. -/
namespace FixedOctal.Synthesis
open Pack
variable {P : Type} {τ : P→Nat} {Γ : List (Lang P)} {F : Lang P}

def pairs (A : P→Nat→Nat→Prop) : Lang P :=
  fun p t => ∃i j, (t:Int)=powerPair i j ∧ A p i j

theorem power_int (D : P→Nat) (p:P) (n:Nat) :
    power D p n ↔ ∃k : Nat,(n:Int)=(D p:Int)*64^k := by
  unfold power
  constructor
  · rintro ⟨k,rfl⟩
    exact ⟨k,by rw [Int.natCast_mul,Int.natCast_pow];rfl⟩
  · rintro ⟨k,e⟩
    exact ⟨k,Int.ofNat_inj.mp (by rw [Int.natCast_mul,Int.natCast_pow];exact e)⟩

theorem pow_pos (i : Nat) : 0<(64:Int)^i := Int.pow_pos (by decide)

theorem pair_pos (i j : Nat) : 0<powerPair i j := by
  have a := pow_pos i
  have b := pow_pos j
  unfold powerPair;omega

theorem pairs_built {A : P→Nat→Nat→Prop}
    (g : Ready τ Γ F) (e : ∀ p (n i j : Nat),(n:Int)=powerPair i j → (F p n ↔ A p i j)) :
    Ready τ Γ (pairs A) := by
  have u : Ready τ Γ (power (fun _=>1)) := Built.lift (const_power τ 1 (by decide))
  have v : Ready τ Γ (power (fun _=>4)) := Built.lift (const_power τ 4 (by decide))
  apply ((u.plus v).and g).congr
  intro p n _
  constructor
  · rintro ⟨⟨a,b,_,_,k,h1,h4⟩,f⟩
    obtain ⟨i,hi⟩ := (power_int _ _ _).mp h1
    obtain ⟨j,hj⟩ := (power_int _ _ _).mp h4
    have eq : (n:Int)=powerPair i j := by unfold powerPair;omega
    exact ⟨i,j,eq,(e p n i j eq).mp f⟩
  · rintro ⟨i,j,eq,g⟩
    refine ⟨?_,(e p n i j eq).mpr g⟩
    have a := pow_pos i
    have b := pow_pos j
    unfold powerPair at eq
    exact ⟨(64^i:Int).toNat,(4*64^j:Int).toNat,by omega,by omega,by omega,
      (power_int _ _ _).mpr ⟨i,by omega⟩,(power_int _ _ _).mpr ⟨j,by omega⟩⟩

theorem pairs_step (A : P→Nat→Nat→Prop) (d:Nat) (hd : 0<d) (p:P) (n:Nat) :
    plus (pairs A) (power (fun _=>d)) p n ↔
      ∃a b,A p a b ∧ ∃k:Nat,(n:Int)=powerPair a b+(d:Int)*64^k := by
  constructor
  · rintro ⟨u,v,_,_,e,⟨a,b,f,g⟩,hv⟩
    obtain ⟨k,z⟩ := (power_int _ _ _).mp hv
    exact ⟨a,b,g,k,by omega⟩
  · rintro ⟨a,b,g,k,h⟩
    have u := pair_pos a b
    have v := Int.mul_pos (show 0<(d:Int) by omega) (pow_pos k)
    exact ⟨(powerPair a b).toNat,((d:Int)*64^k).toNat,by omega,by omega,by omega,
      ⟨a,b,by omega,g⟩,(power_int _ _ _).mpr ⟨k,by omega⟩⟩

theorem advanceH (A : P→Nat→Nat→Prop) (p:P) {n i j : Nat}
    (h : (n:Int)=powerPair i j) :
    plus (pairs A) (power (fun _=>63)) p n ↔ 0<i ∧ A p (i-1) j := by
  rw [pairs_step _ _ (by decide),h]
  constructor
  · rintro ⟨a,b,g,f⟩
    obtain ⟨rfl,rfl⟩ := (horiz_iff i j a b).mp f
    exact ⟨by omega,g⟩
  · rintro ⟨hi,g⟩
    exact ⟨_,_,g,(horiz_iff _ _ _ _).mpr ⟨by omega,rfl⟩⟩

theorem advanceV (A : P→Nat→Nat→Prop) (p:P) {n i j : Nat}
    (h : (n:Int)=powerPair i j) :
    plus (pairs A) (power (fun _=>252)) p n ↔ 0<j ∧ A p i (j-1) := by
  rw [pairs_step _ _ (by decide),h]
  constructor
  · rintro ⟨a,b,g,f⟩
    obtain ⟨rfl,rfl⟩ := (vert_iff i j a b).mp f
    exact ⟨by omega,g⟩
  · rintro ⟨hj,g⟩
    exact ⟨_,_,g,(vert_iff _ _ _ _).mpr ⟨rfl,by omega⟩⟩

end FixedOctal.Synthesis
