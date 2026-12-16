import ShortPacked
import XSmall

/-! A strict check that intersecting with the power-pair grid removes all
    spurious horizontal and vertical shifts. -/
namespace FixedOctal.Pack

theorem bit_pow (i k : Nat) : bit (2^i) k = if i=k then 1 else 0 := by
  by_cases h : i=k <;> simp [bit,h]

def pairDigits (i j t : Nat) : Int := bit (2^i) t + 4*bit (2^j) t

theorem pair_eval {i j n : Nat} (hi : 2^i<2^n) (hj : 2^j<2^n) :
    eval 64 n (pairDigits i j)=powerPair i j := by
  unfold pairDigits
  rw [eval_add,eval_mul,eval_sixtyfour hi,eval_sixtyfour hj,spread_pow,spread_pow,powerPair]

theorem pair_step {i j a b k : Nat} {d : Int} (hd : d=1 ∨ d=4)
    (e : powerPair i j=powerPair a b+(63*d)*64^k) :
    (d=1 ∧ i=a+1 ∧ j=b) ∨ (d=4 ∧ i=a ∧ j=b+1) := by
  obtain ⟨n,l,r,p⟩ := liftBdd ⟨2^i,2^j,2^k⟩ ⟨2^a,2^b,2^(k+1)⟩ k
  have val : eval 64 n (fun t => pairDigits i j t+d*bit (2^k) t)=
      eval 64 n (fun t => pairDigits a b t+d*bit (2^(k+1)) t) := by
    rw [eval_add,eval_add,eval_mul,eval_mul,pair_eval l.1 l.2.1,pair_eval r.1 r.2.1,
      eval_sixtyfour l.2.2,eval_sixtyfour r.2.2,spread_pow,spread_pow,Int.pow_succ]
    rcases hd with rfl|rfl <;> omega
  have u := eval_inj (by decide) (fun t _ => by
    have u := bit_bound (2^i) t
    have v := bit_bound (2^j) t
    have a' := bit_bound (2^a) t
    have b' := bit_bound (2^b) t
    have k' := bit_bound (2^k) t
    have l' := bit_bound (2^(k+1)) t
    unfold pairDigits
    rcases hd with rfl|rfl <;> omega) val k p
  rw [bit_pow k k,bit_pow (k+1) k,ite_eq_left rfl,ite_eq_right (by omega)] at u
  unfold pairDigits at u
  have uu := bit_bound (2^i) k
  have vv := bit_bound (2^j) k
  have aa := bit_bound (2^a) k
  have bb := bit_bound (2^b) k
  rcases hd with rfl|rfl
  · have hk : bit (2^a) k = 1 := by omega
    rw [bit_pow] at hk
    have ha : a=k := by split at hk <;> omega
    subst k
    have ij : powerPair i j=powerPair (a+1) b := by
      rw [e]
      unfold powerPair;rw [Int.pow_succ];omega
    exact .inl ⟨rfl,pair_inj ij⟩
  · have hk : bit (2^b) k = 1 := by omega
    rw [bit_pow] at hk
    have hb : b=k := by split at hk <;> omega
    subst k
    have ij : powerPair i j=powerPair a (b+1) := by
      rw [e]
      unfold powerPair;rw [Int.pow_succ];omega
    exact .inr ⟨rfl,pair_inj ij⟩

theorem horiz_iff (i j a b : Nat) :
    (∃k : Nat,powerPair i j=powerPair a b+63*64^k) ↔ i=a+1 ∧ j=b := by
  constructor
  · rintro ⟨k,h⟩
    have v := pair_step (k:=k) (d:=1) (.inl rfl) h
    omega
  · rintro ⟨rfl,rfl⟩
    exact ⟨a,by unfold powerPair;rw [Int.pow_succ];omega⟩

theorem vert_iff (i j a b : Nat) :
    (∃k : Nat,powerPair i j=powerPair a b+252*64^k) ↔ i=a ∧ j=b+1 := by
  constructor
  · rintro ⟨k,h⟩
    have v := pair_step (k:=k) (d:=4) (.inr rfl) h
    omega
  · rintro ⟨rfl,rfl⟩
    exact ⟨b,by unfold powerPair;rw [Int.pow_succ];omega⟩

end FixedOctal.Pack
