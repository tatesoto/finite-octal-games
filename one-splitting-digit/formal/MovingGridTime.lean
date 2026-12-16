import MovingGrid
import MovingSpeed

/-! The geometric lower bound uses both endpoints, not an incorrect
multiplicative separation at each individual head step. -/
namespace Moving.Grid
open Moving.Early Moving.Serial

structure Head where
  I : Nat → Nat
  J : Nat → Nat
  diag : ∀ t, I t+J t=2*t
  upI : Rising I
  upJ : Rising J

def atStep (f o z : Nat) := (51*z-1)*f+o

theorem time_delta {f : Nat} (hf : 0<f) (o : Nat) {i j : Nat} (h : i≤j) :
    atStep f o i+(j-i) ≤ atStep f o j := by
  have hh := Nat.mul_le_mul_right f (show (51*i-1)+(j-i)≤51*j-1 by omega)
  rw [Nat.add_mul] at hh
  have := Nat.le_mul_of_pos_right (j-i) hf
  unfold atStep
  omega

theorem time_strict {f : Nat} (hf : 0<f) (o : Nat) : Expands (atStep f o) := by
  intro i j h
  have := time_delta hf o (Nat.le_of_lt h)
  omega

theorem jump {i j d : Nat} (h : i+d≤j) : 16^i+16^d≤16^j+1 := by
  have h1 := Nat.pow_le_pow_of_le (by decide : 1<(16:Nat)) h
  have h2 := Nat.le_mul_of_pos_left (16^d-1) (Nat.pow_pos (n:=i) (by decide : 0<(16:Nat)))
  rw [Nat.pow_add] at h1
  rw [Nat.mul_sub,Nat.mul_one] at h2
  have := Nat.pow_pos (n:=d) (by decide : 0<(16:Nat))
  have h3 := Nat.pow_le_pow_of_le (by decide : 1<(16:Nat)) (show i≤j by omega)
  omega

def Rapid (q : Nat → Nat) := ∀ {i j}, i≤j → q i+16^(j-i)≤q j+1

theorem Rapid.strict {q : Nat → Nat} (h : Rapid q) : Expands q := by
  intro i j hij
  have := h (Nat.le_of_lt hij)
  have := Nat.pow_le_pow_of_le (by decide : 1<(16:Nat)) (show 1≤j-i by omega)
  omega

theorem Rapid.expand {q r : Nat → Nat} (h : Rapid q) (g : Expands r) :
    Rapid (fun i => r (q i)) := by
  intro i j hij
  rcases Nat.eq_or_lt_of_le hij with rfl|lt
  · simp
  have h1 := h hij
  have h2 := g.gap (Nat.le_of_lt (h.strict lt))
  simp only
  omega

theorem Rapid.sparse {q : Nat → Nat} (h : Rapid q) {S : Sig}
    (maps : ∀ n, S n → ∃ i, q i=n) : Sparse S := by
  rintro a N k _ hk ⟨f,hf,hs⟩
  have choose (i : Nat) : ∃ j, i<k → q j=f i := by
    by_cases hi : i<k
    · obtain ⟨j,hj⟩ := maps _ (hf i hi).2.2
      exact ⟨j,fun _ => hj⟩
    · exact ⟨0,fun e => False.elim (hi e)⟩
  let g (i : Nat) := Classical.choose (choose i)
  have hg (i : Nat) (hi : i<k) : q (g i)=f i := Classical.choose_spec (choose i) hi
  have grow (i : Nat) (hi : i<k) : g 0+i ≤ g i := by
    induction i with
    | zero => exact Nat.le_refl _
    | succ i ih =>
      have h0 : f i < f (i+1) := hs i _ (Nat.lt_succ_self _) hi
      rw [←hg _ (by omega),←hg _ hi] at h0
      have := Expands.reflect h.strict h0
      have := ih (by omega)
      omega
  have hl : k-1<k := by omega
  have h0 := grow _ hl
  have h1 := h (show g 0≤g (k-1) by omega)
  rw [hg _ hk,hg _ hl] at h1
  have h2 := Nat.pow_le_pow_of_le (by decide : 1<(16:Nat)) (show k-1≤g (k-1)-g 0 by omega)
  have ha := (hf 0 hk).1
  have hb := (hf _ hl).2.1
  omega

theorem Rapid.unbounded {q : Nat → Nat} (h : Rapid q) (N : Nat) :
    ¬EP (Tail N (fun n => ∃ i, q i=n)) := by
  intro e
  obtain ⟨a,ha⟩ := (packing_finite _ _).mp
    ((h.sparse (fun _ z => z.2)).finite_of_ep e)
  have := Expands.lower h.strict (a+N)
  exact ha (q (a+N)) (by omega) ⟨by omega,_,rfl⟩

namespace Head

def address (H : Head) (t : Nat) := index (H.I t) (H.J t)

theorem increasing (H : Head) : Rapid H.address := by
  intro i j hij
  have h1 := H.upI hij
  have h2 := H.upJ hij
  have d1 := H.diag i
  have d2 := H.diag j
  have u := Nat.pow_le_pow_of_le (by decide : 1<(16:Nat)) h1
  have v := Nat.pow_le_pow_of_le (by decide : 1<(16:Nat)) h2
  unfold address index
  by_cases h : H.I i+(j-i)≤H.I j
  · have := jump h
    omega
  · have := jump (show H.J i+(j-i)≤H.J j by omega)
    omega

def physical (H : Head) (f o t : Nat) := atStep f o (H.address t)

theorem fast (H : Head) {f : Nat} (hf : 0<f) (o : Nat) :
    Rapid (H.physical f o) := Rapid.expand H.increasing (time_strict hf o)

theorem sparse (H : Head) {f : Nat} (hf : 0<f) (o : Nat) {S : Sig}
    (ht : ∀ n, S n → ∃ t, H.physical f o t=n) : Sparse S :=
  Rapid.sparse (H.fast hf o) ht

end Head

theorem no_stop {f : Nat} (hf : 0<f) (o N : Nat) :
    ¬EP (Tail N (fun n => ∃ i, atStep f o (16^i)=n)) := by
  have h : Rapid (fun i => 16^i) := by intro i j hij; exact jump (by omega)
  exact Rapid.unbounded (h.expand (time_strict hf o)) N

end Moving.Grid
