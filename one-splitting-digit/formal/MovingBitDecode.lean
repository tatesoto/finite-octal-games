import MovingBit

/-! Assemble the eight bits at the boundary indexed by t=1,2,...
The origin t=0 initializes the machine and is *not* read as a byte. -/
namespace Moving.OneBit
open Moving.Early

def boundary (t : Nat) := pos (8*t)

theorem boundary_time (t : Nat) : boundary t=51*(256^t+4) := by
  rw [boundary,pos,pow,Nat.pow_mul,Nat.mul_add]

theorem prefix_div (y t j : Nat) (hj : j≤8*t) :
    Input.prefixValue y t / 2^j=pow (8*t-j)/y := by
  have e : 51*256^t=pow (8*t-j)*2^j := by
    rw [pow,Nat.mul_assoc,←Nat.pow_add,Nat.sub_add_cancel hj,Nat.pow_mul]
  rw [Input.prefixValue,e,Nat.div_div_eq_div_mul]
  exact Nat.mul_div_mul_right _ _ (Nat.pow_pos (by decide))

theorem bit_read {F t j : Nat} {P : Sig} (hf : F%2=0)
    (p : ∀ i, i≤boundary t → (P i ↔ powers i)) (ht : 1≤t) (hj : j<8) :
    lane P (phase F) j (boundary t) ↔
      (Input.prefixValue (F+1) t % 256).testBit j=true := by
  have n : j<8*t := by omega
  have even : pow (8*t-j)%2=0 := by
    rw [pow,show 8*t-j=(8*t-j-1)+1 by omega,Nat.pow_succ]
    omega
  rw [causal p,boundary,lane_bits _ _ _ (by omega),parity hf even]
  rw [show (256:Nat)=2^8 by rfl,Nat.testBit_mod_two_pow,decide_eq_true hj,Bool.true_and,
    Nat.testBit_eq_decide_div_mod_eq,decide_eq_true_eq,prefix_div _ t j (by omega)]

def Read (P : Sig) (b : Nat → Nat) (t x : Nat) :=
  x<256 ∧ ∀ j, j<8 → (lane P b j (boundary t) ↔ x.testBit j=true)

theorem word {F t x : Nat} {P : Sig} (hf : F%2=0)
    (p : ∀ i, i≤boundary t → (P i ↔ powers i)) (ht : 1≤t) :
    Read P (phase F) t x ↔ x=Input.prefixValue (F+1) t%256 := by
  have hu := Nat.mod_lt (Input.prefixValue (F+1) t) (show 0<256 by decide)
  constructor
  · rintro ⟨hx,hb⟩
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases hi : i<8
    · have e := (hb i hi).symm.trans (bit_read hf p ht hi)
      exact Bool.eq_iff_iff.mpr e
    · have hp : 256≤2^i := Nat.pow_le_pow_of_le (by decide : 1<(2:Nat)) (show 8≤i by omega)
      rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx hp),
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hu hp)]
  · rintro rfl
    exact ⟨hu,fun _ hi => bit_read hf p ht hi⟩

def digits (a : Nat → Nat) : Nat → Nat
  | 0 => 0
  | i+1 => 256*digits a i + a i

def recover? (a : Nat → Nat) (k : Nat) : Option Nat :=
  let z := digits a k
  if 0<z ∧ Input.lower k z=Input.upper k z then some (Input.upper k z) else none

def decode? (L : Line) (a : Nat → Nat) (k : Nat) :=
  (recover? a k).map fun y => Input.unpackCode (Input.inverseIndex (Input.frameIndex L) y)

def Reads (P : Sig) (b a : Nat → Nat) (k : Nat) :=
  ∀ i, i<k → Read P b (i+1) (a i)

/-- Compare by arithmetic only to the earlier byte prefix. This does
not supply 256 taps to the one-bit circuit. -/
theorem equivalent {F k : Nat} {P : Sig} {a : Nat → Nat}
    (hp : 0<F) (hf : F%256=0) (p : ∀ n, n≤boundary k → (P n ↔ powers n))
    (e : Reads P (phase F) a k) :
    digits a k=Input.digits (Input.byte F) k := by
  have obs (i : Nat) (hi : i<k) : a i=Input.sample (Input.byte F) i := by
    have hb : boundary (i+1)≤boundary k := by
      rw [boundary_time,boundary_time]
      have := Nat.pow_le_pow_of_le (by decide : 1<(256:Nat)) (show i+1≤k by omega)
      omega
    rw [Input.read_digit hp hf (Input.exact_latch hp hf)]
    exact (word (by omega : F%2=0) (fun n hn => p n (Nat.le_trans hn hb))
      (Nat.succ_pos i)).mp (e i hi)
  suffices ∀ n, n≤k → digits a n=Input.digits (Input.byte F) n from this _ (Nat.le_refl _)
  intro n
  induction n with
  | zero => intro _;rfl
  | succ n ih =>
    intro hn
    rw [digits,Input.digits,obs n hn,ih (by omega)]

theorem frame {L : Line} {s : Nat} (hm : L.a.M=256) :
    0<L.a.F s ∧ L.a.F s%256=0 :=
  ⟨(L.a.frame _).1,by rw [Clock.width_mul,hm,Nat.mul_mod_right]⟩

theorem correct {L : Line} {m x : Nat} (hm : L.a.M=256) (hb : 1<L.a.beta)
    (hf : Clock.Fits L.a (L.s (code m x))) {b : Nat → Nat}
    (e : Flip (zero L.a (L.s (code m x))) b) :
    (∃ a, ∀ k, Reads powers b a k) ∧
    (∃ k, ∀ P a, (∀ n, n≤boundary k → (P n ↔ powers n)) →
      Reads P b a k → decode? L a k=some (m,x)) ∧
    ∀ k P a, (∀ n, n≤boundary k → (P n ↔ powers n)) →
      Reads P b a k → ∀ z, decode? L a k=some z → z=(m,x) := by
  let F := L.a.F (L.s (code m x))
  obtain ⟨hp,hd⟩ := frame (s:=L.s (code m x)) hm
  rw [(clock hm hb hf b).mp e]
  have hl := Input.exact_latch hp hd
  have compare (k : Nat) (P : Sig) (a : Nat → Nat)
      (p : ∀ n, n≤boundary k → (P n ↔ powers n)) (r : Reads P (phase F) a k) :
      decode? L a k=Input.decode? L (Input.byte F) k := by
    rw [decode?,Input.decode?,recover?,Input.recover?,equivalent hp hd p r]
  obtain ⟨⟨u,hu⟩,hv⟩ := Input.decode_exact (L:=L) (a:=m) (x:=x) hd hl
  refine ⟨⟨fun i => Input.prefixValue (F+1) (i+1)%256,?_⟩,
    ⟨u,fun P a p r => (compare u P a p r).trans hu⟩,?_⟩
  · intro k i _
    apply (word (by omega : F%2=0) (fun n _ => Iff.rfl) (Nat.succ_pos i)).mpr
    rfl
  · intro k P a p r z hz
    exact hv k z ((compare k P a p r).symm.trans hz)

end Moving.OneBit
