import MovingClockDecode

/-! A one-bit alternative to 256 taps. Origin x=0 is absolute frame
51. The only clock input is the undelayed coincidence bit. At the
absolute frame H_k=51(2^k+4), k>0, delay 153 reads parity of the kth
binary prefix of 51/(F+1). The seven adjacent bits are recovered by
adding the power support and intersecting H, not by variable delays. -/
namespace Moving.OneBit
open Moving.Early

abbrev Pulse := Nat → Prop

def Flip (q : Pulse) (b : Nat → Nat) :=
  b 0=0 ∧ ∀ n, (q (n+1) → b (n+1)=0) ∧
                    (¬q (n+1) → b (n+1)=1-b n)

def phase (F x : Nat) := x%(F+1)%2

theorem oscillator {F : Nat} {q : Pulse} (hf : 0<F)
    (he : ∀ n, q n ↔ n%(F+1)=0) (b : Nat → Nat) :
    Flip q b ↔ b=phase F := by
  have up (n : Nat) (hn : ¬q (n+1)) : phase F (n+1)=1-phase F n := by
    have nz : (n+1)%(F+1) ≠ 0 := mt (he _).mpr hn
    have hh : (n+1)%(F+1)=n%(F+1)+1 := by
      have hu := Nat.mod_lt n (show 0<F+1 by omega)
      have h : (n+1)%(F+1)=(n%(F+1)+1)%(F+1) := by
        rw [Nat.add_mod n 1,Nat.mod_eq_of_lt (show 1<F+1 by omega)]
      by_cases lt : n%(F+1)+1<F+1
      · exact h.trans (Nat.mod_eq_of_lt lt)
      · rw [show n%(F+1)+1=F+1 by omega,Nat.mod_self] at h
        contradiction
    rw [phase,hh,phase]
    omega
  have ref : Flip q (phase F) :=
    ⟨by simp [phase],fun n => ⟨fun e => by simp [phase,(he _).mp e],up n⟩⟩
  constructor
  · intro h
    funext n
    induction n with
    | zero => exact h.1.trans ref.1.symm
    | succ n ih =>
      by_cases e : q (n+1)
      · exact ((h.2 n).1 e).trans ((ref.2 n).1 e).symm
      · rw [(h.2 n).2 e,ih]; exact (up n e).symm
  · rintro rfl;exact ref

/-- A single slot at the actual clock, with no delay taps. -/
def zero (a : Parameters) (s : Nat) := fun x => Clock.source a s x 0

theorem clock {a : Parameters} {s : Nat} (h : a.M=256) (hb : 1<a.beta)
    (hf : Clock.Fits a s) (b : Nat → Nat) :
    Flip (zero a s) b ↔ b=phase (a.F s) := by
  apply oscillator (a.frame _).1
  intro n
  obtain ⟨hp,hm,hk⟩ := Clock.powers (a:=a) (r:=0) h
  rw [zero,Clock.source,Clock.taps,
    Clock.two_clocks (Clock.aligned (r:=0) h hb hf) hk hp hm
      (by rw [Parameters.W,Clock.width_mul]),←Clock.width_mul]
  exact ⟨fun hz => Input.untapped_iff.mp hz.2,
    fun hz => ⟨by decide,Input.untapped_iff.mpr hz⟩⟩

theorem parity {F x : Nat} (hf : F%2=0) (hx : x%2=0) :
    phase F x=x/(F+1)%2 := by
  have hp : (F+1)*(x/(F+1))%2=x/(F+1)%2 := by
    rw [Nat.mul_mod,show (F+1)%2=1 by omega,Nat.one_mul,Nat.mod_mod]
  have hd := Nat.mod_add_div x (F+1)
  unfold phase
  omega

def pow (i : Nat) := 51*2^i
def pos (i : Nat) := pow i + 204
def powers : Sig := fun n => ∃ i, n=pow i
def input (b : Nat → Nat) : Sig := wire 51 (fun x => b x=1)
def H (P : Sig) := wire 204 P

def lane (P : Sig) (b : Nat → Nat) : Nat → Sig
  | 0 => fun n => H P n ∧ wire 153 (input b) n
  | j+1 => fun n => H P n ∧ both (lane P b j) P n

theorem two {i j k : Nat} :
    2^i+2^j=2^(k+1) ↔ i=k ∧ j=k := by
  rw [Nat.pow_succ]
  constructor
  · intro h
    have lt (a b : Nat) (e : 2^a+2^b=2^k*2) : 2^a≤2^k := by
      have le : a≤k := by
        apply Nat.le_of_not_lt
        intro hi
        have hl := Nat.pow_le_pow_of_le (by decide : 1<(2:Nat)) (show k+1≤a from hi)
        rw [Nat.pow_succ] at hl
        have := Nat.pow_pos (n:=b) (by decide : 0<(2:Nat))
        omega
      exact Nat.pow_le_pow_of_le (by decide) le
    have h1 := lt i j h
    have h2 := lt j i (by omega)
    exact ⟨(Nat.pow_right_inj (by decide : 1<(2:Nat))).mp (by omega),
      (Nat.pow_right_inj (by decide : 1<(2:Nat))).mp (by omega)⟩
  · rintro ⟨rfl,rfl⟩;omega

theorem aligned {i j k : Nat} :
    pos (k+1)=pos i+pow j ↔ i=k ∧ j=k := by
  rw [←two,pos,pos,pow,pow,pow];omega

variable {b : Nat → Nat} {P : Sig}

theorem lane_support (j n : Nat) (h : lane P b j n) : H P n := by
  cases j <;> exact h.1

theorem lane_start (b : Nat → Nat) (k : Nat) :
    lane powers b 0 (pos k) ↔ b (pow k)=1 := by
  constructor
  · rintro ⟨_,_,⟨i,h,rfl⟩,eq⟩
    have : i=pow k := by unfold pos at eq;omega
    rwa [←this]
  · intro h
    exact ⟨⟨pow k,⟨k,rfl⟩,rfl⟩,pow k+51,⟨pow k,h,rfl⟩,rfl⟩

theorem lane_shift (b : Nat → Nat) (j k : Nat) :
    lane powers b (j+1) (pos (k+1)) ↔ lane powers b j (pos k) := by
  constructor
  · rintro ⟨_,i,_,hi,⟨l,rfl⟩,eq⟩
    obtain ⟨_,⟨a,rfl⟩,rfl⟩ := lane_support _ _ hi
    have e : a=k := (aligned.mp eq).1
    subst a
    exact hi
  · intro h
    exact ⟨⟨_,⟨_,rfl⟩,rfl⟩,pos k,pow k,h,⟨k,rfl⟩,aligned.mpr ⟨rfl,rfl⟩⟩

theorem lane_bits (b : Nat → Nat) (j k : Nat) (hj : j≤k) :
    lane powers b j (pos k) ↔ b (pow (k-j))=1 := by
  induction j generalizing k with
  | zero => exact lane_start _ _
  | succ j ih =>
    cases k with
    | zero => omega
    | succ k => rw [show k+1-(j+1)=k-j by omega];exact (lane_shift b j k).trans (ih k (by omega))

/-- A stopped power generator only needs to be correct through the
observation. No future powers or symbols are used. -/
theorem causal {n : Nat} (h : ∀ i, i≤n → (P i ↔ powers i)) (j : Nat) :
    lane P b j n ↔ lane powers b j n := by
  have hs {x : Nat} (hx : x≤n) : H P x ↔ H powers x := by
    unfold H wire
    apply exists_congr
    intro i
    by_cases e : x=i+204
    · rw [h i (by omega)]
    · exact iff_of_false (fun u => e u.2) (fun u => e u.2)
  suffices ∀ x, x≤n → (lane P b j x ↔ lane powers b j x) from this _ (Nat.le_refl _)
  induction j with
  | zero => intro x hx;simp only [lane,hs hx]
  | succ j ih =>
    intro x hx
    simp only [lane,hs hx]
    apply and_congr_right
    intro _
    unfold both
    apply exists_congr
    intro i
    apply exists_congr
    intro l
    by_cases e : x=i+l
    · rw [ih i (by omega),h l (by omega)]
    · exact iff_of_false (fun y => e y.2.2) (fun y => e y.2.2)

end Moving.OneBit
