import Sample132
/-! Positive conjunctions for powers of two and for squaring a power of two. -/
namespace Linear132.Arithmetic
set_option maxHeartbeats 5000000
set_option maxRecDepth 30000
variable {k n a b p q : Nat}

def IsPow (a : Nat) := ∃r : Nat, a=2^r

theorem odd_power {a : Nat} (h : IsPow a) (e : a%2=1) : a=1 := by
  obtain ⟨r,rfl⟩ := h
  cases r with
  | zero => rfl
  | succ r => rw [Nat.pow_succ] at e; omega

theorem twice_power (a : Nat) : IsPow (2*a) ↔ IsPow a := by
  constructor
  · rintro ⟨r,hr⟩
    cases r with
    | zero => rw [Nat.pow_zero] at hr; omega
    | succ r => rw [Nat.pow_succ] at hr; exact ⟨r,by omega⟩
  · rintro ⟨r,rfl⟩
    exact ⟨r+1,by rw [Nat.pow_succ]; omega⟩

theorem xor_mask (hn : 0<n) :
    ((n-1) ^^^ n)=2*n-1 ↔ IsPow n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    have b := parity (n-1) n
    have a := Nat.xor_div_two (a:=n-1) (b:=n)
    by_cases e : n%2=0
    · have h := ih (n/2) (by omega) (by omega)
      have p : IsPow n ↔ IsPow (n/2) := by
        exact (congrArg IsPow (show n=2*(n/2) by omega)).to_iff.trans (twice_power _)
      rw [p,←h]
      rw [show (n-1)/2=n/2-1 by omega] at a
      omega
    · rw [show (n-1)/2=n/2 by omega,Nat.xor_self] at a
      constructor
      · intro h; exact ⟨0,by rw [Nat.pow_zero]; omega⟩
      · intro h; have := odd_power h (by omega); omega

def Pow (a : Nat) := ∃b, a=b+2 ∧ T 1 b (b+1) (b+b+2)

theorem power_iff (a : Nat) : Pow a ↔ 2≤a ∧ IsPow a := by
  constructor
  · rintro ⟨b,rfl,w⟩
    have v := (read _ _ _ _).mp w
    simp only [F,Nat.div_one] at v
    refine ⟨by omega,(xor_mask (by omega)).mp ?_⟩
    rw [show b+2-1=b+1 by omega]
    have z : b+1+1=b+2 := by omega
    rw [z] at v
    omega
  · intro h
    have v := (xor_mask (n:=a) (by omega)).mpr h.2
    refine ⟨a-2,by omega,(read _ _ _ _).mpr ⟨by decide,?_⟩⟩
    simp only [F,Nat.div_one]
    rw [show a-2+1=a-1 by omega, show a-1+1=a by omega]
    omega

theorem on_multiples (hk : 0<k) (a b c : Nat) :
    T k (k*a) (k*b) (k*c) ↔ T 1 a b c := by
  rw [read,read]
  simp only [F,Nat.mul_div_cancel_left _ hk,Nat.div_one]
  omega

theorem step_power (hk : 0<k) (b : Nat) :
    T k (k*b) (k*b+k) (k*b+k*b+k+k) ↔ IsPow (b+2) := by
  have v : k*(b+1)=k*b+k := Nat.mul_succ _ _
  have u : k*(b+b+2)=k*b+k*b+k+k := by rw [Nat.mul_add,Nat.mul_add]; omega
  rw [←v,←u,on_multiples hk,read]
  simp only [F,Nat.div_one]
  rw [← xor_mask (by omega)]
  rw [show b+2-1=b+1 by omega,show b+1+1=b+2 by omega]
  omega

/-- An elementary shortcut: the power a is divisible by p but not by 2p.
No Mersenne divisibility theorem is needed. -/
theorem rigid (pp : IsPow p) (pq : IsPow q) (pa : IsPow a)
    (hp : 2≤p) (ha : 2≤a) (eq : q=p+(p-1)*a) : a=p := by
  obtain ⟨i,rfl⟩ := pp
  obtain ⟨j,rfl⟩ := pq
  obtain ⟨t,rfl⟩ := pa
  have big := Nat.mul_pos (by omega : 0<2^i-1) (by omega : 0<2^t)
  have ij : i<j := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp (by omega)
  have hq := Nat.pow_dvd_pow 2 (show i≤j by omega)
  have hu : 2^i∣(2^i-1)*2^t := (Nat.dvd_add_right (Nat.dvd_refl _)).mp (eq ▸ hq)
  have hz : 2^i∣2^t := by
    have d := Nat.dvd_sub (Nat.dvd_mul_right (2^i) (2^t)) hu
    rw [Nat.sub_mul,Nat.one_mul,Nat.sub_sub_self (by
      exact Nat.le_mul_of_pos_left _ (Nat.two_pow_pos i))] at d
    exact d
  have it := (Nat.pow_dvd_pow_iff_le_right (by decide : 1<2)).mp hz
  by_cases h : i<t
  · have u := Nat.pow_dvd_pow 2 h
    have w := Nat.dvd_mul_left_of_dvd u (2^i-1)
    have l := Nat.pow_dvd_pow 2 ij
    have d := (Nat.dvd_add_left w).mp (eq ▸ l)
    have := (Nat.pow_dvd_pow_iff_le_right (by decide : 1<2)).mp d
    omega
  · rw [show t=i by omega]

def Sq (p q : Nat) :=
  ∃ k a, p=k+1 ∧ Pow p ∧ Pow q ∧ q=a+k+k+k+1 ∧
    Div k (a+k+k+k) ∧ T k a (a+k) (a+a+k+k)

theorem sq_iff (p q : Nat) : Sq p q ↔ 2≤p ∧ IsPow p ∧ q=p*p := by
  constructor
  · rintro ⟨k,a,ek,hp,hq,e,d,t⟩
    have p1 := (power_iff _).mp hp
    have q1 := (power_iff _).mp hq
    obtain ⟨hk,_,dd⟩ := (div_iff _ _).mp d
    rw [Nat.dvd_add_left (Nat.dvd_refl k),Nat.dvd_add_left (Nat.dvd_refl k),
      Nat.dvd_add_left (Nat.dvd_refl k)] at dd
    obtain ⟨b,rfl⟩ := dd
    have v := (step_power hk b).mp t
    have z : q=p+(p-1)*(b+2) := by
      rw [show p-1=k by omega,Nat.mul_add]
      omega
    have w := rigid p1.2 q1.2 v p1.1 (by omega) z
    rw [w,Nat.sub_mul,Nat.one_mul] at z
    have := Nat.le_mul_of_pos_left p (by omega : 0<p)
    exact ⟨p1.1,p1.2,by omega⟩
  · rintro ⟨hp,u,rfl⟩
    let k := p-1
    let b := p-2
    have hk : 0<k := by unfold k; omega
    have ep : b+2=p := by unfold b; omega
    have kp : k+1=p := by unfold k; omega
    have eq : p*p=k*b+k+k+k+1 := by
      have a : p*p=(k+1)*p := by rw [kp]
      rw [a,Nat.add_mul,Nat.one_mul,←ep,Nat.mul_add]; omega
    have pq : IsPow (p*p) := by
      obtain ⟨i,ei⟩ := u
      exact ⟨i+i,by rw [Nat.pow_add,ei]⟩
    refine ⟨k,k*b,kp.symm,(power_iff _).mpr ⟨hp,u⟩,
      (power_iff _).mpr ⟨by omega,pq⟩,eq,?_,(step_power hk b).mpr (by rw [ep]; exact u)⟩
    rw [div_iff]
    refine ⟨hk,by omega,?_⟩
    rw [Nat.dvd_add_left (Nat.dvd_refl k),Nat.dvd_add_left (Nat.dvd_refl k),
      Nat.dvd_add_left (Nat.dvd_refl k)]
    exact Nat.dvd_mul_right _ _

end Linear132.Arithmetic
