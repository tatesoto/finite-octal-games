import ShortWalkBuild

/-! The affine threshold generates every constant/linear singleton used by
    the exponent selectors. The stride proof includes both exponent orders. -/
namespace FixedOctal.Synthesis

theorem stride_ne {a b i j k:Nat} (db : ¬64∣a) (bp:0<b) (e:i<j)
    (h : a*64^i+b*64^j=(a+b)*64^k) : False := by
  have t : i<k := by
    by_cases t : i<k
    · exact t
    have x := Nat.mul_le_mul_left (a+b) (Nat.pow_le_pow_right (by decide : 0<64) (by omega : k≤i))
    have y := Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_right (by decide : 1<64) e) bp
    rw [Nat.add_mul a b (64^i)] at x
    omega
  have u : 64^(i+1)∣b*64^j :=
    Nat.dvd_trans (Nat.pow_dvd_pow 64 e) (Nat.dvd_mul_left _ _)
  have v : 64^(i+1)∣(a+b)*64^k :=
    Nat.dvd_trans (Nat.pow_dvd_pow 64 t) (Nat.dvd_mul_left _ _)
  rw [←h,←Nat.dvd_add_iff_left u,Nat.pow_succ,Nat.mul_comm a] at v
  exact db (Nat.dvd_of_mul_dvd_mul_left (Nat.pow_pos (by decide)) v)

theorem stride_eq {d i j k:Nat} (hd:5<d) (good:¬64∣(d-5))
    (h:5*64^i+(d-5)*64^j=d*64^k) : i=k := by
  have step : d=5+(d-5) := by omega
  rcases Nat.lt_trichotomy i j with e|rfl|e
  · exact False.elim (stride_ne (a:=5) (b:=d-5) (k:=k) (by decide) (by omega) e
      (by rwa [←step]))
  · rw [←Nat.add_mul,←step] at h
    exact (Nat.pow_right_inj (by decide : 1<64)).mp (Nat.eq_of_mul_eq_mul_left (by omega) h)
  · exact False.elim (stride_ne (a:=d-5) (b:=5) (k:=k) good (by decide) e
      (by rw [Nat.add_comm _ 5,←step,Nat.add_comm];exact h))

variable {P : Type} {τ C S D : P→Nat}

def stride (C S D : P→Nat) : Lang P :=
  fun p n=>∃ k, n=D p*64^(S p+k*C p)

theorem stride_built (s : Built τ (meet C S)) (hd:∀p,5<D p) (g:∀p,¬64∣(D p-5))
    (d : Built τ (fun p t=>t=D p)) (e : Built τ (fun p t=>t=D p-5)) :
    Built τ (stride C S D) := by
  have u := powers_built d (fun p=>by have := hd p;omega)
  have v := powers_built e (fun p=>by have := hd p;omega)
  apply ((s.plus v).and u).congr
  intro p n _
  have h := hd p
  have a : 5+(D p-5)=D p := by omega
  constructor
  · rintro ⟨⟨x,y,_,_,e,⟨i,rfl⟩,⟨j,rfl⟩⟩,⟨k,rfl⟩⟩
    exact ⟨i,by rw [stride_eq h (g p) e]⟩
  · rintro ⟨i,rfl⟩
    let b := S p+i*C p
    have pos : 0<64^b := Nat.pow_pos (by decide)
    exact ⟨⟨5*64^b,(D p-5)*64^b,by omega,Nat.mul_pos (by omega) pos,
      by rw [←Nat.add_mul,a],⟨i,rfl⟩,⟨b,rfl⟩⟩,⟨b,rfl⟩⟩

theorem affine (τ:P→Nat) (hτ:∀p,0<τ p) (a b:Nat) :
    Built τ (fun p n=>n=a*τ p+b) := by
  induction a with
  | zero => simpa using (Ready.single (τ:=τ) (Γ:=[]) b)
  | succ a ih =>
    by_cases e : a+b=0
    · have x : a=0 := by omega
      have y : b=0 := by omega
      simp [x,y]
      exact Ready.time hτ
    apply (ih.plus (Ready.time hτ)).congr
    intro p n _
    have g := hτ p
    have v := Nat.mul_le_mul_left a (show 1≤τ p by omega)
    rw [Nat.mul_one] at v
    rw [Nat.succ_mul]
    constructor
    · rintro ⟨i,j,_,_,e,rfl,rfl⟩;omega
    · intro h
      exact ⟨a*τ p+b,τ p,by omega,g,by omega,rfl,rfl⟩

theorem named (τ:P→Nat) (hτ:∀p,0<τ p) (a b:Nat) (d:P→Nat)
    (e:∀p,d p=a*τ p+b) : Built τ (fun p n=>n=d p) :=
  (affine τ hτ a b).congr (fun p _ _=>by rw [e p])

end FixedOctal.Synthesis
