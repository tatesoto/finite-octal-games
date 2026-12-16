import EmitReady
/-! Effective extraction of binary digits and bitwise XOR. All iteration
bounds are built from numeric inputs, not from machine-dependent oracles. -/
namespace StopOctal.Effective.Ground
variable {X : Type} {C : Context X} {d k f g : X → Nat}

theorem rec_number (hd : Number C d)
    (v : X → Nat → Nat) (op : X → Nat → Nat → Nat)
    (h0 : Number C (fun x => v x 0))
    (hs : ∀ n, C.size≤n → Number (C.extend (prodCode num num) n)
      (fun u => op u.1 u.2.1 u.2.2))
    (he : ∀ x i, v x (i+1)=op x i (v x i)) :
    Number C (fun x => v x (d x)) := by
  apply (primitive num (z:=fun x => v x 0) (s:=op) hd h0 hs).eq
  intro x
  apply congrArg num
  dsimp only
  induction d x with
  | zero => rfl
  | succ i ih => rw [recur,ih,he]

theorem select_nat {P : X → Prop} [DecidablePred P]
    (hb : Boolean C (fun x => decide (P x))) (hf : Number C f) (hg : Number C g) :
    Number C (fun x => if P x then f x else g x) := by
  apply (Boolean.ite num (u:=f) (v:=g) hb hf hg).eq
  simp

theorem half (hd : Number C d) : Number C (fun x => d x/2) := by
  apply rec_number hd (fun _ i => i/2)
    (fun _ i z => if 2*(z+1)≤i+1 then z+1 else z) (numer C 0)
  · intro n _
    have hr : Number (C.extend (prodCode num num) n) (fun x => x.2.2) := current_value C num n
    exact select_nat (((numer _ 2).mul hr.inc).le (current_count C num n).inc)
      hr.inc hr
  · intro x i;split <;> omega

theorem third (hd : Number C d) : Number C (fun x => d x/3) := by
  apply rec_number hd (fun _ i => i/3)
    (fun _ i z => if 3*(z+1)≤i+1 then z+1 else z) (numer C 0)
  · intro n _
    have hr : Number (C.extend (prodCode num num) n) (fun x => x.2.2) := current_value C num n
    exact select_nat (((numer _ 3).mul hr.inc).le (current_count C num n).inc)
      hr.inc hr
  · intro x i;split <;> omega

theorem digit (hd : Number C d) (hk : Number C k) :
    Boolean C (fun x => (d x).testBit (k x)) := by
  have hu : Number C (fun x => d x/2^(k x)) := by
    apply iterate_spec num hk (fun x i => d x/2^i) (fun _ t => t/2)
    · simpa using hd
    · intro n _
      exact half (d:=Prod.snd) (current C num n)
    · intro x i;rw [Nat.pow_succ,Nat.div_div_eq_div_mul]
  apply (hu.sub ((numer _ 2).mul (half hu))).positive.eq
  intro x
  dsimp only
  rw [Nat.testBit_eq_decide_div_mod_eq]
  apply congrArg bit
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  omega

theorem assemble (n i : Nat) :
    n%2^(i+1)=n%2^i+(if n.testBit i then 2^i else 0) := by
  have h := Nat.mod_add_div (n%(2^i*2)) (2^i)
  rw [Nat.mod_mul_right_mod,Nat.mod_mul_right_div_self] at h
  rw [Nat.pow_succ,←h,Nat.testBit_eq_decide_div_mod_eq]
  by_cases he : n/2^i%2=1
  · simp [he]
  · have hz : n/2^i%2=0 := by omega
    simp [hz]

theorem xor_op (hf : Number C f) (hg : Number C g) :
    Number C (fun x => f x ^^^ g x) := by
  have h : Number C (fun x => (f x ^^^ g x) % 2^(f x+g x)) := by
    apply rec_number (hf.add hg) (fun x i => (f x ^^^ g x)%2^i)
      (fun x i z => z+(if (f x).testBit i ^^ (g x).testBit i then 2^i else 0))
    · simpa [Nat.mod_one] using numer C 0
    · intro n _
      have hi := current_count C num n
      have hr : Number (C.extend (prodCode num num) n) (fun u => u.2.2) := current_value C num n
      have ha := digit (d:=fun u => f u.1) (hf.lift (prodCode num num) n) hi
      have hb := digit (d:=fun u => g u.1) (hg.lift (prodCode num num) n) hi
      have hx : Boolean (C.extend (prodCode num num) n)
          (fun u => (f u.1).testBit u.2.1 ^^ (g u.1).testBit u.2.1) := by
        apply (ha.cond hb.neg hb).eq
        intro u
        dsimp only
        cases (f u.1).testBit u.2.1 <;> cases (g u.1).testBit u.2.1 <;> rfl
      exact hr.add (Boolean.ite num (u:=fun u => 2^u.2.1) (v:=fun _ => 0) hx
        ((numer (C.extend (prodCode num num) n) 2).pow (g:=fun u=>u.2.1) hi) (numer _ 0))
    · intro x i;rw [assemble,Nat.testBit_xor]
  apply h.eq
  intro x
  have h1 : f x<2^(f x+g x) := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) Nat.lt_two_pow_self
  have h2 : g x<2^(f x+g x) := Nat.lt_of_le_of_lt (Nat.le_add_left _ _) Nat.lt_two_pow_self
  exact congrArg num (Nat.mod_eq_of_lt (Nat.xor_lt_two_pow h1 h2))

end StopOctal.Effective.Ground

