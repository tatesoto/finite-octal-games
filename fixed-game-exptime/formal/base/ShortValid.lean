import ShortValidity

/-! Exact language of tapes selected inside the two diagonal tests.
The order in the input word is MSB first, whereas block indices start
at the right-hand end; two low blocks are mandatory sentinels. -/
namespace FixedOctal.Block
open Bits

variable {c r k : Nat}

theorem raw_step (c : Nat) (x : Word) (b : Bool) :
    encoded c (b::x).reverse=2^c*encoded c x.reverse+(2^(c-1)+b.toNat) := by
  rw [List.reverse_cons,encoded_append]
  simp [encoded,Nat.mul_comm,Nat.add_comm]

theorem raw_bounds (hc : 3≤c) (b : Bool) : 2^(c-1)+b.toNat<2^c := by
  have g : 2^1≤2^(c-1) := Nat.pow_le_pow_right (by decide) (by omega)
  conv => rhs;rw [show c=c-1+1 by omega,Nat.pow_succ]
  cases b <;> simp only [Bool.toNat_true,Bool.toNat_false] <;> omega

theorem raw_small (hc : 3≤c) (x : Word) :
    encoded c x.reverse<2^(c*x.length) := by
  induction x with
  | nil => simp [encoded]
  | cons b x ih =>
    rw [raw_step,List.length_cons,Nat.mul_succ,Nat.add_comm (c*x.length),Nat.pow_add]
    have h := Nat.mul_le_mul_left (2^c) (Nat.succ_le_of_lt ih)
    rw [Nat.mul_succ] at h
    have := raw_bounds hc b
    omega

theorem raw_digit (hc : 3≤c) (b : Bool) {d : Nat} (hd : d<c) :
    (2^(c-1)+b.toNat).testBit d=true ↔ d=c-1 ∨ d=0 ∧ b=true := by
  by_cases e : d=c-1
  · subst d
    have g : b.toNat<2^(c-1) := by
      have u : 2^1≤2^(c-1) := Nat.pow_le_pow_right (by decide) (by omega)
      cases b <;> simp only [Bool.toNat_false,Bool.toNat_true] <;> omega
    rw [Nat.testBit_two_pow_add_eq,Nat.testBit_lt_two_pow g]
    simp
  · rw [Nat.testBit_two_pow_add_gt (show d<c-1 by omega)]
    cases b
    · simp [e]
    · rw [Bool.toNat_true,show 1 = 2^0 from rfl,Nat.testBit_two_pow]
      simp [e,eq_comm]

theorem raw_bits (hc : 3≤c) (x : Word) (j d : Nat) (hd : d<c) :
    (encoded c x.reverse).testBit (d+j*c)=true ↔
    j<x.length ∧ (d=c-1 ∨ d=0 ∧ x[j]?=some true) := by
  induction x generalizing j with
  | nil => simp [encoded]
  | cons b x ih =>
    rw [raw_step,Nat.testBit_two_pow_mul_add _ (raw_bounds hc b)]
    cases j with
    | zero => simp [hd,raw_digit hc b hd]
    | succ j =>
      have s : c≤d+(j+1)*c := by rw [Nat.succ_mul];omega
      rw [ite_eq_right (Nat.not_lt.mpr s),show d+(j+1)*c-c=d+j*c by rw [Nat.succ_mul];omega]
      simp [ih]

def content (x : Word) : Word := false::false::x.reverse

theorem content_rev (x : Word) : (content x).reverse=x++[false,false] := by
  simp [content]

theorem tape_bits (hc : 3≤c) (x : Word) (j d : Nat) (hd : d<c) :
    (tape c x).testBit (d+j*c)=true ↔
      j<x.length+2 ∧ (d=c-1 ∨ d=0 ∧ (content x)[j]?=some true) := by
  rw [tape,←content_rev,raw_bits hc _ _ _ hd]
  simp [content]

theorem decompose (hc : 3≤c) (n : Nat) :
    ∃ j d : Nat,d<c ∧ n=d+j*c := by
  refine ⟨n/c,n%c,Nat.mod_lt _ (by omega),?_⟩
  rw [Nat.mul_comm (n/c),Nat.add_comm,Nat.div_add_mod]

theorem tape_ok (hc : 3≤c) (x : Word) : validTape c (tape c x) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro n
    obtain ⟨j,d,h,rfl⟩ := decompose hc n
    intro e
    rcases ((tape_bits hc x j d h).mp e).2 with rfl|⟨rfl,_⟩
    · exact .inr ⟨j,rfl⟩
    · exact .inl ⟨j,rfl⟩
  · have q := tape_bits hc x 0 0 (by omega)
    simpa [content,show 0≠c-1 by omega] using q
  · have q := tape_bits hc x 1 0 (by omega)
    simpa [content,show 0≠c-1 by omega] using q
  · intro j h
    rw [show c-1+j*c+c=c-1+(j+1)*c by rw [Nat.succ_mul];omega] at h
    have d := ((tape_bits hc x (j+1) (c-1) (by omega)).mp h).1
    exact (tape_bits hc x j (c-1) (by omega)).mpr ⟨by omega,.inl rfl⟩

theorem tape_range (hc : 3≤c) (x : Word) :
    tape c x<2^(c*(x.length+2)) ∧ 2^(c*(x.length+2))≤2*tape c x := by
  constructor
  · have z := raw_small hc (content x)
    rw [content_rev] at z
    simpa [tape,content] using z
  · have h := (tape_bits hc x (x.length+1) (c-1) (by omega)).mpr ⟨by omega,.inl rfl⟩
    have u : 2^(c-1+(x.length+1)*c) ≤ tape c x := by
      apply Nat.le_of_not_gt
      intro z
      rw [Nat.testBit_lt_two_pow z] at h
      contradiction
    have b : c*(x.length+2)=(c-1+(x.length+1)*c)+1 := by
      rw [Nat.mul_comm c,Nat.succ_mul,Nat.succ_mul]
      omega
    rw [b,Nat.pow_succ]
    omega

theorem last_marker (hc : 3≤c) (hk : 2≤k) (hi : r<2^(c*k)) (lo : 2^(c*k)≤2*r) :
    r.testBit (c-1+(k-1)*c)=true := by
  have g : c*k=(c-1+(k-1)*c)+1 := by
    rw [Nat.mul_comm c k,show k*c=(k-1)*c+c by
      rw [←Nat.succ_mul,show (k-1).succ=k by omega]]
    omega
  rw [g,Nat.pow_succ] at lo
  rw [g] at hi
  exact Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt (by omega) hi

theorem validRange_bits (hc : 3≤c) (hk : 2≤k) (v : validTape c r)
    (hi : r<2^(c*k)) (lo : 2^(c*k)≤2*r) (j d : Nat) (hd : d<c) :
    r.testBit (d+j*c)=true ↔
      j<k ∧ (d=c-1 ∨ d=0 ∧ r.testBit (j*c)=true) := by
  constructor
  · intro h
    have a : j<k := by
      apply Nat.lt_of_not_ge
      intro f
      have u : c*k≤d+j*c := by rw [Nat.mul_comm c];have := Nat.mul_le_mul_right c f;omega
      have z := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hi
        (Nat.pow_le_pow_right (by decide) u))
      rw [z] at h;contradiction
    refine ⟨a,?_⟩
    rcases v.1 _ h with ⟨l,e⟩|⟨l,e⟩
    · have f := congrArg (·%c) e
      simp only [Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt hd,Nat.zero_mod] at f
      subst d
      exact .inr ⟨rfl,by simpa using h⟩
    · have f := congrArg (·%c) e
      simp only [Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt hd,
        Nat.mod_eq_of_lt (show c-1<c by omega)] at f
      exact .inl f
  · rintro ⟨hj,dj|⟨rfl,a⟩⟩
    · subst d
      have z := last_marker hc hk hi lo
      induction u : k-1-j generalizing j with
      | zero => rwa [show j=k-1 by omega]
      | succ m ih =>
        apply v.2.2.2 j
        rw [show c-1+j*c+c=c-1+(j+1)*c by rw [Nat.succ_mul];omega]
        exact ih (j+1) (by omega) (by omega)
    · simpa using a

def decode (c r m : Nat) : Word :=
  (List.ofFn (fun i : Fin m => r.testBit ((i.val+2)*c))).reverse

@[simp] theorem decode_length (c r m : Nat) : (decode c r m).length=m := by
  simp [decode]

theorem decoded_at (v : validTape c r) {m j : Nat} (hj : j<m+2) :
    (content (decode c r m))[j]?=some (r.testBit (j*c)) := by
  rcases j with _|(_|j)
  · simp [content,v.2.1]
  · simp [content,v.2.2.1]
  · simp [content,decode,show j<m by omega]

theorem decode_tape (hc : 3≤c) (x : Word) :
    decode c (tape c x) x.length=x := by
  have g : content (decode c (tape c x) x.length)=content x := by
    apply List.ext_getElem?
    intro j
    by_cases hj : j<x.length+2
    · rw [decoded_at (tape_ok hc x) hj]
      have e := tape_bits hc x j 0 (by omega)
      rw [Nat.zero_add] at e
      have hb : (tape c x).testBit (j*c)=true ↔ (content x)[j]?=some true := by
        simpa [hj,show 0≠c-1 by omega] using e
      have h : j<(content x).length := by simpa [content] using hj
      rw [List.getElem?_eq_getElem h] at hb ⊢
      exact congrArg some (Bool.eq_iff_iff.mpr (by simpa using hb))
    · rw [List.getElem?_eq_none_iff.mpr (by simp [content];omega),
          List.getElem?_eq_none_iff.mpr (by simp [content];omega)]
  simpa [content] using g

theorem tape_decode (hc : 3≤c) (hk : 2≤k) (v : validTape c r)
    (hi : r<2^(c*k)) (lo : 2^(c*k)≤2*r) :
    r=tape c (decode c r (k-2)) := by
  apply Nat.eq_of_testBit_eq
  intro n
  obtain ⟨j,d,hd,rfl⟩ := decompose hc n
  apply Bool.eq_iff_iff.mpr
  rw [validRange_bits hc hk v hi lo j d hd,tape_bits hc _ _ _ hd,decode_length,
    Nat.sub_add_cancel hk]
  by_cases u : j<k
  · rw [decoded_at v (m:=k-2) (j:=j) (by omega)]
    simp
  · simp [u]

theorem valid_tape_iff (hc : 3≤c) (hk : 2≤k) :
    (validTape c r ∧ r<2^(c*k) ∧ 2^(c*k)≤2*r) ↔
      ∃ x : Bits.Word,k=x.length+2 ∧ r=tape c x := by
  constructor
  · rintro ⟨v,hi,lo⟩
    exact ⟨decode c r (k-2),by simp [Nat.sub_add_cancel hk],tape_decode hc hk v hi lo⟩
  · rintro ⟨x,rfl,rfl⟩
    exact ⟨tape_ok hc x,tape_range hc x⟩

end FixedOctal.Block

