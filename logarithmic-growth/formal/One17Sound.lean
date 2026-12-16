import One17Miss

/-! The sole remaining mex dependency is the local unary contact law on
labels 0..17. All low options and all splits have already been discharged. -/
namespace StopOctal.One17

def Unary (G : Rules) (f : Nat → Nat) (n a : Nat) :=
  ∃ t m, allow G 1 t ∧ 0<m ∧ m+t=n ∧ f m=512+a

def Labels (G : Rules) (f : Nat → Nat) :=
  ∀ n a, f n=512+a → IsMex (Unary G f n) a

variable {G : Rules} {f : Nat → Nat} {x y n m z t i j a : Nat}

theorem Shape.high_split (h : Shape f) (he : x+y+d=n)
    (ha : High n a) : (f x ^^^ f y) ≠ 512+a := by
  rcases h.stamps x with h1|⟨u,h1,e1⟩ <;> rcases h.stamps y with h2|⟨v,h2,e2⟩
  · have hu : (f x ^^^ f y)<512 := Nat.xor_lt_two_pow (n:=9) h1.bound h2.bound
    omega
  · rw [e2,Nat.xor_comm]
    exact ha.no_self h2 (by omega : y+x+d=n) h1
  · rw [e1]
    exact ha.no_self h1 he h2
  · rw [e1,e2,h1.xor h2]
    have hx := h1.bound
    have hy := h2.bound
    have hu : (u ^^^ v)<512 :=
      Nat.xor_lt_two_pow (n:=9) (by change u<512;omega) (by change v<512;omega)
    omega

theorem Shape.high_miss (h : Shape f) (hw : Hardware G) (hl : Labels G f)
    (hn : 512≤f n) : ¬MoveValue G f n (f n) := by
  obtain ⟨a,ha,hf⟩ := h.heavy hn
  rintro (⟨_,he⟩|⟨t,ht,ht',he⟩|⟨t,u,v,ht,_,_,he,eq⟩)
  · omega
  · exact (hl n a hf).1 ⟨t,n-t,ht,by omega,by omega,he.symm.trans hf⟩
  · have ht' : t=d := (hw.split t).mp ht
    exact h.high_split (ht' ▸ he) ha (eq.symm.trans hf)

theorem Shape.full_mex (h : Shape f) (hw : Hardware G) (hl : Labels G f) (n : Nat) :
    IsMex (MoveValue G f n) (f n) := by
  by_cases hn : n≤32768
  · rw [h.prefix_eq n hn]
    exact (hw.toShort.start_spec hn).convert
      (move_congr G bg f n (fun m hm => (h.prefix_eq m (by omega)).symm))
  constructor
  · by_cases hh : f n<512
    · exact h.miss hw (by omega) hh
    · exact h.high_miss hw hl (by omega)
  · intro z hz
    by_cases hb : z<512
    · exact h.fill hw (by omega) hb hz
    obtain ⟨a,ha,he⟩ := h.heavy (n:=n) (by omega)
    obtain ⟨t,m,ht,hm,hn',hu⟩ := (hl n a he).2 (z-512) (by omega)
    exact lift_one ht hn' hm (by omega)

theorem Shape.realized (h : Shape f) (hw : Hardware G) (hl : Labels G f) :
    game G=f := funext fun n => (game_unique G f (h.full_mex hw hl) n).symm

theorem Shape.bounded (h : Shape f) (hw : Hardware G) (hl : Labels G f) (n : Nat) :
    game G n≤529 := by rw [h.realized hw hl];exact h.max n

end StopOctal.One17
