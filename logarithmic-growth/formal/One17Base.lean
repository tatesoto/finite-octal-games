import Octal

/-!
Analytic ordinary-start proof for the 17-slot selector. The short moves
are written in families so witnesses do not require scanning 32768×1023
cases. Coordinates X and R use the first nonnegative representative.
-/
namespace StopOctal.One17

abbrev P : Nat := 32768
abbrev C : Nat := 1310720
abbrev D : Nat := 1920
abbrev S : Nat := 512
abbrev d : Nat := 77225
abbrev X : Nat := 917510
abbrev R : Nat := 950290
abbrev Xf : Nat := 32776
abbrev Rf : Nat := 65556
abbrev T : Nat := 1343496
abbrev O : Nat := 1277952

def bg (n : Nat) := 2*(n/128%256) + n%2

theorem bg_bound (n : Nat) : bg n < 512 := by unfold bg;omega
theorem bg_parity (n : Nat) : bg n%2=n%2 := by unfold bg;omega
theorem bg_wrap (n : Nat) : bg (n%C)=bg n := by unfold bg C;omega

def Take (n : Nat) :=
  n=1 ∨ (n%128=0 ∧ 128≤n ∧ n<32768) ∨ n=32776 ∨ n=917510

def Base (t : Nat) :=
  ((t%128=1 ∨ t%128=3) ∧ t<32768) ∨
  (t%128=0 ∧ 128≤t ∧ t<32768 ∧ t≠30848) ∨
  (t%128=2 ∧ 258≤t ∧ t≤32514 ∧ t≠1922 ∧ t≠30850) ∨
  t=132 ∨ t=32638 ∨ t=1932 ∨ t=30860 ∨ t=30836 ∨ t=30834

instance (n : Nat) : Decidable (Take n) := by unfold Take;infer_instance
instance (t : Nat) : Decidable (Base t) := by unfold Base;infer_instance

theorem base_bounds {t : Nat} (h : Base t) : 0<t ∧ t<32768 := by
  unfold Base at h;omega

theorem base_advance {m t : Nat} (h : Base t) :
    m%2≠(m+t)%2 ∨ (m/128 < (m+t)/128 ∧ (m+t)/128 < m/128+256) := by
  unfold Base at h;omega

theorem base_miss {m t : Nat} (h : Base t) : bg m ≠ bg (m+t) := by
  have he := base_advance (m:=m) h
  unfold bg;omega

structure Short (G : Rules) : Prop where
  whole : ∀ n, allow G 0 n ↔ Take n
  short : ∀ t, t≤32768 → (allow G 1 t ↔ Base t)
  split : ∀ t, allow G 2 t ↔ t=77225

variable {G : Rules} {n m t z : Nat}

theorem Short.source (h : Short G) (hm : 0<m) (hl : m<n) (hb : Base (n-m)) :
    MoveValue G bg n (bg m) := by
  refine .inr (.inl ⟨n-m,(h.short _ (Nat.le_of_lt (base_bounds hb).2)).mpr hb,by omega,?_⟩)
  exact congrArg bg (by omega)

/-- Opposite parities: use column c-1 when possible and c+125
otherwise. On the first odd heap there is only a whole removal. -/
theorem Short.odd_start (h : Short G) (hn : n≤32768) (hz : z<bg n)
    (he : z%2≠n%2) : MoveValue G bg n z := by
  unfold bg at hz
  by_cases h1 : n=1
  · exact .inl ⟨(h.whole n).mpr (.inl h1),by omega⟩
  by_cases hc : n%128≥1 ∧ 0<128*(z/2)+n%128-1
  · let m := 128*(z/2)+n%128-1
    have em : z=bg m := by unfold m bg;omega
    rw [em]
    apply h.source
    · exact hc.2
    · unfold m;omega
    · left;unfold m;omega
  · let m := 128*(z/2)+n%128+125
    have em : z=bg m := by unfold m bg;omega
    rw [em]
    apply h.source
    · unfold m;omega
    · unfold m;omega
    · left;unfold m;omega

/-- Equal parities: use the same column. The only deleted centre
difference is 241 rows, where a shift by 12 in either direction works. -/
theorem Short.even_start (h : Short G) (hn : n≤32768) (hz : z<bg n)
    (he : z%2=n%2) : MoveValue G bg n z := by
  unfold bg at hz
  let m := 128*(z/2)+n%128
  have hm : m<n := by unfold m;omega
  by_cases hh : n-m=30848
  · by_cases hc : n%128<116
    · have em : z=bg (m+12) := by unfold m bg;omega
      rw [em]
      exact h.source (by omega) (by omega) (by rw [show n-(m+12)=30836 by omega];decide)
    · have em : z=bg (m-12) := by unfold m bg;omega
      rw [em]
      exact h.source (by unfold m;omega) (by omega)
        (by rw [show n-(m-12)=30860 by unfold m at *;omega];decide)
  by_cases h0 : m=0
  · exact .inl ⟨(h.whole n).mpr (.inr (.inl (by unfold m at *;omega))),by unfold m at *;omega⟩
  have em : z=bg m := by unfold m bg;omega
  rw [em]
  apply h.source (by omega) hm
  right;left;unfold m at *;omega

theorem Short.start_spec (h : Short G) (hn : n≤32768) :
    IsMex (MoveValue G bg n) (bg n) := by
  constructor
  · rintro (⟨ht,hz⟩ | ⟨t,ht,hl,hz⟩ | ⟨t,u,v,ht,_,_,he,_⟩)
    · have := (h.whole n).mp ht
      unfold Take bg at *;omega
    · have hb := (h.short t (by omega)).mp ht
      apply base_miss (m:=n-t) hb
      rw [Nat.sub_add_cancel (by omega : t≤n)]
      exact hz.symm
    · have := (h.split t).mp ht;omega
  · intro z hz
    by_cases he : z%2=n%2
    · exact h.even_start hn hz he
    · exact h.odd_start hn hz he

theorem Short.ordinary_start (h : Short G) (hn : n≤32768) : game G n=bg n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    exact (game_spec G n).unique ((h.start_spec hn).convert (move_congr _ _ _ _
      (fun m hm => (ih m hm (by omega)).symm)))

end StopOctal.One17

