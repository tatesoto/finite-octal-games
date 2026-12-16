import GeomMask

namespace StopOctal.One17.Geo

theorem span_le {ws : List Wire} {x : Nat} (hx : 3000000≤x)
    (hw : ∀ w∈ws, amount w≤x) : span ws≤x := by
  induction ws with
  | nil => exact hx
  | cons w ws ih =>
    have he : span (w::ws)=max (amount w) (span ws) := rfl
    have hh := ih (fun u hu => hw u (.tail _ hu))
    have := hw w (.head _);omega

namespace Net
open Atom Lane
variable {A B : Type} [DecidableEq A] {c : Space A B}
  (P : Net c) {v t : Nat}

def u := c.dist (norm c.f)-c.dist (norm P.inp)-1

noncomputable def wires := P.base.extra P.u

noncomputable def G (v : Nat) := addSeed P.wires (P.Seed v-1)

theorem gap : 2≤P.u+1 ∧ P.u+1+c.dist (norm P.inp)=c.dist (norm c.f) ∧ P.u+1<c.M := by
  have := c.first (norm P.inp) (by simp [norm,P.ne])
  have := c.range (norm c.f)
  unfold u;omega

theorem short (w : Wire) (hw : w∈P.wires) : amount w≤16*c.M*C := by
  have hu := P.gap.2.2
  unfold wires Delays.extra at hw
  rcases List.mem_cons.mp hw with rfl|hw
  · simp only [amount,C,D];omega
  rcases List.mem_cons.mp hw with rfl|hw
  · simp only [amount,C,D];omega
  cases w with
  | seed t j =>
    have he := (P.laws.1 t).mp ((Delays.full_seed j).mp hw)
    simp only [amount,C,D];omega
  | lag t j =>
    have he := ((P.laws.2.1 t).mp ((Delays.full_lag j).mp hw)).bounded
    simp only [amount,C,D];omega
  | mask t j =>
    have he := ((P.laws.2.2 t).mp ((Delays.full_mask j).mp hw)).bounded
    simp only [amount,C,D];omega

theorem fixed_width : span P.wires≤16*c.M*C := by
  apply span_le _ P.short
  have := c.width;unfold C;omega

theorem beyond (hv : 32≤v) : span P.wires<(P.Seed v-1+1)*C-599487 := by
  have he := (P.seed_at (by omega : 1≤v)).2
  have := c.range (norm P.inp)
  have := c.width
  have := Nat.mul_le_mul_right c.M hv
  have hh := P.fixed_width
  unfold C at hh ⊢
  omega

theorem width (hv : 32≤v) : (P.G v).width=P.Seed v*C-599487 := by
  have hs := (P.seed_at (by omega : 1≤v)).room.1
  exact One17.moving (P.Seed v) hs

theorem pad (hv : 32≤v) (n : Nat) :
    (P.G v).digit n = if n=(P.G v).width then 2 else
      if n≤span P.wires then digit P.wires n else 0 := by
  have hb := P.beyond hv
  have hw : amount (.seed (P.Seed v-1) 0)=(P.Seed v-1+1)*C-599487 :=
    One17.moving (P.Seed v-1+1) (by omega)
  rw [←hw] at hb
  have hh := final_digit hb n
  rw [←hw] at hh
  exact hh

namespace Run
variable {P} (r : P.Run v)

theorem flexible (hv : 32≤v) : ∃ j, r.L j ∧ P.Seed v-1=j+P.u := by
  have hp : 1≤v := by omega
  have hf := c.at_pos (norm c.f) hp
  have hg := P.gap
  have he := (P.seed_at hp).2
  exact ⟨_,⟨_,_,hf,r.fillers _ (.inl rfl) v hp⟩,by have := hf.2;omega⟩

variable [DecidableEq B]

theorem selects (hv : 32≤v) : Selects (P.G v) r.L r.W := by
  exact (Delays.single (e:=P.base) (u:=P.u) (t:=P.Seed v-1)
    (r.solution (by omega)) (r.flexible hv) (P.beyond hv)).2.2

end Run
end Net
end StopOctal.One17.Geo
