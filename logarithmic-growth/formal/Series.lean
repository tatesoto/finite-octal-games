import PortUniform
import MarkedEmit

namespace StopOctal.One17

/-- One fixed prefix. For *every* v≥32 add only digit 2 at the
end. M, the distance I, length N and digit function F are fixed.
Facts includes all SG and normal-play assertions for every v. -/
structure Series (H : Nat → Rules) (F : Nat → Nat) (N M I : Nat) : Prop where
  power : ∃ j, M=2^j
  pos : 0<I
  half : 2*I<M
  clean : F 0=0
  width : ∀ v, 32≤v → (H v).width=(v*M-I)*C-599487
  gap : ∀ v, 32≤v → N<(v*M-I)*C-599487
  digits : ∀ v, 32≤v → ∀ n,
    (H v).digit n=if n=(H v).width then 2 else if n≤N then F n else 0
  octal : ∀ v, 32≤v → ∀ n, (H v).digit n<8
  facts : ∀ v, 32≤v → Facts (H v) M

def mark (e : Nat) := 1+4*16^(2*e)
def coded (H : Nat → Rules) (e : Nat) := H (mark e)

theorem mark_large {e : Nat} (he : 0<e) : 32≤mark e := by
  have hh := Nat.pow_le_pow_right (by decide : 0<(16:Nat)) (by omega : 2≤2*e)
  unfold mark;omega

theorem Series.port {H F N M I} (s : Series H F N M I) :
    Marked.Port (coded H) F N M I where
  pos := s.pos
  lt := by have := s.half;omega
  width e he := s.width (mark e) (mark_large he)
  gap e he := s.gap (mark e) (mark_large he)
  digit e he n := by
    unfold coded
    rw [s.digits _ (mark_large he),s.width _ (mark_large he)]
    rfl
  bound e he := s.octal (mark e) (mark_large he)

namespace Geo.Net
open Lane Atom
variable {A B : Type} [DecidableEq A] {c : Space A B}

omit [DecidableEq A] in
theorem power (c : Space A B) : ∃ j, c.M=2^j := by
  refine ⟨6+4*(c.m+1),?_⟩
  rw [Nat.pow_add,Nat.pow_mul]
  rfl

omit [DecidableEq A] in
theorem clean (ws : List Wire) : digit ws 0=0 := by
  have ht : ¬Take 0 := by decide
  have ho : ¬One ws 0 := fun h => Nat.lt_irrefl 0 ((one_iff ws 0).mpr h).1
  simp [digit,ht,ho,d]

theorem family (P : Net c) (hf : ∀ v, 32≤v → Facts (P.G v) c.M) :
    Series P.G (digit P.wires) (span P.wires) c.M (c.dist (norm P.inp)) where
  power := power c
  pos := (c.range _).1
  half := by have := c.range (norm P.inp);omega
  clean := clean _
  width _ hv := P.width hv
  gap v hv := by
    have hb := P.beyond hv
    have hp := (P.seed_at (show 1≤v by omega)).room.1
    rw [Nat.sub_add_cancel hp] at hb
    exact hb
  digits _ hv := P.pad hv
  octal v _ n := (One17.literal (.seed (P.Seed v-1) 0 :: P.wires) n).1
  facts := hf

end Geo.Net
end StopOctal.One17
