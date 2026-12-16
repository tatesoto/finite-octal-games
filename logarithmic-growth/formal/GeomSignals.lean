import GeomNet

namespace StopOctal.One17.Geo.Net
open Atom Lane
variable {A B : Type} [DecidableEq A] [DecidableEq B] {c : Space A B}
  {P : Net c} {v : Nat}

noncomputable def delays (P : Net c) (v : Nat) := P.base.augmented (P.Seed v-1)

namespace Run
variable (r : P.Run v)

def L (k : Nat) := ∃ x i, c.At x i k ∧ r.val x i
def W (k : Nat) := ∃ x i, c.At x i k ∧ r.val x i ∧ P.Visible x

variable {i j k m n : Nat} {x y : Lane A B}

theorem logical (ha : c.At x i k) : r.L k ↔ r.val x i := by
  constructor
  · rintro ⟨y,j,hb,hy⟩
    obtain ⟨rfl,rfl⟩ := ha.unique hb
    exact hy
  · exact fun h => ⟨x,i,ha,h⟩

theorem output (ha : c.At x i k) : r.W k ↔ r.val x i ∧ P.Visible x := by
  constructor
  · rintro ⟨y,j,hb,hy,he⟩
    obtain ⟨rfl,rfl⟩ := ha.unique hb
    exact ⟨hy,he⟩
  · exact fun h => ⟨x,i,ha,h⟩

theorem sum (ha : c.At x i k) :
    (∃ m n, r.L m ∧ r.L n ∧ m+n=k) ↔ PairIn r.val x i := by
  constructor
  · rintro ⟨m,n,⟨y,j,hb,hy⟩,⟨z,l,hc,hz⟩,rfl⟩
    obtain ⟨he,b,rfl,h⟩ := Space.sum_iff hb hc ha
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨b,j,l,rfl,hb.1,hc.1,he.symm,hy,hz⟩
    · exact ⟨b,l,j,rfl,hc.1,hb.1,by omega,hz,hy⟩
  · rintro ⟨b,j,l,rfl,hj,hl,rfl,hy,hz⟩
    have hb := c.at_pos (jack b false) hj
    have hc := c.at_pos (jack b true) hl
    have ht := hb.sum hc (c.ports b).symm
    exact ⟨_,_,⟨_,_,hb,hy⟩,⟨_,_,hc,hz⟩,by have := ht.2;have := ha.2;omega⟩

theorem delay (ha : c.At x i k) :
    (∃ t m, t∈(P.delays v).J ∧ k=m+t+1 ∧ r.L m) ↔ P.DelayIn r.val x i := by
  constructor
  · rintro ⟨t,m,ht,he,y,j,hb,hy⟩
    have hm : k=m+(t+1) := by omega
    rcases (P.laws.2.1 t).mp ht with ⟨_,hf⟩|⟨b,a,l,hw,hr⟩
    · exact (hf.no ha hb hm).elim
    obtain ⟨rfl,rfl,hj⟩ := hr.matching ha hb hm
    exact ⟨_,j,l,hw,hb.1,hj.symm,hy⟩
  · rintro ⟨y,j,l,hw,hj,rfl,hy⟩
    obtain ⟨hn,_,hl⟩ := P.legal hw
    obtain ⟨t,hr⟩ := Space.routable (c:=c) hn hl
    have ht : P.Lag t := .inr ⟨_,_,_,hw,hr⟩
    have hpos := hr.positive
    cases t with
    | zero => omega
    | succ t =>
      have hb := c.at_pos y hj
      have hc := hr.forward hb
      exact ⟨t,_,(P.laws.2.1 _).mpr ht,by have := hc.2;have := ha.2;omega,_,_,hb,hy⟩

theorem seed (hv : 1≤v) (ha : c.At x i k) :
    (∃ t, t∈(P.delays v).E ∧ k=t+1) ↔ x=norm P.inp ∧ i=v := by
  have hs := P.seed_at hv
  have hn := hs.room.1
  constructor
  · rintro ⟨t,ht,he⟩
    rcases List.mem_cons.mp ht with h|h
    · have hh : k=P.Seed v := by omega
      rw [hh] at ha;exact ha.unique hs
    · subst k;exact (((P.laws.1 t).mp h).2 _ ha.meets).elim
  · rintro ⟨rfl,rfl⟩
    exact ⟨_,.head _,by have := ha.2;have := hs.2;omega⟩

theorem on_lane (hv : 1≤v) (ha : c.At x i k) :
    r.L k ↔ 1≤k ∧ ¬(P.delays v).forbidden r.L k := by
  rw [logical r ha,r.law x i ha.1]
  unfold Delays.forbidden
  rw [r.sum ha,seed hv ha,r.delay ha]
  have hk := ha.room.1
  grind

theorem logic (hv : 1≤v) (k : Nat) :
    r.L k ↔ 1≤k ∧ ¬(P.delays v).forbidden r.L k := by
  by_cases h : c.Outside k
  · constructor
    · rintro ⟨x,i,ha,_⟩;exact (h x ha.meets).elim
    · rintro ⟨hk,hf⟩
      exfalso
      apply hf
      by_cases hw : k≤c.M
      · cases k with
        | zero => omega
        | succ j => exact .inr (.inl ⟨j,.tail _ ((P.laws.1 _).mpr ⟨hw,h⟩),rfl⟩)
      obtain ⟨f,j,i,m,hf,hj,hl,hj',hm,he⟩ := h.cover (by omega)
      cases j with
      | zero => omega
      | succ j =>
        exact .inr (.inr ⟨j,m,(P.laws.2.1 _).mpr (.inl ⟨hl,hj'⟩),by omega,
          f,i,hm,r.fillers f hf _ hm.1⟩)
  · have he : ∃ x, c.Meets k x := Classical.byContradiction fun e =>
      h (fun x hx => e ⟨x,hx⟩)
    obtain ⟨x,hx⟩ := he
    obtain ⟨i,hi⟩ := hx.index
    exact r.on_lane hv hi

end Run
end StopOctal.One17.Geo.Net
