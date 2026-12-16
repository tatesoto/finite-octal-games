import XSparse
import XSelectedGame
import XMargin

namespace FixedOctal
open Bits StopOctal

theorem list_preimages {A B : Type} (f : A→B) (xs : List B) (h : xs.Nodup)
    (g : ∀n∈xs,∃x,f x=n) : ∃ys : List A,ys.Nodup ∧ ys.map f=xs := by
  induction xs with
  | nil => exact ⟨[],by simp,by simp⟩
  | cons n ns ih =>
    obtain ⟨x,hx⟩ := g n (.head _)
    obtain ⟨ys,hn,he⟩ := ih (List.nodup_cons.mp h).2 (fun z hz => g z (.tail _ hz))
    refine ⟨x::ys, List.nodup_cons.mpr ⟨?_,hn⟩,by simp [hx,he]⟩
    intro u
    have w := List.mem_map_of_mem (f:=f) u
    rw [he,hx] at w
    exact (List.nodup_cons.mp h).1 w

theorem interval_differences {e : Edits} {Z J c q a N : Nat}
    {L : Word → Prop} {O : Nat→Prop} (P : Port e Z J O)
    (hc : 0<c) (hb : 65*J<Block.Q c) (hz : Z<Block.Q c)
    (S : Port.Selects c O L) (hN : N≤Block.Q c^q)
    (xs : List Nat) (hn : xs.Nodup)
    (hs : ∀n∈xs, a≤n ∧ n<a+N ∧
       ¬(NormalPlay.losing (e.rules true true) [n] ↔ NormalPlay.losing (e.rules false false) [n])) :
    xs.length≤2^(q+1) := by
  classical
  let f := fun x => Bits.value (Block.encode c Z J x)
  have preimage (n : Nat) (p : n∈xs) : ∃x, f x=n := by
    have t := (hs n p).2.2
    rw [P.exact_words hc hb hz S] at t
    have u : ∃ x,L x ∧ Bits.canonical n=Block.encode c Z J x := by
      apply Classical.byContradiction
      intro u
      exact t ⟨And.left,fun h => ⟨h,u⟩⟩
    obtain ⟨x,_,h⟩ := u
    exact ⟨x,(congrArg value h).symm.trans (canonical_value n)⟩
  obtain ⟨ys,yn,eq⟩ := list_preimages f xs hn preimage
  rw [←eq,List.length_map]
  apply Block.window_count hc P.scale_pos hb hz hN ys yn
  intro x h
  have nm := List.mem_map_of_mem (f:=f) h
  rw [eq] at nm
  exact ⟨(hs _ nm).1,(hs _ nm).2.1⟩

/-- The interval sparsity statement without real powers: D^(6c)≤4^(6c)N. -/
theorem interval_integer {e : Edits} {Z J c a N : Nat}
    {L : Word → Prop} {O : Nat→Prop} (P : Port e Z J O)
    (hc : 0<c) (hb : 65*J<Block.Q c) (hz : Z<Block.Q c)
    (S : Port.Selects c O L) (hN : 0<N) (xs : List Nat) (hn : xs.Nodup)
    (hs : ∀n∈xs, a≤n ∧ n<a+N ∧
       ¬(NormalPlay.losing (e.rules true true) [n] ↔ NormalPlay.losing (e.rules false false) [n])) :
    xs.length^(6*c) ≤ 4^(6*c)*N := by
  have ex : ∃ q : Nat,N≤Block.Q c^q := by
    refine ⟨N,?_⟩
    have hq : 2≤Block.Q c := by
      unfold Block.Q
      exact Nat.le_pow (by omega)
    exact Nat.le_trans (Nat.le_trans (Nat.le_succ _) (ClockMargin.edge N))
      (Nat.pow_le_pow_left hq _)
  obtain ⟨q,hq,hmin⟩ : ∃ q : Nat,N≤Block.Q c^q ∧ ∀ r,q>r → Block.Q c^r<N := by
    obtain ⟨b,hb⟩ := ex
    induction b using Nat.strongRecOn with
    | ind b ih =>
      by_cases h : ∃ i, i<b ∧ N≤Block.Q c^i
      · obtain ⟨i,p,t⟩ := h
        exact ih i p t
      · exact ⟨b,hb,fun r hr => by
          by_cases u : N≤Block.Q c^r
          · exact False.elim (h ⟨r,hr,u⟩)
          · omega⟩
  have d := interval_differences P hc hb hz S hq xs hn hs
  cases q with
  | zero =>
    have d' : xs.length≤4 := by omega
    exact Nat.le_trans (Nat.pow_le_pow_left d' _) (Nat.le_mul_of_pos_right _ hN)
  | succ q =>
    have u := hmin q (by omega)
    have power : (2^(q+1+1))^(6*c)=4^(6*c)*(Block.Q c)^q := by
      rw [show q+1+1=q+2 by omega,Nat.pow_add,Nat.mul_pow]
      change (2^q)^(6*c)*4^(6*c)=_
      rw [Nat.mul_comm]
      congr 1
      unfold Block.Q
      rw [←Nat.pow_mul]
      rw [←Nat.pow_mul]
      rw [Nat.mul_comm q]
    have b := Nat.pow_le_pow_left d (6*c)
    rw [power] at b
    exact Nat.le_trans b (Nat.mul_le_mul_left _ (by omega))

end FixedOctal
