import XPrefixUniversal
import XInterval

namespace FixedOctal
open Bits StopOctal

/-- The whole accepting cylinder of length m+2 yields 2^m distinct
exceptional positive heap sizes below the next binary block threshold. -/
theorem cylinder_density {e : Edits} {Z J c : Nat} {O : Nat→Prop} {L : Word→Prop}
    (p : Port e Z J O) (hc : 0<c) (hb : 65*J<Block.Q c) (hz : Z<Block.Q c)
    (h : Port.Selects c O L) (yes : ∀ w, L (false::false::w)) (m : Nat) :
    ∃ xs : List Nat, xs.length=2^m ∧ xs.Nodup ∧
      ∀ n∈xs, n<2^((canonical (21*J)).length+6*c*(m+4)) ∧
        ¬(NormalPlay.losing (e.rules true true) [n] ↔
          NormalPlay.losing (e.rules false false) [n]) := by
  let x := fun k => false::false::padded m k
  let f := fun k => value (Block.encode c Z J (x k))
  let xs := (List.range (2^m)).map f
  have inj {k l : Nat} (hk : k<2^m) (hl : l<2^m) (eq : f k=f l) : k=l := by
    have eq' : Block.encode c Z J (x k)=Block.encode c Z J (x l) := by
      exact (Block.canonical_encode p.scale_pos (x k)).trans
        ((congrArg canonical eq).trans (Block.canonical_encode p.scale_pos (x l)).symm)
    have a := Block.encode_inj hc p.scale_pos hb eq'
    have b : padded m k=padded m l := by
      change false::false::padded m k=false::false::padded m l at a
      exact (List.cons.inj (List.cons.inj a).2).2
    have z := congrArg value b
    simpa [value_padded,Nat.mod_eq_of_lt hk,Nat.mod_eq_of_lt hl] using z
  refine ⟨xs,by simp [xs],?_,?_⟩
  · unfold xs
    rw [List.Nodup,List.pairwise_map]
    exact List.nodup_range.imp_of_mem (fun hk hl ne e => ne (inj (List.mem_range.mp hk) (List.mem_range.mp hl) e))
  · intro n hn
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hn
    have xlen : (x k).length=m+2 := by simp [x,padded_length]
    have a := value_lt (Block.encode c Z J (x k))
    rw [Block.length_encode,xlen,Block.width] at a
    have b := p.probe hc hb hz h (x k)
    rw [ite_eq_left (yes _)] at b
    refine ⟨a,?_⟩
    intro u
    rw [NormalPlay.single,NormalPlay.single] at u
    have d : game (e.rules false false) (f k)=0 := by
      rw [←p.control.correct]
      have z := (p.marked (Block.index c (x k)) (Block.index_pos c (x k))).2.2
      have eq := congrArg value (Block.encoded_heap hc p.scale_pos hb hz (x k))
      rw [canonical_value] at eq
      change p.control.label (value (Block.encode c Z J (x k)))=0
      rwa [←eq]
    have s := u.mpr d
    unfold f at s
    omega

end FixedOctal

