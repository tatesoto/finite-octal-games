import ShortSteps
import XWalk

/-! Two mutually recursive signals produce one residue class of powers,
    with the offset and stride obtained from the single moving threshold. -/
namespace FixedOctal.Synthesis
open Pack Walk
variable {P : Type} {τ C S : P→Nat}

def meet (C S : P→Nat) : Lang P := fun p n => ∃ k, n=5*64^(S p+k*C p)

theorem walk_built (hc : ∀p,0<C p)
    (seed : Built τ (fun p t=>t=5*64^(S p)))
    (off : Built τ (power (fun p=>64^(C p)+4))) : Built τ (meet C S) := by
  let H := fun p=>Horizontal (C p) (S p)
  let V := fun p=>Vertical (C p) (S p)
  let L := [pairs H,pairs V]
  have mh : pairs H∈L := by simp [L]
  have mv : pairs V∈L := by simp [L]
  have rh := Ready.add (.inl mh) (.inr (Built.lift (const_power τ 63 (by decide))))
  have rv := Ready.add (.inl mv) (.inr (Built.lift (const_power τ 252 (by decide))))
  have dg := const_power τ 5 (by decide)
  have offeq (p:P) (n i j:Nat) (e:(n:Int)=powerPair i j) :
      power (fun p=>64^(C p)+4) p n ↔ i=j+C p := by
    rw [power_int,e,←offsetLine]
    simp only [Int.natCast_add,Int.natCast_pow]
    rfl
  have deq (p:P) (n i j:Nat) (e:(n:Int)=powerPair i j) :
      power (fun _=>5) p n ↔ i=j := by
    rw [power_int,e,←diagLine]
    rfl
  have seq (p:P) (n i j:Nat) (e:(n:Int)=powerPair i j) :
      n=5*64^(S p) ↔ i=S p ∧ j=S p := by
    have a : ((5*64^(S p):Nat):Int)=powerPair (S p) (S p) := by
      rw [Int.natCast_mul,Int.natCast_pow,show ((64:Nat):Int)=64 by rfl]
      unfold powerPair;omega
    constructor
    · intro f
      exact pair_inj (e.symm.trans ((congrArg Int.ofNat f).trans a))
    · rintro ⟨rfl,rfl⟩
      exact Int.ofNat_inj.mp (e.trans a.symm)
  have h : Ready τ L (pairs H) := by
    apply pairs_built ((Built.lift seed).or ((rh.diff (Built.lift off)).or (rv.and (Built.lift dg))))
    intro p n i j e
    rw [seq p n i j e,advanceH _ _ e,advanceV _ _ e,offeq p n i j e,deq p n i j e]
    simp only [and_assoc]
    exact (h_correct (hc p) (S p) i j).symm
  have v : Ready τ L (pairs V) := by
    apply pairs_built ((rh.and (Built.lift off)).or (rv.diff (Built.lift dg)))
    intro p n i j e
    rw [advanceH _ _ e,advanceV _ _ e,offeq p n i j e,deq p n i j e]
    simp only [and_assoc]
    exact (v_correct (hc p) (S p) i j).symm
  have all : ∀f∈L,Ready τ L f := by
    intro f hf
    rcases List.mem_cons.mp hf with rfl|t
    · exact h
    · obtain rfl := List.mem_singleton.mp t
      exact v
  apply ((tie all _ mh).and dg).congr
  intro p n _
  constructor
  · rintro ⟨⟨i,j,e,hi⟩,d⟩
    obtain rfl := (deq p n i j e).mp d
    obtain ⟨k,ek⟩ := (diagonals (hc p) (h_correct (hc p) (S p)) (v_correct (hc p) (S p)) i).mp hi
    refine ⟨k,Int.ofNat_inj.mp ?_⟩
    rw [e,←ek,Int.natCast_mul,Int.natCast_pow,show ((64:Nat):Int)=64 by rfl]
    unfold powerPair;omega
  · rintro ⟨k,rfl⟩
    let i := S p+k*C p
    refine ⟨⟨i,i,?_,⟨k,rfl,Nat.le_refl _,Nat.lt_add_of_pos_right (hc p)⟩⟩,i,rfl⟩
    rw [Int.natCast_mul,Int.natCast_pow,show ((64:Nat):Int)=64 by rfl]
    unfold powerPair i;omega

end FixedOctal.Synthesis
