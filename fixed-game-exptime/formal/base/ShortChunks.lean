import ShortPowers
import ShortPacked

/-! Packed words and strict sumset recurrences. -/
namespace FixedOctal.Synthesis
open Pack
variable {P : Type} {τ : P→Nat} {Γ : List (Lang P)} {F : Lang P}

def extra (d : Nat) (F : Lang P) : Lang P :=
  fun p n => F p n ∨ plus (chunks d) F p n

theorem extra_ready {d : Nat} (h : chunks d ∈ Γ ∨ Ready τ Γ (chunks d))
    (f : Ready τ Γ F) : Ready τ Γ (extra d F) :=
  f.or (Ready.add h (.inr f))

theorem extra_iff (d : Nat) (F : Lang P) (p : P) {n : Nat} (hn : 0<n) :
    extra d F p n ↔ ∃ x : Int, Binary x ∧ ∃ v : Nat, 0<v ∧ F p v ∧ (n:Int)=(d:Int)*x+v := by
  constructor
  · rintro (h|⟨u,v,_,hv,e,⟨j,hj⟩,g⟩)
    · exact ⟨0,.empty,n,hn,h,by simp⟩
    · exact ⟨_,⟨j,rfl⟩,v,hv,g,by omega⟩
  · rintro ⟨x,⟨j,rfl⟩,v,hv,g,e⟩
    have hh := Int.mul_nonneg (Int.natCast_nonneg d) (spread_nonnegative j)
    by_cases q : (d:Int)*spread j=0
    · rw [show n=v by omega]
      exact .inl g
    · exact .inr ⟨n-v,v,by omega,hv,by omega,⟨j,by omega⟩,g⟩

theorem extra_power {d t : Nat} (hd : 0<d) (ht : 0<t) (p:P) {n : Nat} (hn : 0<n) :
    extra d (power (fun _=>d*t)) p n ↔ ∃x : Int, Hit t x ∧ (n:Int)=(d:Int)*x := by
  rw [extra_iff _ _ _ hn]
  have fac (z : Int) (k : Nat) :
      (d:Int)*(z+t*64^k)=(d:Int)*z+((d*t*64^k:Nat):Int) := by
    rw [Int.mul_add,Int.natCast_mul,Int.natCast_mul,Int.natCast_pow,Int.mul_assoc]
    rfl
  constructor
  · rintro ⟨z,hz,v,_,⟨k,e⟩,eq⟩
    exact ⟨z+t*64^k,⟨z,hz,k,rfl⟩,by rw [fac,←e];exact eq⟩
  · rintro ⟨x,⟨z,hz,k,rfl⟩,eq⟩
    exact ⟨z,hz,d*t*64^k,Nat.mul_pos (Nat.mul_pos hd ht) (Nat.pow_pos (by decide)),⟨k,rfl⟩,
      eq.trans (fac z k)⟩

theorem chunks_iff (d : Nat) (p : P) (n : Nat) :
    chunks d p n ↔ ∃x:Int,Binary x ∧ (n:Int)=(d:Int)*x := by
  constructor
  · rintro ⟨j,h⟩
    exact ⟨_,⟨j,rfl⟩,h⟩
  · rintro ⟨x,⟨j,rfl⟩,e⟩
    exact ⟨j,e⟩

theorem scaled_pos {n d : Nat} {x:Int} (hn : 0<n) (e : (n:Int)=(d:Int)*x) : 0<x := by
  by_cases hp : 0<x
  · exact hp
  have z := Int.mul_le_mul_of_nonneg_left (show x≤0 by omega) (Int.natCast_nonneg d)
  rw [Int.mul_zero] at z
  omega

theorem scaled_unique {n d : Nat} {x y:Int} (hd : 0<d)
    (e : (n:Int)=(d:Int)*x) (f : (n:Int)=(d:Int)*y) : x=y := by
  exact Int.eq_of_mul_eq_mul_left (by omega : (d:Int)≠0) (e.symm.trans f)

theorem chunks_built (τ:P→Nat) (d : Nat) (h : 0<d) : Built τ (chunks d) := by
  apply loop
  have s : chunks d ∈ ([chunks d] : List (Lang P)) := by simp
  have f (t : Nat) (ht : 0<t) :=
    extra_ready (Or.inl s) (Built.lift (const_power τ (d*t) (Nat.mul_pos h ht)))
  apply ((f 1 (by decide)).diff (f 2 (by decide))).congr
  intro p n hn
  rw [extra_power h (by decide : 0<1) p hn,extra_power h (by decide : 0<2) p hn,chunks_iff]
  constructor
  · rintro ⟨⟨x,h1,e⟩,h2⟩
    exact ⟨x,(binary_iff (scaled_pos hn e)).mpr ⟨h1,fun u=>h2 ⟨x,u,e⟩⟩,e⟩
  · rintro ⟨x,hx,e⟩
    refine ⟨⟨x,hx.hit_one (scaled_pos hn e),e⟩,?_⟩
    rintro ⟨y,hy,f⟩
    obtain rfl := scaled_unique h e f
    exact hx.not_two hy

end FixedOctal.Synthesis
