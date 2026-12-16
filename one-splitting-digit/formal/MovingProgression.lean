import MovingUpper

/-! Literal finite words and the two affine maps: program/input pairing,
then moving the sole split along the common progression. -/
namespace Moving
open StopOctal WordCode Binary Effective
open StopOctal.Second.Universal (unrank rank_unrank unrank_rank)

def Affine (f : Nat → Nat) :=
  ∃ b k, 0<k ∧ ∀ n, f n=b+k*n

namespace Affine
variable {f g : Nat → Nat}

theorem compose (hf : Affine f) (hg : Affine g) : Affine (fun x => f (g x)) := by
  obtain ⟨a,k,hk,h⟩ := hf
  obtain ⟨b,m,hm,u⟩ := hg
  exact ⟨a+k*b,k*m,Nat.mul_pos hk hm,fun n => by
    dsimp only; rw [h,u,Nat.mul_add,Nat.mul_assoc,Nat.add_assoc]⟩

theorem inc (h : Affine f) {i j : Nat} (hij : i<j) : f i<f j := by
  obtain ⟨b,k,hk,e⟩ := h
  rw [e i,e j]
  exact Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left hij hk) _

theorem inj (h : Affine f) {i j : Nat} (e : f i=f j) : i=j := by
  rcases Nat.lt_trichotomy i j with hi|he|hj
  · exact False.elim (Nat.ne_of_lt (h.inc hi) e)
  · exact he
  · exact False.elim (Nat.ne_of_lt (h.inc hj) e.symm)

theorem ready (h : Affine f) {X : Type} {C : Context X} {n : X → Nat}
    (hn : Number C n) : Number C (fun x => f (n x)) := by
  obtain ⟨b,k,_,e⟩ := h
  exact ((numer C b).add ((numer C k).mul hn)).eq (fun x => congrArg num (e _).symm)

/-- Describing a positive-slope affine subsequence by physical positions or
by indices makes no difference, provided every position belongs to the line. -/
theorem factors (hf : Affine f) (hg : Affine g) (he : ∀ x, ∃ e, f x=g e) :
    ∃ k, Affine k ∧ ∀ x, f x=g (k x) := by
  obtain ⟨b,m,hm,h⟩ := hf
  obtain ⟨a,q,hq,u⟩ := hg
  obtain ⟨i,hi⟩ := he 0
  obtain ⟨j,hj⟩ := he 1
  rw [h,u,Nat.mul_zero,Nat.add_zero] at hi
  rw [h,u,Nat.mul_one] at hj
  have hij : i<j := by
    apply Nat.lt_of_not_ge
    intro e
    have := Nat.mul_le_mul_left q e
    omega
  have hqj : q*(j-i)=m := by rw [Nat.mul_sub];omega
  refine ⟨fun x => i+(j-i)*x,⟨i,j-i,by omega,fun _ => rfl⟩,fun x => ?_⟩
  dsimp only; rw [h,u,Nat.mul_add,←Nat.mul_assoc,hqj,hi,Nat.add_assoc]
end Affine

def code (a x : Nat) := 2^a*(2*x+1)-1

theorem code_affine (a : Nat) : Affine (code a) := by
  have hp := Nat.pow_pos (n:=a) (by decide : 0<(2:Nat))
  refine ⟨2^a-1,2^a*2,Nat.mul_pos hp (by decide),fun n => ?_⟩
  rw [code,Nat.mul_add,Nat.mul_one,←Nat.mul_assoc]
  omega

theorem code_decode (a x : Nat) : code a x+1=2^a*(2*x+1) :=
  Nat.sub_add_cancel (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.succ_pos _))

theorem code_unique {a b x y : Nat} (h : code a x=code b y) : a=b ∧ x=y := by
  have le {i j u v : Nat} (e : code i u=code j v) : i≤j := by
    apply Nat.le_of_not_lt
    intro lt
    obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le (show j+1≤i by omega)
    have e0 := (code_decode i u).symm.trans ((congrArg (·+1) e).trans (code_decode j v))
    rw [hd,Nat.pow_add,Nat.pow_succ,Nat.mul_assoc,Nat.mul_assoc] at e0
    have := Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide : 0<(2:Nat))) e0
    omega
  have e := Nat.le_antisymm (le h) (le h.symm)
  subst b
  exact ⟨rfl,(code_affine a).inj h⟩

namespace Parameters
theorem scale (a : Parameters) : Affine a.F := by
  refine ⟨8*a.M*a.beta,8*a.M,Nat.mul_pos (by decide) a.multiplier,fun x => ?_⟩
  rw [F,Nat.mul_add,Nat.add_comm]

theorem cutoff (a : Parameters) : Affine a.T := by
  let l := 50*(8*a.M)
  have hl : 19<l := by unfold l;have := a.multiplier;omega
  refine ⟨a.Z+(l*a.beta)*a.C,a.C*(l-19),Nat.mul_pos a.pos (by omega),fun x => ?_⟩
  have e : a.W x = l*a.beta+l*x := by
    unfold W F l
    rw [←Nat.mul_assoc,Nat.mul_add,Nat.add_comm]
  have ha : 19*x≤l*x := Nat.mul_le_mul_right _ (Nat.le_of_lt hl)
  have he : l*a.beta+l*x-19*x=l*a.beta+(l-19)*x := by rw [Nat.sub_mul];omega
  unfold T addr
  rw [e,he,Nat.add_mul,Nat.mul_assoc a.C,Nat.mul_comm a.C,Nat.add_assoc]

theorem position (a : Parameters) : Affine a.r := by
  exact ⟨a.d,a.C,a.pos,fun x => by rw [r,Nat.mul_comm]⟩
end Parameters

def slot (U : OctalWord) (r : Nat) (b : Fin 8) :=
  U ++ List.replicate (r-U.length-1) 0 ++ [b]
def Clean (U : OctalWord) := ∀ d ∈ U, d.val < 4

theorem slot_width {U : OctalWord} {r : Nat} (hr : U.length<r) (b : Fin 8) :
    (slot U r b).length=r := by
  simp only [slot,List.length_append,List.length_replicate,List.length_cons,List.length_nil]
  omega

theorem zeroes {X : Type} {C : Context X} {b : X → Nat} (hb : Number C b) :
    Computes C (fun x => Raw.emit (List.replicate (b x) 0)) := by
  apply iterate_spec id hb (fun _ n => Raw.emit (List.replicate n 0))
    (fun _ t => t ++ Raw.triple 0)
  · exact empty C
  · intro n _
    exact (current C id n).append (constant _ _)
  · intro x k
    simp [Raw.emit,List.replicate_succ']

theorem slot_ready (U : OctalWord) {r : Nat → Nat} (h : Affine r) (b : Fin 8) :
    Emits (fun w => slot U (r (rankBits w)) b) := by
  have hn := h.ready (input_value (id : Bits → Bits)).rank
  have hz := zeroes (hn.sub (numer _ U.length)).pred
  apply (((constant _ (Raw.emit U)).append hz).append (constant _ (Raw.emit [b]))).eq
  intro x
  simp only [slot,Raw.emit,id,List.flatMap_append]

theorem sole_split {U : OctalWord} {r : Nat} {b : Fin 8}
    (hc : Clean U) (hr : U.length<r) (hb : 4≤b.val) (d : Nat) :
    allow (parse (slot U r b)) 2 d ↔ d=r := by
  let t := U ++ List.replicate (r-U.length-1) 0
  have ht : t.length+1=r := by
    simp only [t,List.length_append,List.length_replicate];omega
  have hi : Clean t := by
    intro i he
    rcases List.mem_append.mp he with he|he
    · exact hc i he
    · obtain ⟨_,e⟩ := List.mem_replicate.mp he
      subst i; decide
  have low : ∀ i : Fin 8, i.val<4 → ¬i.val.testBit 2=true := by decide
  have high : ∀ i : Fin 8, 4≤i.val → i.val.testBit 2=true := by decide
  have sz : (parse (slot U r b)).width=r := slot_width hr _
  have last : (parse (slot U r b)).digit r=b.val := by
    change (if r=0 then 0 else (((t++[b])[r-1]?).getD 0).val) = _
    rw [ite_eq_right (show r≠0 by omega),show r-1=t.length by omega,
      List.getElem?_append_right (Nat.le_refl _),Nat.sub_self]
    rfl
  constructor
  · rintro ⟨hd,hu,he⟩
    rw [sz] at hu
    by_cases e : d=r
    · exact e
    have hl : d-1<t.length := by omega
    change (if d=0 then 0 else (((t++[b])[d-1]?).getD 0).val).testBit 2=true at he
    rw [ite_eq_right (show d≠0 by omega),List.getElem?_append_left hl,
      List.getElem?_eq_getElem hl,Option.getD_some] at he
    exact False.elim (low _ (hi _ (List.getElem_mem hl)) he)
  · rintro rfl
    exact ⟨by omega,by omega,by rw [last];exact high _ hb⟩

structure Line where
  a : Parameters
  U : OctalWord
  clean : Clean U
  s : Nat → Nat
  progression : Affine s
  beyond : ∀ i, U.length < a.r (s i)
  reference : Nat → Prop

namespace Line

def pos (L : Line) (i : Nat) := L.a.r (L.s i)
def word (L : Line) (e : Nat) (b : Fin 8 := 4) := slot L.U (L.pos e) b
def G (L : Line) (e : Nat) := game (parse (L.word e 4))
def family (L : Line) (f : Nat → Nat) : Family := fun w => L.word (f (rankBits w)) 4

theorem affine (L : Line) : Affine L.pos := L.a.position.compose L.progression
theorem emit (L : Line) {f : Nat → Nat} (hf : Affine f) : Emits (L.family f) :=
  slot_ready L.U (L.affine.compose hf) 4

theorem split (L : Line) (i : Nat) {b : Fin 8} (hb : 4≤b.val) (d : Nat) :
    allow (parse (L.word i b)) 2 d ↔ d=L.pos i := sole_split L.clean (L.beyond i) hb d

theorem physical (L : Line) (a : Nat) :
    Affine (fun x => L.pos (code a x)) ∧
    Affine (fun x => L.a.F (L.s (code a x))) ∧
    Affine (fun x => L.a.T (L.s (code a x))) :=
  ⟨L.affine.compose (code_affine a),L.a.scale.compose (L.progression.compose (code_affine a)),
    L.a.cutoff.compose (L.progression.compose (code_affine a))⟩

end Line
end Moving
