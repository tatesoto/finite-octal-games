import UnaryController

/-! Exact literal emission from one moving, terminal unary permission.
This module has no dependency on a physical realization of the prefix. -/

namespace StopOctal.Marked
open Binary WordCode Raw Effective Second.Universal

def tailIndex (M I e : Nat) :=
  ((1+4*16^(2*e))*M-I)*1310720-599487

def portNo (T : Binary.Program) (w : Bits) := rankBits (pairName (T,w))+1

structure Port (G : Nat → Rules) (F : Nat → Nat) (N M I : Nat) : Prop where
  pos : 0<I
  lt : I<M
  width : ∀ e, 0<e → (G e).width=tailIndex M I e
  gap : ∀ e, 0<e → N<tailIndex M I e
  digit : ∀ e, 0<e → ∀ n, (G e).digit n =
    if n=tailIndex M I e then 2 else if n≤N then F n else 0
  bound : ∀ e, 0<e → ∀ n, (G e).digit n<8

def front (F : Nat → Nat) (N : Nat) : OctalWord :=
  List.ofFn fun i : Fin N => ⟨F (i.val+1)%8,Nat.mod_lt _ (by decide)⟩

def literal (G : Nat → Rules) (T : Binary.Program) (w : Bits) :=
  digits (G (portNo T w))

variable {G : Nat → Rules} {F : Nat → Nat} {N M I e : Nat}

theorem front_length (F : Nat → Nat) (N : Nat) : (front F N).length=N := by
  simp [front]

theorem port_pos (T : Binary.Program) (w : Bits) : 0<portNo T w := Nat.succ_pos _

theorem port_inj (T : Binary.Program) {u v : Bits} (h : portNo T u=portNo T v) :
    u=v := by
  have he : pairName (T,u)=pairName (T,v) := rankBits_inj (Nat.succ.inj h)
  exact ((pair_inj _ _ _ _).mp he).2

theorem index_strict {u v : Nat} (hI : I<M) (h : u<v) :
    tailIndex M I u < tailIndex M I v := by
  have hp := Nat.pow_lt_pow_right (by decide : 1<(16:Nat)) (show 2*u<2*v by omega)
  have h1 := Nat.mul_lt_mul_of_pos_right
    (show 1+4*16^(2*u)<1+4*16^(2*v) by omega) (show 0<M by omega)
  have h2 := Nat.mul_le_mul_right M (show 1≤1+4*16^(2*u) by omega)
  rw [Nat.one_mul] at h2
  unfold tailIndex
  omega

namespace Port
variable (p : Port G F N M I)
include p

theorem grammar (he : 0<e) :
    digits (G e) = front F N ++ List.replicate (tailIndex M I e-N-1) 0 ++ [2] := by
  have hg := p.gap e he
  have hw := p.width e he
  let D := tailIndex M I e
  have hl : (front F N ++ List.replicate (D-N-1) 0).length=D-1 := by
    simp only [List.length_append,front_length,List.length_replicate]
    unfold D;omega
  apply List.ext_getElem
  · simp only [List.length_append,List.length_cons,List.length_nil,List.length_replicate,
      front_length,digits,List.length_ofFn]
    omega
  intro i hi hj
  have hi' : i<tailIndex M I e := by simpa [digits,hw] using hi
  by_cases hn : i<N
  · rw [List.getElem_append_left (by rw [hl];unfold D;omega),
        List.getElem_append_left (by rw [front_length];exact hn)]
    unfold digits at hi ⊢
    unfold front
    rw [List.getElem_ofFn,List.getElem_ofFn]
    apply Fin.ext
    change (G e).digit (i+1)%8 = F (i+1)%8
    rw [p.digit e he,ite_eq_right (show i+1≠tailIndex M I e by omega),ite_eq_left (show i+1≤N by omega)]
  · by_cases ht : i+1=tailIndex M I e
    · rw [List.getElem_append_right (by rw [hl];unfold D;omega)]
      unfold digits at hi ⊢
      rw [List.getElem_ofFn]
      rw [List.getElem_singleton]
      apply Fin.ext
      change (G e).digit (i+1)%8 = 2
      rw [p.digit e he,ite_eq_left ht]
    · rw [List.getElem_append_left (by rw [hl];unfold D;omega),
          List.getElem_append_right (by rw [front_length];omega),List.getElem_replicate]
      unfold digits at hi ⊢
      rw [List.getElem_ofFn]
      apply Fin.ext
      change (G e).digit (i+1)%8 = 0
      rw [p.digit e he,ite_eq_right ht,ite_eq_right (show ¬i+1≤N by omega)]

theorem positive_digit (he : 0<e) (n : Nat) (hn : 0<n) :
    (parse (digits (G e))).digit n = (G e).digit n := by
  by_cases h : n≤(G e).width
  · rw [parse_digit _ n hn h,Nat.mod_eq_of_lt (p.bound e he n)]
  · have hw := p.width e he
    have hg := p.gap e he
    have hl : (digits (G e)).length ≤ n-1 := by
      rw [digits,List.length_ofFn];omega
    simp only [parse,ite_eq_right (show n≠0 by omega),List.getElem?_eq_none hl,
      Option.getD_none]
    rw [p.digit e he,ite_eq_right (show n≠tailIndex M I e by omega),
      ite_eq_right (show ¬n≤N by omega)]
    rfl

theorem parse_eq (hz : F 0=0) (he : 0<e) : parse (digits (G e))=G e := by
  have hd : (parse (digits (G e))).digit=(G e).digit := by
    funext n
    cases n with
    | zero =>
      have := p.gap e he
      rw [p.digit e he,ite_eq_right (show 0≠tailIndex M I e by omega),
        ite_eq_left (Nat.zero_le _),hz]
      rfl
    | succ n => exact p.positive_digit he _ (Nat.succ_pos _)
  exact (show ∀ R S : Rules, R.width=S.width → R.digit=S.digit → R=S by
    rintro ⟨a,b⟩ ⟨c,d⟩ h k
    change a=c at h
    change b=d at k
    subst c;subst d;rfl) _ _ (parse_width _) hd

theorem terminal (he : 0<e) :
    (parse (digits (G e))).digit (digits (G e)).length=2 := by
  have hg := p.gap e he
  have hlen : (digits (G e)).length=tailIndex M I e := by
    rw [digits,List.length_ofFn,p.width e he]
  rw [hlen,p.positive_digit he _ (by omega),p.digit e he,ite_eq_left rfl]

theorem exact (he : 0<e) :
    unemit (emit (digits (G e)))=digits (G e) ∧
    (digits (G e)).length=tailIndex M I e ∧
    (parse (digits (G e))).digit (digits (G e)).length=2 ∧
    (∀ n, 0<n → (parse (digits (G e))).digit n = (G e).digit n) ∧
    game (parse (digits (G e)))=game (G e) :=
  ⟨roundtrip _,by rw [digits,List.length_ofFn,p.width e he],
    p.terminal he,p.positive_digit he,parse_game _⟩

theorem injective (T : Binary.Program) {u v : Bits}
    (h : emit (literal G T u) = emit (literal G T v)) : u=v := by
  have hl := congrArg List.length (emit_injective h)
  simp only [literal,digits,List.length_ofFn,p.width _ (port_pos T u),p.width _ (port_pos T v)] at hl
  apply port_inj T
  rcases Nat.lt_trichotomy (portNo T u) (portNo T v) with hu|he|hv
  · exact False.elim (Nat.ne_of_lt (index_strict p.lt hu) hl)
  · exact he
  · exact False.elim (Nat.ne_of_lt (index_strict p.lt hv) hl.symm)

end Port

variable {X : Type} {C : Context X} {u : X → Bits} {b : X → Nat}

theorem port_ready (T : Binary.Program) (hu : Computes C u) :
    Number C (fun x => portNo T (u x)) :=
  ((constant _ (Source.name T)).pair hu).rank.inc

theorem index_ready (M I : Nat) (hb : Number C b) :
    Number C (fun x => tailIndex M I (b x)) := by
  have ht := (numer C 16).pow ((numer C 2).mul hb)
  have hv := (numer C 1).add ((numer C 4).mul ht)
  exact ((((hv.mul (numer C M)).sub (numer C I)).mul (numer C 1310720)).sub (numer C 599487))

theorem repeat_ready (hb : Number C b) :
    Computes C (fun x => emit (List.replicate (b x) 0)) := by
  apply iterate_spec id hb (fun _ n => emit (List.replicate n 0))
    (fun _ t => t ++ triple 0)
  · exact empty C
  · intro n _
    exact (current C id n).append (constant _ _)
  · intro x k
    simp [emit,List.replicate_succ']

namespace Port
variable (p : Port G F N M I)
include p

theorem fixed_prefix (he : 0<e) (n : Nat) (hn : n≤N) (k : Nat) :
    allow (G e) k n ↔ 0<n ∧ (F n).testBit k=true := by
  have hg := p.gap e he
  simp only [allow,p.width e he,show n≤tailIndex M I e by omega,
    p.digit e he,ite_eq_right (show n≠tailIndex M I e by omega),ite_eq_left hn,true_and]

theorem only_tail (he : 0<e) (n : Nat) (hn : N<n) (k : Nat) (hk : k<3) :
    allow (G e) k n ↔ n=tailIndex M I e ∧ k=1 := by
  unfold allow
  rw [p.width e he,p.digit e he,ite_eq_right (show ¬n≤N by omega)]
  have ne : 0<n := by omega
  by_cases ht : n=tailIndex M I e
  · rw [ite_eq_left ht]
    have hk' : k=0 ∨ k=1 ∨ k=2 := by omega
    rcases hk' with rfl|rfl|rfl <;> simp [ht,show 0<tailIndex M I e by omega] <;> decide
  · rw [ite_eq_right ht];simp [ht]

theorem residue (he : 0<e) :
    (G e).width%1310720=711233 ∧ (G e).width%2=1 := by
  have hg := p.gap e he
  rw [p.width e he]
  unfold tailIndex at hg ⊢
  omega

theorem emit_at (hb : Number C b) (he : ∀ x, 0<b x) :
    Computes C (fun x => emit (digits (G (b x)))) := by
  have hz := repeat_ready (((index_ready M I hb).sub (numer _ N)).pred)
  apply (((constant _ (emit (front F N))).append hz).append (constant _ (emit [2]))).eq
  intro x
  rw [p.grammar (he x)]
  simp only [emit,List.flatMap_append]

theorem ready (T : Binary.Program) (hu : Computes C u) :
    Computes C (fun x => emit (literal G T (u x))) :=
  p.emit_at (port_ready T hu) (fun x => port_pos T (u x))

theorem single_name (T : Binary.Program) :
    Computes (inputCtx (id : Bits → Bits)) (fun w => emit (literal G T w)) :=
  p.ready T (input_value id)

theorem reflects {A : Bits → Prop} {V : OctalWord → Prop} (T : Binary.Program)
    (ha : ∀ w, A w ↔ ∃ k, ¬Accepts T (Second.arg w k))
    (hv : ∀ w, V (literal G T w) ↔ ∃ k, ¬Accepts T (Second.arg w k)) :
    (∀ {X : Type} {C : Context X} {u : X → Bits}, Computes C u →
      Computes C (fun x => emit (literal G T (u x)))) ∧
    (∀ {u v : Bits}, emit (literal G T u)=emit (literal G T v) → u=v) ∧
    ∀ w, A w ↔ V (literal G T w) :=
  ⟨fun {_ _ _} hu => p.ready T hu,fun {_ _} h => p.injective T h,
    fun w => (ha w).trans (hv w).symm⟩

theorem hard {A : Bits → Prop} {V : OctalWord → Prop}
    (ha : Second.SigmaTwo A)
    (hv : ∀ (T : Binary.Program) (w : Bits),
      V (literal G T w) ↔ ∃ k, ¬Accepts T (Second.arg w k)) :
    ∃ f : Bits → OctalWord,
      (∀ {X : Type} {C : Context X} {u : X → Bits}, Computes C u →
        Computes C (fun x => emit (f (u x)))) ∧
      (∀ {u v : Bits}, emit (f u)=emit (f v) → u=v) ∧
      ∀ w, A w ↔ V (f w) := by
  obtain ⟨T,hT⟩ := ha
  exact ⟨literal G T,p.reflects T hT (hv T)⟩

end Port
end StopOctal.Marked
