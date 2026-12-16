import XPrefixUniversal
import XAllControls
import XPeriodDifference

/-! A single certificate for exact coding. The finite list of prefix digits,
the split, both affine coefficients, the control outcome and both readout
constants are fixed before *any* language or threshold is quantified. -/
set_option autoImplicit false
namespace FixedOctal.Board
open Octal.Binary.Short.Board Octal.Binary.Short.Board.Literal
open Octal.Binary.Short.Board.Timing Numerical
open StopOctal Standard

structure LiteralEdits (U : List Nat) (s A K t : Nat) (ctrl : Nat→Prop)
    (e : Edits) : Prop where
  slot : e.terminal=A*(t-1)+K
  split : e.split=s
  prefix_length : s≤U.length ∧ U.length<e.terminal
  word : ∀ d,0<d → d≤e.terminal →
    (parseWord (appendDigit U e.terminal)).digit d=(e.rules true true).digit d
  exact_game : game (parseWord (appendDigit U e.terminal))=game (e.rules true true)
  octal : ∀d,(e.rules true true).digit d<8
  pure : (e.rules true true).digit s=4
  unique : ∀ d,allow (e.rules true true) 2 d ↔ d=s
  final_two : (e.rules true true).digit e.terminal=2
  sharp : (∀ n,game (e.rules true true) n≤14) ∧ ∃ n,game (e.rules true true) n=14
  controls : ∀ n,
    (NormalPlay.losing (e.rules true false) [n] ↔ ctrl n) ∧
    (NormalPlay.losing (e.rules false true) [n] ↔ ctrl n) ∧
    (NormalPlay.losing (e.rules false false) [n] ↔ ctrl n)

structure CodedLanguage (c Z J : Nat) (ctrl : Nat→Prop)
    (e : Edits) (f : Bits.Word→Bool) : Prop where
  room : 65*J<Block.Q c ∧ Z<Block.Q c
  length : ∀ b,(Block.block c J b).length=6*c
  distinct : Block.block c J false ≠ Block.block c J true
  canonical : ∀ x,Bits.Valid (Block.encode c Z J x)
  injective : ∀ x y,Block.encode c Z J x=Block.encode c Z J y → x=y
  probe : ∀ x,game (e.rules true true) (Bits.value (Block.encode c Z J x))=
    (if f x then 4 else 0)
  control : ∀ x,ctrl (Bits.value (Block.encode c Z J x))
  exact : ∀ n,NormalPlay.losing (e.rules true true) [n] ↔
    ctrl n ∧ ¬∃ x,f x=true ∧ Bits.canonical n=Block.encode c Z J x
  local_bound : ∀ a N,0<N → ∀ xs:List Nat,xs.Nodup →
    (∀ n∈xs,a≤n ∧ n<a+N ∧
      ¬(NormalPlay.losing (e.rules true true) [n] ↔ ctrl n)) →
    xs.length^(6*c)≤4^(6*c)*N

structure ExactFamily where
  U : List Nat
  A : Nat
  K : Nat
  s : Nat
  Z : Nat
  J : Nat
  positive : 0<K ∧ K<A ∧ 0<s ∧ 0<J
  ctrl : Nat→Prop
  periodic : TailPeriod ctrl
  edits : ∀t:Nat,32≤t → Edits
  all_clocks : ∀ t ht,LiteralEdits U s A K t ctrl (edits t ht)
  universal : ∀ f,E f → ∀ lower,∃ c,lower≤c ∧ ∃ hc:3≤c,
    CodedLanguage c Z J ctrl (edits (Block.threshold c) (Block.threshold_ok hc)) f

theorem at_clock {N : Nat} (C : Circuit.Design N) (o : Fin N)
    (t : Nat) (ht : 32≤t) :
    let w := Compile.widthOf N
    let D := Compile.designPins C o
    let clk := Compile.designClock N t ht
    LiteralEdits (fixedPrefix D) (removal w).toNat (origin w*(layout w).C).toNat
      (intercept w (Compile.designClock N 32 (by decide)).target).toNat
      t (fun n=>raw w n=0) (D.edit clk) := by
  intro w D clk
  have span := origin_span (Compile.widthOf N)
  have scale := (frame (Compile.widthOf N)).scale
  have q := clk.bounds.1
  have len : prefixLen (Compile.widthOf N) < (D.edit clk).terminal := by
    rw [D.slot,prefixLen];omega
  have ub : (D.edit clk).split ≤ prefixLen (Compile.widthOf N) := by
    rw [D.fixed_split,prefixLen];omega
  refine ⟨affine_terminal D clk,D.fixed_split clk,?_,?_,literal_game D clk,
    fun _=>digit_low _ _ _,(D.edit clk).split_digit true,?_,(D.edit clk).terminal_digit true,
    compiled_maximum C o t ht,?_⟩
  · rw [fixedPrefix,digits_length]
    exact ⟨ub,len⟩
  · intro d hd he
    unfold fixedPrefix
    rw [←D.fixed_split clk,←D.fixed_whole clk,←D.fixed_unary clk]
    refine appendix_digit hd he len ub ?_ ?_
    · intro i hi
      rw [D.fixed_whole]
      cases h : Wires.asBit (Whole (Compile.widthOf N)) i
      · rfl
      · have := (whole_range (Compile.widthOf N) ((Wires.bit_iff _ _).mp h)).2.2
        unfold prefixLen at hi
        omega
    · intro i hi
      rw [D.fixed_unary]
      cases h : Wires.asBit D.wires.Unary i
      · rfl
      · have := (D.wires.unary_range ((Wires.bit_iff _ _).mp h)).2.2
        unfold prefixLen at hi
        omega
  · intro d
    rw [Edits.split_iff,D.fixed_split]
    simp [w]
  · intro n
    obtain ⟨p,r,u⟩ := three_controls C o t ht n
    rw [NormalPlay.single,NormalPlay.single,NormalPlay.single]
    exact ⟨iff_of_eq (congrArg (·=0) p),u,iff_of_eq (congrArg (·=0) r)⟩

theorem code_of_selection {Z J c : Nat} {f : Bits.Word→Bool}
    {e : Edits} {O ctrl : Nat→Prop}
    (P : Port e Z J O) (hc : 0<c) (hb : 65*J<Block.Q c) (hz : Z<Block.Q c)
    (h : Port.Selects c O (fun x=>f x=true))
    (off : ∀ n,NormalPlay.losing (e.rules false false) [n] ↔ ctrl n) :
    CodedLanguage c Z J ctrl e f := by
  refine ⟨⟨hb,hz⟩,fun _=>Bits.padded_length ..,?_,Block.canonical_encode P.scale_pos,
    fun _ _ eq=>Block.encode_inj hc P.scale_pos hb eq,?_,?_,?_,?_⟩
  · intro he
    have r : ([false]:Bits.Word)=[true] :=
      Block.blocks_inj hc P.scale_pos hb (by simp [he])
    contradiction
  · intro x
    rw [P.probe hc hb hz h x]
    cases k : f x <;> simp
  · intro x
    apply (off _).mp
    rw [P.control.loss,Block.value_encode hc hb hz]
    exact (P.marked _ (Block.index_pos c x)).2.2
  · intro n
    rw [P.exact_words hc hb hz h,off n]
  · intro a N hp xs hn hs
    apply interval_integer (a:=a) P hc hb hz h hp xs hn
    intro n hm
    rw [off n]
    exact hs n hm

/-- One and the same choice of a literal finite prefix works throughout.
In particular no parser, clock theorem, port hypothesis or parameter
depending on the language occurs to the left of this conclusion. -/
theorem exact_coding : Nonempty ExactFamily := by
  obtain ⟨N,C,o,H⟩ := Dial.all_E
  let w := Compile.widthOf N
  let D := Compile.designPins C o
  let t := (Compile.designClock N 32 (by decide)).target
  let A := (origin w*(layout w).C).toNat
  let K := (intercept w t).toNat
  let s := (removal w).toNat
  let ctrl := fun n=>raw w n=0
  let E := fun t ht=>D.edit (Compile.designClock N t ht)
  have j := (compiledPort C o 32 (by decide)).scale_pos
  refine ⟨⟨fixedPrefix D,A,K,s,outputZ w,outputJ w,?_,ctrl,?_,E,at_clock C o,?_⟩⟩
  · have p : t≠.key .master := (Compile.designClock N 32 (by decide)).proper
    have b := intercept_bounds p
    change 0<intercept w t ∧ intercept w t < origin w*(layout w).C at b
    have sp : 0<s := (E 32 (by decide)).split_pos
    exact ⟨by unfold K;omega,by unfold K A;omega,sp,j⟩
  · obtain ⟨a,⟨B,h⟩,_⟩ := raw_least w
    refine ⟨B,_,a,fun n hn=>?_⟩
    unfold ctrl
    rw [←h n hn]
  · intro f hf lower
    obtain ⟨c,b,hc,h⟩ := H f hf (lower+65*outputJ w+outputZ w)
    have g : 6*c<Block.Q c := Nat.lt_two_pow_self
    refine ⟨c,by omega,hc,?_⟩
    have pin := compiledPort C o (Block.threshold c) (Block.threshold_ok hc)
    apply code_of_selection pin (by omega)
    · change 65*outputJ w<Block.Q c
      omega
    · change outputZ w<Block.Q c
      omega
    · exact h
    · intro n
      exact ((at_clock C o _ (Block.threshold_ok hc)).controls n).2.2

#print axioms exact_coding

end FixedOctal.Board

