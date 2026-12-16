import XCodecCanonical
import XMassClock

set_option autoImplicit false
namespace FixedOctal.Universal
open StopOctal Effective Assembler Timed Listed
open FixedOctal Cost Decode Bits

abbrev State := Bool × (Nat × (Word × Word))
def repState := prodCode Effective.bit (prodCode Effective.num (prodCode (id : Word → Word) (id : Word → Word)))

def symCons (sym : Nat) (t : Word) := Effective.num sym++false::t
def symTop (blank : Nat) (t : Word) := if t.isEmpty then blank else onesPrefix t
def symPop := tailU
def initRight (name x : Word) :=
  x.foldr (fun b t => symCons (if b then dhigh name else dlow name) t) []

def setup (name x : Word) : State :=
  (false,ds name,[],initRight name x)

def next (name : Word) (s : State) : State :=
  if s.1 then s else
  let q := s.2.1
  let l := s.2.2.1
  let r := s.2.2.2
  let code := select name q (symTop (db name) r)
  if aStop code then (true,q,l,r) else
  let q' := aNext code
  let w := symCons (aWrite code) (symPop r)
  let d := aDir code
  if d=0 then (false,q',symPop l,symCons (symTop (db name) l) w)
  else if d=1 then (false,q',l,w)
  else (false,q',symCons (aWrite code) l,symPop r)

def run (name x : Word) (i : Nat) : State :=
  Effective.recur (setup name x) (fun _ => next name) i

def universal (name x : Word) (n : Nat) :=
  good name && (run name x (n+1)).1

theorem len_state (s : State) :
    (repState s).length=2*s.2.1+2*s.2.2.1.length+s.2.2.2.length+5 := by
  simp only [repState,prodCode,pair_length,Effective.bit,Effective.num,List.length_cons,
    List.length_nil,List.length_replicate,id]
  omega

theorem symTop_le (blank : Nat) (r : Word) : symTop blank r≤max blank r.length := by
  unfold symTop
  split
  · exact Nat.le_max_left _ _
  · exact Nat.le_trans (prefix_length r) (Nat.le_max_right _ _)

theorem symCons_len (n : Nat) (w : Word) : (symCons n w).length=n+w.length+1 := by
  simp [symCons,Effective.num];omega

theorem select_le (name : Word) (i v : Nat) : (select name i v).length≤name.length := by
  apply Nat.le_trans (skip_le _ _)
  exact Nat.le_trans (tailU_length _) (Nat.le_trans (tailU_length _) (Nat.le_trans (tailU_length _) (tailU_length _)))

theorem param_le (name : Word) :
    ds name≤name.length ∧ db name≤name.length ∧ dlow name≤name.length ∧ dhigh name≤name.length := by
  have h₁ := tailU_length name
  have h₂ := tailU_length (tailU name)
  have h₃ := tailU_length (tailU (tailU name))
  have h₄ := tailU_length (tailU (tailU (tailU name)))
  have ht : (dt name).length≤name.length := Nat.le_trans h₄ (Nat.le_trans h₃ (Nat.le_trans h₂ h₁))
  have eh : (itemsEnd name).length≤name.length := Nat.le_trans (skip_le _ _) ht
  exact ⟨Nat.le_trans (prefix_length _) (Nat.le_trans h₂ h₁),
    Nat.le_trans (prefix_length _) (Nat.le_trans h₃ (Nat.le_trans h₂ h₁)),
    Nat.le_trans (prefix_length _) eh,
    Nat.le_trans (prefix_length _) (Nat.le_trans (tailU_length _) eh)⟩

theorem initRight_le (name x : Word) : (initRight name x).length≤(name.length+1)*x.length := by
  induction x with
  | nil => simp [initRight]
  | cons b x ih =>
    unfold initRight at *
    rw [List.foldr_cons,symCons_len]
    have p := (param_le name).2.2
    have q : (if b then dhigh name else dlow name) ≤ name.length := by
      cases b
      · exact p.1
      · exact p.2
    simp only [List.length_cons,Nat.mul_succ]
    omega

/-- Every parsed tape cell has unary length at most the description
length. The invariant is instead stated for arbitrary malformed words
using "largest unary entry", so the program is bounded on *all* words. -/
def ShortCells (L : Nat) : Word → Prop
  | [] => True
  | b::w =>
      (onesPrefix (b::w)≤L) ∧
      ShortCells L (symPop (b::w))
termination_by w => w.length
decreasing_by
  simp [symPop,tailU,List.length_drop]
  omega

theorem short_cons {N L : Nat} (h : N≤L) {w : Word} (hw : ShortCells L w) :
    ShortCells L (symCons N w) := by
  have g (k : Nat) : onesPrefix (symCons k w)=k ∧ symPop (symCons k w)=w := by
    have e : symCons k w=StopOctal.Binary.unary.encode k++w := by
      change List.replicate k true++false::w=(List.replicate k true++[false])++w
      simp [List.append_assoc]
    rw [e]
    exact ⟨prefix_enc _ _,tail_enc _ _⟩
  have hne : symCons N w ≠ [] := by
    intro he
    have l := symCons_len N w
    rw [he] at l
    simp at l
  cases e : symCons N w with
  | nil => contradiction
  | cons b t =>
    rw [ShortCells]
    have z := g N
    rw [e] at z
    rw [z.1,z.2]
    exact ⟨h,hw⟩

theorem short_pop {L : Nat} {w : Word} (h : ShortCells L w) : ShortCells L (symPop w) := by
  cases w
  · trivial
  · exact (ShortCells.eq_2 .. ▸ h).2

theorem short_top {L D : Nat} {w : Word} (h : ShortCells L w) (e : D≤L) : symTop D w≤L := by
  cases w with
  | nil => exact e
  | cons b w =>
    exact (ShortCells.eq_2 .. ▸ h).1

theorem short_init (name x : Word) : ShortCells name.length (initRight name x) := by
  induction x with
  | nil => simp [initRight,ShortCells]
  | cons b x ih =>
    have p := (param_le name).2.2
    have q : (if b then dhigh name else dlow name)≤name.length := by
      cases b
      · exact p.1
      · exact p.2
    exact short_cons q ih

theorem nxt_bounds (name : Word) (s : State)
    (hr : ShortCells name.length s.2.2.2) (hl : ShortCells name.length s.2.2.1)
    (hs : s.2.1≤name.length) :
    let s' := next name s
    ShortCells name.length s'.2.2.1 ∧ ShortCells name.length s'.2.2.2 ∧ s'.2.1≤name.length ∧
      s'.2.2.1.length+s'.2.2.2.length≤s.2.2.1.length+s.2.2.2.length+2*(name.length+1) := by
  let c := select name s.2.1 (symTop (db name) s.2.2.2)
  have hsel : c.length≤name.length := select_le _ _ _
  have ha : (firstArgument c).length≤c.length := by cases c <;> simp [firstArgument]
  have u : aNext c≤name.length :=
    Nat.le_trans (prefix_length _) (Nat.le_trans ha hsel)
  have v : aWrite c≤name.length :=
    Nat.le_trans (prefix_length _) (Nat.le_trans (tailU_length _) (Nat.le_trans ha hsel))
  have hD := (param_le name).2.1
  have bw := short_cons v (short_pop hr)
  have lr := tailU_length s.2.2.2
  have ll := tailU_length s.2.2.1
  have ta := short_top hl hD
  change let s' : State := if s.1 then s else if aStop c then (true,s.2.1,s.2.2.1,s.2.2.2) else
    if aDir c=0 then (false,aNext c,symPop s.2.2.1,symCons (symTop (db name) s.2.2.1) (symCons (aWrite c) (symPop s.2.2.2)))
    else if aDir c=1 then (false,aNext c,s.2.2.1,symCons (aWrite c) (symPop s.2.2.2))
    else (false,aNext c,symCons (aWrite c) s.2.2.1,symPop s.2.2.2)
    ; ShortCells name.length s'.2.2.1 ∧ ShortCells name.length s'.2.2.2 ∧
    s'.2.1≤name.length ∧ s'.2.2.1.length+s'.2.2.2.length≤s.2.2.1.length+s.2.2.2.length+2*(name.length+1)
  by_cases H : s.1=true
  · simp only [H,ite_true]; exact ⟨hl,hr,hs,by omega⟩
  simp only [H,ite_false,Bool.false_eq_true]
  by_cases H' : aStop c=true
  · simp only [H',ite_true]; exact ⟨hl,hr,hs,by simp⟩
  simp only [H',ite_false,Bool.false_eq_true]
  by_cases Hd : aDir c=0
  · simp only [Hd,ite_true]
    refine ⟨short_pop hl,short_cons ta bw,u,?_⟩
    simp only [symCons_len,symPop]
    omega
  simp only [Hd,ite_false]
  by_cases He : aDir c=1
  · simp only [He,ite_true]
    refine ⟨hl,bw,u,?_⟩
    simp only [symCons_len,symPop]
    omega
  · simp only [He,ite_false]
    refine ⟨short_cons v hl,short_pop hr,u,?_⟩
    simp only [symCons_len,symPop]
    omega

theorem run_bounds (name x : Word) (n : Nat) :
    let s := run name x n
    ShortCells name.length s.2.2.1 ∧ ShortCells name.length s.2.2.2 ∧ s.2.1≤name.length ∧
      s.2.2.1.length+s.2.2.2.length≤(name.length+1)*x.length+2*(name.length+1)*n := by
  induction n with
  | zero =>
    exact ⟨by simp [run,Effective.recur,setup,ShortCells],short_init name x,(param_le name).1,by simpa [run,Effective.recur,setup] using initRight_le name x⟩
  | succ n ih =>
    obtain ⟨l,r,q,e⟩ := ih
    obtain ⟨l',r',q',e'⟩ := nxt_bounds name (run name x n) r l q
    change _ ∧ _ ∧ _ ∧ _
    have z : run name x (n+1)=next name (run name x n) := rfl
    simp only [z]
    refine ⟨l',r',q',Nat.le_trans e' ?_⟩
    have he : 2*(name.length+1)*(n+1)=2*(name.length+1)*n+2*(name.length+1) :=
      Nat.mul_succ _ _
    rw [he]
    omega

variable {X : Type} {C : Context X} {s : X → Nat} {name w : X → Word} {n p : X → Nat}

theorem symCons_poly (h : PolyN C s p) (g : Poly C s w) :
    Poly C s (fun x => symCons (p x) (w x)) := h.append (g.cons false)

theorem symTop_poly (hc : Local C) (h : PolyN C s p) (g : Poly C s w) :
    PolyN C s (fun x => symTop (p x) (w x)) :=
  ((g.wordLen hc).pos.ite g.onesPrefix h).eq (fun x => by
    change (if decide (0<(w x).length) then Effective.num (onesPrefix (w x)) else Effective.num (p x))
      = Effective.num (symTop (p x) (w x))
    cases e : w x <;> simp [symTop])

theorem initRight_poly (hc : Local C) (h : Poly C s name) (x : Poly C s w) :
    Poly C s (fun x => initRight (name x) (w x)) := by
  let f := fun (x : X) (r : Word) (b : Bool) => symCons (if b then dhigh (name x) else dlow (name x)) r
  have body (b : Bool) : Poly (C.extend (id : Word → Word) C.size) (wt s id)
      (fun y => f y.1 y.2 b) := by
    have n := (h.lift (id : Word→Word) C.size).scale (scale_in s id)
    cases b
    · exact symCons_poly (dlow_poly (hc.extends _ _) n) (Poly.current (C:=C) s id C.size)
    · exact symCons_poly (dhigh_poly (hc.extends _ _) n) (Poly.current (C:=C) s id C.size)
  have ih (x : X) (v : Word) : v.reverse.foldl (f x) []=initRight (name x) v := by
    induction v with
    | nil => rfl
    | cons b v ih => simp [List.reverse_cons,List.foldl_append,ih,initRight,f]
  have len (x : X) (r : Word) :
      (r.foldl (f x) []).length≤((name x).length+1)*r.length := by
    rw [← List.reverse_reverse r,ih,List.length_reverse]
    exact initRight_le _ _
  let L (u : X) := ((name u).length+1)*(w u).length
  have g : Growth s L := (h.1.addC 1).mul x.1
  have P := Poly.fold (repr:=id) (step:=f) (init:=fun _ => []) hc x.reverse
    (Poly.constant C s []) body L g (by
      intro x a v e
      have g := congrArg List.length e
      have j : a.length≤(w x).length := by
        simp only [List.length_reverse,List.length_append] at g
        omega
      exact Nat.le_trans (len x a) (Nat.mul_le_mul_left _ j))
  exact P.eq (fun x => ih x (w x))

theorem setup_poly (hc : Local C) (h : Poly C s name) (x : Poly C s w) :
    Poly C s (fun x => repState (setup (name x) (w x))) :=
  (Poly.flag C s false).pair ((tailU_poly (tailU_poly h)).onesPrefix.pair
    ((Poly.constant C s []).pair (initRight_poly hc h x)))

theorem next_poly (hc : Local C) (h : Poly C s name)
    {v : X → State} (st : Poly C s (fun x => repState (v x))) :
    Poly C s (fun x => repState (next (name x) (v x))) := by
  have halt : PolyB C s (fun x => (v x).1) := st.left
  have stt : PolyN C s (fun x => (v x).2.1) := st.right.left
  have l : Poly C s (fun x => (v x).2.2.1) := st.right.right.left
  have r : Poly C s (fun x => (v x).2.2.2) := st.right.right.right
  have blank := (tailU_poly (tailU_poly (tailU_poly h))).onesPrefix
  have k := select_poly hc h stt (symTop_poly hc blank r)
  have a := Decode.next_poly k
  have d := direction_poly k
  have sw := write_poly k
  have ell := tailU_poly l
  have rho := tailU_poly r
  have W := symCons_poly sw rho
  have z := Poly.flag C s false
  have left := z.pair (a.pair (ell.pair (symCons_poly (symTop_poly hc blank l) W)))
  have stay := z.pair (a.pair (l.pair W))
  have right := z.pair (a.pair ((symCons_poly sw l).pair rho))
  have halts := (Poly.flag C s true).pair (stt.pair (l.pair r))
  apply (halt.ite st ((aStop_poly k).ite halts ((d.equals (Poly.numeral C s 0)).ite left
    ((d.equals (Poly.numeral C s 1)).ite stay right)))).eq
  intro x
  unfold next
  simp only [db,decide_eq_true_eq]
  by_cases h₀ : (v x).1=true
  · simp only [h₀,ite_true]
  · simp only [h₀]
    let k₀ := select (name x) (v x).2.1 (symTop (onesPrefix (tailU (tailU (tailU (name x))))) (v x).2.2.2)
    by_cases h₁ : aStop k₀=true
    · simp only [k₀] at h₁
      simp only [h₁,ite_true]
      rfl
    · simp only [k₀] at h₁
      simp only [h₁]
      by_cases h₂ : aDir k₀=0
      · simp only [k₀] at h₂
        simp only [h₂,ite_true]
        rfl
      · simp only [k₀] at h₂
        simp only [h₂,ite_false]
        by_cases h₃ : aDir k₀=1
        · simp only [k₀] at h₃
          simp only [h₃,ite_true]
          rfl
        · simp only [k₀] at h₃
          simp only [h₃,ite_false]
          rfl

theorem universal_poly : SimulatorPoly universal := by
  intro X C s name x n hc hn hx hh
  have num1 := hh.plus (Poly.numeral C s 1)
  have base := setup_poly hc hn hx
  have name' := (hn.lift repState C.size).scale (scale_in s repState)
  have body := next_poly (hc.extends repState C.size) name'
    (Poly.current (C:=C) s repState C.size)
  let L := fun u : X => 2*(name u).length+2*(((name u).length+1)*(x u).length)
    +4*(((name u).length+1)*(n u+1))+5
  have t0 := (hn.1.mulC 2).add (((hn.1.addC 1).mul hx.1).mulC 2)
  have t1 := t0.add (((hn.1.addC 1).mul (hh.as_num.addC 1)).mulC 4)
  have g : Growth s L := t1.addC 5
  have ck (u : X) (i : Nat) (hi : i≤n u+1) :
      (repState (run (name u) (x u) i)).length≤L u := by
    have e := run_bounds (name u) (x u) i
    have h := Nat.mul_le_mul_left (2*((name u).length+1)) hi
    rcases e with ⟨_,_,g,e⟩
    rw [len_state]
    dsimp only [L]
    grind only
  have t := Poly.iterate hc num1 base body L g ck
  exact (good_poly hc hn).and t.left

theorem E_universal (b : Nat) : Standard.E (Mass.lang universal b) :=
  mass_E universal universal_poly b

end FixedOctal.Universal

