import ShortDirect

/-! Injectivity of the numerical encoding of labelled wires. In particular
an absent clock line cannot be re-introduced by a gate with another role,
even when their permitted delay intervals overlap. -/
namespace FixedOctal.Board
open Octal.Binary.Short Octal.Binary.Short.Board Octal.Binary.Short.Board.Literal
open Octal.Binary.Short.Board.Timing Octal.Binary.Short.Board.Timing.Numerical
open Direct
variable {w : Nat}

theorem lane_inj (k : Kind) {s t : Port w} (e : lane w k s=lane w k t) : s=t := by
  cases s <;> cases t <;> simp_all [lane]

theorem join_inj {s t : Port w} {j l : A w} (p : isPrimary w s=true)
    (q : isPrimary w t=true) (e : joinSite w s j=joinSite w t l) :
    s=t ∧ j=l := by
  cases s <;> cases t
  case key.key k l => cases k <;> cases l <;> simp_all [joinSite,sumSite,isPrimary,mode,principal,fromPrim]
  case key.prim k i => cases k <;> simp_all [joinSite,sumSite,isPrimary,mode,principal,fromPrim]
  case prim.key i k => cases k <;> simp_all [joinSite,sumSite,isPrimary,mode,principal,fromPrim]
  all_goals simp_all [joinSite,sumSite,isPrimary,mode,principal,fromPrim]

inductive Cable (w : Nat) where
  | take (s t : Port w)
  | fire (s t : Port w) (u : Nat)
  | add (s : Port w) (j : A w) (t : Port w)
  | master
  | twin (t : Port w)

namespace Cable

def src : Cable w → Site w
  | .take s _ => lane w .U s
  | .fire s _ _ => lane w .T s
  | .add s j _ => joinSite w s j
  | .master => lane w .U (.key .master)
  | .twin _ => lane w .T (.key .master)

def dst : Cable w → Site w
  | .take _ t => lane w .X t
  | .fire _ t _ | .add _ _ t | .twin t => lane w .Y t
  | .master => lane w .X (.key .master)

def delta : Cable w → Int
  | .take _ _ => 0
  | .fire _ _ n => base w n
  | .add _ _ _ => origin w*(layout w).C
  | .master => -(layout w).C+2*(layout w).R
  | .twin _ => -2*(layout w).R

def length : Cable w → Int
  | .take s t => takeWire w s t
  | .fire s t u => fireWire w s t u
  | .add s j t => addWire w s j t
  | .master => masterWire w
  | .twin t => twinWire w t

def valid : Cable w → Prop
  | .take s t => ordinary w s=true ∧ t≠.key .master
  | .fire s t _ | .add s _ t => isPrimary w s=true ∧ t≠.key .master
  | .master => True
  | .twin t => t≠.key .master

theorem link {c : Cable w} (h : c.valid) : Link w c.src c.dst c.delta := by
  cases c with
  | take s t => exact .take s t h.1 h.2
  | fire s t u => exact .fire s t u h.1 h.2
  | add s j t => exact .add s j t h.1 h.2
  | master => exact .master
  | twin t => exact .twin t h

theorem expression (c : Cable w) :
    c.length=addr w c.dst + c.delta - addr w c.src := by
  cases c with
  | take s t => simp [length,src,dst,delta,takeWire]
  | fire s t u | add s j t => rfl
  | master => simp only [length,src,dst,delta,masterWire,takeWire];omega
  | twin t => simp only [length,src,dst,delta,twinWire,Int.neg_mul];omega

theorem recover {c d : Cable w} (hc : c.valid) (hd : d.valid) (e : c.length=d.length) :
    c.src=d.src ∧ c.dst=d.dst ∧ c.delta=d.delta := by
  obtain ⟨a,b,v,i,hi⟩ := (link hc).data
  obtain ⟨a',b',_,j,hj⟩ := (link hd).data
  rw [expression c,expression d] at e
  obtain ⟨s,t⟩ := exact_wire w _ _ _ _ a b a' b' v (same_col w (k:=i) (j:=j) (by omega))
  rw [s,t] at e
  exact ⟨s,t,by omega⟩

private theorem bpos (w n : Nat) : 0≤base w n :=
  Int.mul_nonneg (by omega) (Int.le_of_lt (frame w).scale.2.1)

private theorem binj {m n : Nat} (e : base w m=base w n) : m=n := by
  have h := congrArg (kIndex w) e
  rwa [bidx,bidx] at h

private def typeOf : Cable w → Nat
  | .take _ _ => 0 | .fire _ _ _ => 1 | .add _ _ _ => 2
  | .master => 3 | .twin _ => 4

private def identify (x : Site w) (k : Int) : Nat :=
  match x.tag with
  | .lane .U _ => if k<0 then 3 else 0
  | .lane .T _ => if k<0 then 4 else 1
  | _ => 2

private theorem faithful (c : Cable w) : identify c.src c.delta=c.typeOf := by
  have p := width w
  have b := (frame w).scale
  cases c with
  | take s t => simp [src,delta,identify,lane_tag,typeOf]
  | fire s t u =>
    simp [src,delta,identify,lane_tag,typeOf,Int.not_lt.mpr (bpos w u)]
  | add s j t => rfl
  | master =>
    simp [src,delta,identify,lane_tag,typeOf,show -(layout w).C+2*(layout w).R<0 by omega]
  | twin t =>
    simp [src,delta,identify,lane_tag,typeOf,show -2*(layout w).R<0 by omega]

theorem inject {c d : Cable w} (hc : c.valid) (hd : d.valid) (e : c.length=d.length) :
    c=d := by
  obtain ⟨s,t,u⟩ := recover hc hd e
  have q : c.typeOf=d.typeOf := by rw [← faithful c,← faithful d,s,u]
  cases c <;> cases d <;> simp only [typeOf] at q
  all_goals try cases q
  all_goals try rfl
  all_goals simp only [src,dst,delta,valid] at s t u hc hd
  case take.take => rw [lane_inj _ s,lane_inj _ t]
  case fire.fire => rw [lane_inj _ s,lane_inj _ t,binj u]
  case add.add =>
    have h := join_inj hc.1 hd.1 s
    rw [h.1,h.2,lane_inj _ t]
  case twin.twin => rw [lane_inj _ t]

end Cable

/-- A topologically routed table of optional inputs. The two always-present
kinds of clock line are added automatically. No assumptions about the
truth values of any NOR or sum are used in recovering these wires. -/
structure CircuitPins (w : Nat) where
  take : Port w → Port w → Prop
  fire : Port w → Port w → Nat → Prop
  add : Port w → A w → Port w → Prop
  take_ok : ∀ s t, take s t → ordinary w s=true ∧ t≠.key .master ∧ index w s≤index w t
  fire_ok : ∀ s t u, fire s t u → isPrimary w s=true ∧ t≠.key .master ∧
    (s=.key .master ∨ index w s<index w t) ∧ (u:Int)≤origin w
  add_ok : ∀ s j t, add s j t → isPrimary w s=true ∧ t≠.key .master

namespace CircuitPins
variable (D : CircuitPins w)

def has : Cable w → Prop
  | .master => True
  | .twin t => t≠.key .master
  | .take s t => D.take s t
  | .fire s t n => D.fire s t n
  | .add s j t => D.add s j t

theorem checks {c : Cable w} (h : D.has c) : c.valid ∧ Installed w c.length := by
  cases c with
  | master => exact ⟨trivial,.master⟩
  | twin t => exact ⟨h,.twin t h⟩
  | take s t =>
    obtain ⟨m,n,o⟩ := D.take_ok s t h
    exact ⟨⟨m,n⟩,.take s t m n o⟩
  | fire s t u =>
    obtain ⟨m,n,o,p⟩ := D.fire_ok s t u h
    exact ⟨⟨m,n⟩,.fire s t u m n o (by omega) p⟩
  | add s j t =>
    obtain ⟨m,n⟩ := D.add_ok s j t h
    exact ⟨⟨m,n⟩,.add s j t m n⟩

def wires : Wires w where
  fixed k := ∃ c : Cable w, D.has c ∧ k=c.length
  ok _ h := by
    obtain ⟨c,v,rfl⟩ := h
    exact (D.checks v).2

theorem active {c : Cable w} (p : c.valid) :
    D.wires.active c.length ↔ D.has c := by
  constructor
  · rintro (⟨d,h,e⟩|⟨f,_⟩)
    · exact (Cable.inject p (D.checks h).1 e).symm ▸ h
    · cases f
  · intro h
    exact .inl ⟨c,h,rfl⟩

theorem active_take (s t : Port w) (a : ordinary w s=true) (b : t≠.key .master) :
    D.wires.active (takeWire w s t) ↔ D.take s t :=
  D.active (c:=.take s t) ⟨a,b⟩

theorem active_fire (s t : Port w) (u : Nat) (a : isPrimary w s=true) (b : t≠.key .master) :
    D.wires.active (fireWire w s t u) ↔ D.fire s t u :=
  D.active (c:=.fire s t u) ⟨a,b⟩

theorem active_add (s : Port w) (j : A w) (t : Port w)
    (a : isPrimary w s=true) (b : t≠.key .master) :
    D.wires.active (addWire w s j t) ↔ D.add s j t :=
  D.active (c:=.add s j t) ⟨a,b⟩

def copyInput (S : Signals w) (t : Port w) (n : Nat) : Prop :=
  ∃ s, D.take s t ∧ S.on (lane w .U s) n=true

def gateInput (S : Signals w) (t : Port w) (n : Nat) : Prop :=
  (∃ s u i,D.fire s t u ∧ i+u=n ∧ (s=.key .master ∨ S.on (lane w .T s) i=true)) ∨
  (∃ s j i,D.add s j t ∧ i+(origin w).toNat=n ∧ S.on (joinSite w s j) i=true)

theorem copies (S : Signals w) (t : Port w) (n : Nat) (h : t≠.key .master) :
    highInput D.wires S t n ↔ D.copyInput S t n := by
  constructor
  · rintro ⟨s,v,k,b⟩
    exact ⟨s,(D.active_take s t v h).mp k,b⟩
  · rintro ⟨s,k,b⟩
    have p := (D.take_ok s t k).1
    exact ⟨s,p,(D.active_take s t p h).mpr k,b⟩

theorem gates (S : Signals w) (t : Port w) (n : Nat) (h : t≠.key .master) :
    norInput D.wires S t n ↔ D.gateInput S t n := by
  constructor
  · rintro (⟨s,u,i,p,k,v⟩|⟨s,j,i,p,k,v⟩)
    · exact .inl ⟨s,u,i,(D.active_fire s t u p h).mp k,v⟩
    · exact .inr ⟨s,j,i,(D.active_add s j t p h).mp k,v⟩
  · rintro (⟨s,u,i,k,v⟩|⟨s,j,i,k,v⟩)
    · have p := (D.fire_ok s t u k).1
      exact .inl ⟨s,u,i,p,(D.active_fire s t u p h).mpr k,v⟩
    · have p := (D.add_ok s j t k).1
      exact .inr ⟨s,j,i,p,(D.active_add s j t p h).mpr k,v⟩

theorem flow {S : Signals w}
    (x : ∀ t n,t≠.key .master → (S.bit (lane w .X t) n=true ↔ D.copyInput S t n))
    (y : ∀ t n,t≠.key .master → (S.bit (lane w .Y t) n=false ↔ D.gateInput S t n)) :
    Flow D.wires S where
  master := .inl ⟨.master,trivial,rfl⟩
  twin t h := .inl ⟨.twin t,h,rfl⟩
  x t n h := (x t n h).trans (D.copies S t n h).symm
  y t n h := (y t n h).trans (D.gates S t n h).symm

end CircuitPins
end FixedOctal.Board

