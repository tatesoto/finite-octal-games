import MovingSwitch
import MovingFixedLinks

/-! The variable part of the (fixed-prefix) unary list. A single
source uses a primary T mark; a sum uses the ordered B mark from two
different gate copies, even when both operands are identical. -/
namespace Moving.AddressBook
open StopOctal WordCode Moving.Mask Moving.Addr Moving.Switch Moving.Catalogue

variable {ι : Type} {d r t : ι} (A : Index d r t) {β x δ : Nat} {N : Program ι}

def origin : Source ι → Mark
  | .one i => .T (A.atGate false i)
  | .sum i j => .B (A.atGate false i) (A.atGate true j)

def target (b : Bool) (i : ι) := Mark.Y (A.atGate b i)

def wire (β : Nat) (N : Program ι) (x : Nat) :=
  ∃ b i s δ, (s,δ)∈N i ∧ (x:Int)=Mark.addr A.n (target A b i)-Mark.addr A.n (origin A s)+
      (↑(8*β+δ):Int)*C (ell A.n)

def leads (β : Nat) (N : Program ι) (x : Nat) := direct A.n x ∨ wire A β N x

def budget (l : List ι) (N : Program ι) := (l.flatMap fun i => (N i).map Prod.snd).sum

theorem max_delay {s : Source ι} {i : ι} {l : List ι} (c : ∀ i, i∈l)
    (u : (s,δ)∈N i) : δ≤budget l N := by
  apply sum_dom
  exact List.mem_flatMap.mpr ⟨i,c i,List.mem_map.mpr ⟨(s,δ),u,rfl⟩⟩

theorem same_site (b : Bool) (i : ι) : A.atGate b i<A.n ∧ A.atGate b i≠1 := by
  have hp := A.many
  cases b with
  | false =>
    have v := (A.primary _).mpr ⟨i,rfl⟩
    unfold Primary at v;omega
  | true =>
    have v := (A.auxiliary _).mpr ⟨i,rfl⟩
    unfold Auxiliary at v;omega

theorem src_valid (s : Source ι) : (origin A s).valid A.n ∧ (origin A s).parity A.n=0 := by
  cases s with
  | one i => exact ⟨same_site A false i,rfl⟩
  | sum i j => exact ⟨⟨(A.primary _).mpr ⟨i,rfl⟩,(A.auxiliary _).mpr ⟨j,rfl⟩⟩,rfl⟩

theorem tgt_valid (b : Bool) (i : ι) :
    (target A b i).valid A.n ∧ (target A b i).parity A.n=1 :=
  ⟨same_site A b i,rfl⟩

theorem span_even (n : Nat) : span n%2=0 := by rw [span,Nat.mul_mod,even];simp

variable {A} (u : Geometry A.n) (hβ : top A.n<β)
include u hβ

theorem lead_size (s : Source ι) (b : Bool) (i : ι) (δ : Nat) :
    let z := Mark.addr A.n (target A b i)-Mark.addr A.n (origin A s)+
      (↑(8*β+δ):Int)*C (ell A.n)
    2*R (ell A.n)<z ∧ z<↑((top A.n+(8*β+δ))*span A.n) ∧ z%2=1 := by
  dsimp only
  have hs := src_valid A s
  have ht := tgt_valid A b i
  have sp := (u.par _ hs.1).trans hs.2
  have tp := (u.par _ ht.1).trans ht.2
  have st := address u hs.1
  have tt := address u ht.1
  have a := positive u hs.1
  have g := size A.n
  have v := wide A.n
  have w : top A.n*span A.n≤(8*β+δ)*span A.n :=
    Nat.mul_le_mul_right _ (by omega)
  have p : ((8*β+δ)*span A.n)%2=0 := by rw [Nat.mul_mod,span_even];simp
  rw [←radix_eq,←span_eq,←Int.natCast_mul,Nat.add_mul (top A.n)]
  omega

theorem leads_size {l : List ι} (c : ∀ i, i∈l) (e : leads A β N x) :
    2*radix A.n<x ∧ x≤(top A.n+(8*β+budget l N))*span A.n ∧ x%2=1 := by
  rcases e with a|⟨b,i,s,δ,he,eq⟩
  · have := direct_bound u a
    rw [Nat.add_mul];omega
  · have z := lead_size u hβ s b i δ
    dsimp only at z
    rw [←eq,←radix_eq] at z
    have := Nat.mul_le_mul_right (span A.n)
      (Nat.add_le_add_left (Nat.add_le_add_left (max_delay c he) (8*β)) (top A.n))
    omega

theorem bounded {l : List ι} (c : ∀ i, i∈l) (N : Program ι) :
    Limited (leads A β N) := by
  refine ⟨(top A.n+(8*β+budget l N))*span A.n,fun x v => ?_⟩
  have := leads_size u hβ c v
  omega

end Moving.AddressBook
