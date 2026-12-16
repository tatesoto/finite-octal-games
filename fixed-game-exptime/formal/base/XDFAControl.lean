import XDFAPrefix

namespace FixedOctal.FiniteRead
open Bits

def clip (B n : Nat) : Fin (B+1) := ⟨min n B,by omega⟩
def rest (t n : Nat) (u : 0<t) : Fin t := ⟨n%t,Nat.mod_lt _ u⟩

abbrev numericalDFA (B t : Nat) (u : 0<t) (p : Nat→Prop) : DFA where
  toCarrier := product (fincar (B+1)) (fincar t)
  start := (clip B 0,rest t 0 u)
  step q b := (clip B (2*q.1.val+b.toNat),rest t (2*q.2.val+b.toNat) u)
  yes q := if q.1.val<B then p q.1.val else p (q.2.val+t*B)

theorem clip_step (B n b : Nat) : clip B (2*(clip B n).val+b)=clip B (2*n+b) := by
  apply Fin.eq_of_val_eq
  change min (2*min n B+b) B=min (2*n+b) B
  by_cases h : n≤B
  · rw [Nat.min_eq_left h]
  · rw [Nat.min_eq_right (by omega : B≤n),Nat.min_eq_right (by omega : B≤2*B+b),
      Nat.min_eq_right (by omega : B≤2*n+b)]

theorem rest_step (t n b : Nat) (h : 0<t) :
    rest t (2*(rest t n h).val+b) h=rest t (2*n+b) h := by
  apply Fin.eq_of_val_eq
  simp only [rest]
  rw [Nat.add_mod (2*(n%t)) b t,Nat.add_mod (2*n) b t,
      Nat.mul_mod 2 (n%t) t,Nat.mul_mod 2 n t,Nat.mod_mod]

theorem numerical_walk (B t : Nat) (u : 0<t) (p : Nat→Prop) (w : Word) :
    walk (numericalDFA B t u p) (numericalDFA B t u p).start w=
      (clip B (value w),rest t (value w) u) := by
  induction w using snocInduction with
  | nil => rfl
  | append_singleton w b ih =>
    rw [walk_append,ih,value_append]
    change (clip B (2*(clip B (value w)).val+b.toNat),rest t (2*(rest t (value w) u).val+b.toNat) u)=_
    have h : value [b]=b.toNat := by simp [value]
    rw [h,show 2^[b].length=2 by rfl,Nat.mul_comm (value w) 2,clip_step,rest_step]

theorem residue_same {p : Nat→Prop} {B t n m : Nat} (_u : 0<t)
    (h : ∀ n,B≤n → (p (n+t) ↔ p n)) (hn : B≤n) (hm : B≤m) (e : n%t=m%t) :
    p n↔p m := by
  have le (x y : Nat) (b : B≤x) (z : x%t=y%t) (q : x/t≤y/t) :
      p y↔p x := by
    have w := Nat.mod_add_div x t
    have v := Nat.mod_add_div y t
    have l : y/t=x/t+(y/t-x/t) := by omega
    rw [l,Nat.mul_add,←z] at v
    have e : y=x+t*(y/t-x/t) := by omega
    rw [e]
    exact period_mul h x _ b
  by_cases q : n/t≤m/t
  · exact (le n m hn e q).symm
  · exact le m n hm e.symm (by omega)

theorem periodic_number_regular {p : Nat→Prop} (period : TailPeriod p) :
    Regular (fun w => p (value w)) := by
  obtain ⟨B,t,u,h⟩ := period
  refine ⟨numericalDFA B t u p,fun w=>?_⟩
  unfold accepts
  rw [numerical_walk]
  change (if min (value w) B<B then p (min (value w) B) else p (value w%t+t*B))↔_
  by_cases e : value w<B
  · rw [Nat.min_eq_left (by omega : value w≤B),ite_eq_left e]
  · rw [Nat.min_eq_right (by omega : B≤value w),ite_eq_right (by omega : ¬B<B)]
    have l := Nat.le_mul_of_pos_left B u
    have z : (value w%t+t*B)%t=value w%t := by simp
    exact residue_same u h (by omega) (by omega) z

inductive Check where | empty | zero | yes | no
def checkCar : Carrier where
  q := Check
  all := [.empty,.zero,.yes,.no]
  cover x := by cases x <;> simp

def canonicalDFA : DFA where
  toCarrier := checkCar
  start := .empty
  step q b := match q,b with
    | .empty,false => .zero
    | .empty,true => .yes
    | .zero,_ => .no
    | .yes,_ => .yes
    | .no,_ => .no
  yes q := q=.zero ∨ q=.yes

theorem canonical_regular : Regular Valid := by
  refine ⟨canonicalDFA,fun w => ?_⟩
  cases w with
  | nil => simp [accepts,walk,canonicalDFA,Valid,canonical,value,List.foldl]
  | cons b w =>
    cases b with
    | true =>
      change canonicalDFA.yes (walk canonicalDFA Check.yes w) ↔ Valid (true::w)
      have h : walk canonicalDFA Check.yes w=Check.yes := by induction w with | nil => rfl | cons k w ih => exact ih
      rw [h]
      exact iff_of_true (.inr rfl) (valid_cons w)
    | false =>
      cases w with
      | nil => simp [accepts,walk,canonicalDFA,Valid,canonical,value,List.foldl] <;> rfl
      | cons k w =>
        change canonicalDFA.yes (walk canonicalDFA Check.no w) ↔ Valid (false::k::w)
        have h : walk canonicalDFA Check.no w=Check.no := by induction w with | nil => rfl | cons k w ih => exact ih
        rw [h]
        constructor
        · intro u
          rcases u with u|u <;> contradiction
        · intro u
          unfold Valid canonical at u
          split at u <;> simp at u

end FixedOctal.FiniteRead
