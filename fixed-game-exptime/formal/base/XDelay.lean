import XMealy

/-! A uniform inverse to fixed-length two-block codes with a fixed prefix
and exactly two trailer blocks. After skipping the prefix, the machine
samples one distinguishing bit per block; a two-slot queue delays output
so neither trailer block is printed. -/
set_option autoImplicit false
namespace FixedOctal.Stream.Delay
open StopOctal Steps Listed FixedOctal Bits

abbrev State (N : Nat) := Fin (N+1) × Option Bool × Option Bool

def st (N n : Nat) (a b : Option Bool) : State N :=
  (⟨min n N,Nat.lt_succ_of_le (Nat.min_le_right ..)⟩,a,b)

def pass (N start d : Nat) (f : Bool → Bool) : Pass where
  Q := State N
  start := st N start none none
  next q b :=
    if q.1.val=0 then st N d q.2.2 (some (f b))
    else st N (q.1.val-1) q.2.1 q.2.2
  send q _ := if q.1.val=0 then q.2.1 else none
  yes _ := true

variable {N i d : Nat} {a b : Option Bool} {f : Bool → Bool}

theorem miss (t : Bool) (w : Word) {n : Nat} (h : n+1≤N) :
    (pass N i d f).out (st N (n+1) a b) (t::w) =
    (pass N i d f).out (st N n a b) w := by
  have c : (st N (n+1) a b).1.val = n+1 := Nat.min_eq_left h
  change (if (st N (n+1) a b).1.val=0 then a else none).toList ++
    (pass N i d f).out (if (st N (n+1) a b).1.val=0 then st N d b (some (f t))
      else st N ((st N (n+1) a b).1.val-1) a b) w = _
  simp [c]

theorem hit (t : Bool) (w : Word) :
    (pass N i d f).out (st N 0 a b) (t::w) =
    a.toList ++ (pass N i d f).out (st N d b (some (f t))) w := rfl

theorem advance (u w : Word) (n : Nat) (h : u.length+n ≤ N) :
    (pass N i d f).out (st N (u.length+n) a b) (u++w) =
    (pass N i d f).out (st N n a b) w := by
  induction u with
  | nil => simp
  | cons t u ih =>
    rw [List.length_cons] at h ⊢
    rw [show u.length + 1 + n = u.length+n+1 by omega,List.cons_append,
      miss t _ (by omega),ih (by omega)]

theorem chunk (u w : Word) (n : Nat) (sz : u.length=d+1) (p : n<u.length) (h : d≤N) :
    (pass N i d f).out (st N n a b) (u++w) =
    a.toList ++ (pass N i d f).out (st N n b (some (f u[n]))) w := by
  have form : u++w = u.take n ++ (u[n] :: (u.drop (n+1) ++ w)) := by
    rw [←List.cons_append,←List.drop_eq_getElem_cons p,←List.append_assoc,
      List.take_append_drop]
  have k := advance (N:=N) (i:=i) (d:=d) (f:=f) (a:=a) (b:=b)
    (u.take n) (u[n] :: (u.drop (n+1) ++ w)) 0
      (by simp [List.length_take];omega)
  rw [List.length_take,Nat.min_eq_left (by omega),Nat.add_zero] at k
  rw [form,k,hit]
  have m : (u.drop (n+1)).length + n = d := by rw [List.length_drop];omega
  have l := advance (N:=N) (i:=i) (d:=d) (f:=f) (a:=b) (b:=some (f u[n]))
    (u.drop (n+1)) w n (by omega)
  rw [m] at l
  rw [l]

/-- Select one distinguishing position; the output function just tests
whether its content agrees with the corresponding bit of the true block. -/
theorem separating (g : Bool → Word) (len : ∀ y,(g y).length=d+1)
    (ne : g false ≠ g true) :
    ∃ (n : Nat) (_ : n≤d) (j : ∀ y,n<(g y).length) (v : Bool → Bool),
      ∀ y, v ((g y)[n]'(j y))=y := by
  have aux : ∃ n, ∃ h : n < (g false).length, ∃ k : n < (g true).length,
      (g false)[n] ≠ (g true)[n] := by
    apply Classical.byContradiction
    intro neg
    apply ne
    exact List.ext_getElem (by simp [len]) (fun n h k =>
      Classical.byContradiction (fun diff => neg ⟨n,h,k,diff⟩))
  obtain ⟨n,h,k,e⟩ := aux
  have z : n≤d := by rw [len] at h;omega
  refine ⟨n,z,fun y => by rw [len];omega,fun b => decide (b = (g true)[n]),?_⟩
  intro y
  cases y <;> simp [e]

theorem all_chunks (g : Bool → Word) (len : ∀ y,(g y).length=d+1)
    (h : d≤N) (n : Nat) (j : ∀ y,n<(g y).length)
    (e : ∀ y, f ((g y)[n]'(j y))=y)
    (y z : Word) (hy : y.length=d+1) (hz : z.length=d+1) (x : Word) :
    (pass N i d f).out (st N n a b) (x.flatMap g ++ y ++ z) =
      a.toList ++ b.toList ++ x := by
  induction x generalizing a b with
  | nil =>
    have sn : n≤d := by have a' := j false;rw [len] at a';omega
    rw [List.flatMap_nil,List.nil_append,chunk y z n hy (by omega) h]
    have t := chunk (a:=b) (b:=some (f y[n])) (i:=i) (f:=f) z [] n hz (by omega) h
    rw [List.append_nil] at t
    rw [t]
    simp [Pass.out]
  | cons r x ih =>
    rw [List.flatMap_cons,List.append_assoc,List.append_assoc,
      chunk (g r) _ n (len r) (j r) h,e,←List.append_assoc (x.flatMap g) y z,ih]
    simp [List.append_assoc]

theorem inverse (u : Word) (g : Bool → Word) (len : ∀ y,(g y).length=d+1)
    (ne : g false ≠ g true) (y z : Word) (hy : y.length=d+1) (hz : z.length=d+1) :
    ∃ D : Pass, ∀ x : Word, D.out D.start (u ++ x.flatMap g ++ y ++ z)=x := by
  obtain ⟨n,s,j,v,e⟩ := separating g len ne
  let N := u.length+d
  let i := u.length+n
  refine ⟨pass N i d v,fun x => ?_⟩
  have a := advance (N:=N) (i:=i) (d:=d) (f:=v) (a:=none) (b:=none) u
    (x.flatMap g ++ y ++ z) n (by dsimp [N];omega)
  have b := all_chunks (N:=N) (i:=i) (d:=d) (f:=v) (a:=none) (b:=none) g len
    (by dsimp [N];omega) n j e y z hy hz x
  rw [List.append_assoc,List.append_assoc,←List.append_assoc (x.flatMap g) y z]
  exact a.trans b

theorem octal {c J Z : Nat} (hc : 0<c) (hj : 0<J) (hb : 65*J<FixedOctal.Block.Q c) :
    ∃ D : Pass, ∀ x : Word, D.out D.start (FixedOctal.Block.encode c Z J x)=x := by
  have pos : 0<FixedOctal.Block.width c := by unfold FixedOctal.Block.width;omega
  exact inverse (d:=FixedOctal.Block.width c - 1) (canonical (21*J)) (FixedOctal.Block.block c J)
    (fun y => by rw [FixedOctal.Block.block,padded_length];omega)
    (FixedOctal.Block.distinct_blocks hj hb)
    (padded (FixedOctal.Block.width c) J) (padded (FixedOctal.Block.width c) Z)
    (by rw [padded_length];omega) (by rw [padded_length];omega)

end FixedOctal.Stream.Delay
