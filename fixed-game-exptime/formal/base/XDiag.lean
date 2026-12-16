import XReadout

/-! The self-reference in §6, relative to a bounded deterministic simulator.
The overhead and simulator-versus-standard-TM equivalence are external contracts. -/
namespace FixedOctal.Mass
open Bits

def record (s : Word) : Word := List.replicate s.length true ++ false::s

def fields : Word → Option (Nat × Word)
  | [] => none
  | false::s => some (0,s)
  | true::s => (fields s).map (fun (k,w) => (k+1,w))

theorem fields_record (n : Nat) (s : Word) :
    fields (List.replicate n true ++ false::s)=some (n,s) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ,List.cons_append,fields,ih]
    rfl

def extract (s : Word) : Option (Word × Word) := do
  let (n,t) ← fields s
  if n≤t.length then some (t.take n,t.drop n) else none

theorem extract_record (s t : Word) : extract (record s++t)= some (s,t) := by
  unfold extract record
  simp [List.append_assoc,fields_record]

abbrev Simulator := Word → Word → Nat → Bool

def lang (sim : Simulator) (b : Nat) : Word → Bool
  | false::false::_ => true
  | false::true::_ => false
  | true::false::w =>
    match extract w with
    | some (name,tail) =>
      match extract tail with
      | some (x,clock) => clock.all id && sim name x (2^clock.length)
      | none => false
    | none => false
  | true::true::w =>
    match extract w with
    | some (name,_) => !(sim name (true::true::w) (2^(b*(true::true::w).length)))
    | none => false
  | _ => false

def reduce (name x : Word) (t : Nat) : Word :=
  true::false::(record name ++ record x ++ List.replicate t true)

theorem reduce_correct (sim : Simulator) (b : Nat) (name x : Word) (t : Nat) :
    lang sim b (reduce name x t)=sim name x (2^t) := by
  simp [reduce,lang,List.append_assoc,extract_record]

theorem record_len (s : Word) : (record s).length=2*s.length+1 := by
  simp [record]
  omega

theorem reduce_len (name x : Word) (t : Nat) : (reduce name x t).length=4+2*name.length+2*x.length+t := by
  simp only [reduce,List.length_cons,List.length_append,List.length_replicate,record_len]
  omega

def hard (name : Word) (k : Nat) : Word :=
  true::true::(record name++List.replicate k false)

theorem hard_len (name : Word) (k : Nat) : (hard name k).length=(record name).length+2+k := by
  simp [hard]
  omega

theorem hard_law (sim : Simulator) (b : Nat) (name : Word) (k : Nat) :
    lang sim b (hard name k)= !(sim name (hard name k) (2^(b*(hard name k).length))) := by
  conv => lhs; unfold hard; rw [lang,extract_record]
  rfl

theorem cannot_finish {sim : Simulator} {b : Nat} {name : Word} {run : Word → Nat}
    (h : ∀ w n, run w≤n → sim name w n=lang sim b w) (k : Nat) :
    2^(b*(hard name k).length)<run (hard name k) := by
  apply Nat.lt_of_not_ge
  intro v
  have u := h (hard name k) _ (by omega)
  rw [hard_law] at u
  cases eq : sim name (hard name k) (2^(b*(hard name k).length)) <;> simp [eq] at u

theorem square_le (m : Nat) (h : 6≤m) : (m+1)*(m+1)≤2^m := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases e : m=6
    · subst m; decide
    let k := m-1
    have q : m=k+1 := by unfold k;omega
    have ih' := ih k (by unfold k;omega) (by unfold k;omega)
    rw [q,Nat.pow_succ]
    have t : (k+1+1)*(k+1+1)≤2*((k+1)*(k+1)) := by
      have s : 2*((k+1)*(k+1))=(k+1)*(k+1)+((k+1)*(k+1)) := by grind only
      rw [s]
      have v : (k+1+1)*(k+1+1)=(k+1)*(k+1)+2*(k+1)+1 := by grind only
      rw [v]
      have r := Nat.mul_le_mul_right (k+1) (show 3≤k+1 by unfold k;omega)
      rw [Nat.mul_comm 3] at r
      have e : (k+1)*3=2*(k+1)+(k+1) := by grind only
      rw [e] at r;omega
    exact Nat.le_trans t (by rw [Nat.mul_comm 2];exact Nat.mul_le_mul_right _ ih')

theorem lower_expense {m b A work run : Nat} (h : 0<b) (u : 6≤m) (q : 2*A≤m+1)
    (d : 2^(b*m)<run) (o : run≤A*(m+1+work)) : 2^(b*m)<2*A*work := by
  have first : 2*A*(m+1)≤2^(b*m) := by
    have st := Nat.mul_le_mul_right (m+1) q
    have up := Nat.pow_le_pow_right (show 0<2 by decide)
      (show m≤b*m by have := Nat.mul_le_mul_right m (show 1≤b by omega);simpa using this)
    exact Nat.le_trans st (Nat.le_trans (square_le m u) up)
  have i : 2*(A*(m+1+work))=2*A*(m+1)+2*A*work := by grind only
  omega

/-- On every sufficiently large source length, the self-description padded with zeros supplies
a hard target word of exactly the same fixed affine progression of lengths. -/
theorem length_progression {sim : Simulator} {b c Z J A : Nat} {name : Word}
    {run : Word → Nat} {cost : Word → Nat}
    (h : 0<b)
    (finished : ∀w n,run w≤n → sim name w n=lang sim b w)
    (wrapper : ∀w,run w≤A*(w.length+1+cost (Block.encode c Z J w)))
    (m : Nat) (hb : (record name).length+2≤m) (hs : 6≤m) (ha : 2*A≤m+1) :
    ∃ w, w.length=(canonical (21*J)).length+Block.width c*(m+2) ∧
         2^(b*m)<2*A*cost w := by
  let x := hard name (m-((record name).length+2))
  have l : x.length=m := by unfold x;rw [hard_len];omega
  refine ⟨Block.encode c Z J x,by rw [Block.length_encode,l],?_⟩
  have u := cannot_finish finished (m-((record name).length+2))
  change 2^(b*x.length)<run x at u
  have w := wrapper x
  rw [l] at u w
  exact lower_expense h hs ha u w

end FixedOctal.Mass

