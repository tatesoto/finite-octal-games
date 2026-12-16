import XOneTape

set_option autoImplicit false

/-! Binary counters and the single-input-head program. The source of
control states is a fixed finite block. The extra control remembers
only a phase, a selected tape name and one source return address. -/
namespace FixedOctal.OneHead
open StopOctal Steps Listed FixedOctal Bits

def number : Word → Nat
  | [] => 0
  | false::r => 2*number r
  | true::r => 2*number r+1

def Normal : Word → Prop
  | [] => True
  | false::r => r≠[] ∧ Normal r
  | true::r => Normal r

theorem magnitude {r : Word} (h : Normal r) :
    r ≠ [] → 2^r.length ≤ 2*number r := by
  induction r with
  | nil => simp
  | cons b r ih =>
    intro _
    rw [List.length_cons,Nat.pow_succ]
    cases b with
    | false =>
      have e := ih h.2 h.1
      rw [number]; omega
    | true =>
      by_cases u : r=[]
      · subst r; decide
      have e := ih h u
      rw [number]; omega

theorem number_zero {r : Word} (h : Normal r) (z : number r=0) : r=[] := by
  by_cases hn : r=[]
  · exact hn
  have e := magnitude h hn
  have p := Nat.pow_pos (n:=r.length) (by decide : 0<2)
  omega

theorem fits {r w : Word} (h : Normal r) (b : number r ≤ w.length+1) :
    r.length ≤ logWidth w := by
  unfold logWidth
  by_cases u : r=[]
  · simp [u]
  apply Nat.le_of_not_gt
  intro hn
  have v := magnitude h u
  have z := (Nat.log2_lt (by omega : w.length+1≠0)).mp
    (Nat.lt_succ_self (w.length+1).log2)
  have k := Nat.pow_le_pow_right (by decide : 0<2)
    (by omega : (w.length+1).log2+1+1 ≤ r.length)
  rw [Nat.pow_succ] at k
  omega

inductive Phase where
  | seek | dec | test | erase | homeD | ahead | arrive | ret | back | inc | homeU
  deriving DecidableEq

instance : Listed Phase where
  all := [.seek,.dec,.test,.erase,.homeD,.ahead,.arrive,.ret,.back,.inc,.homeU]
  mem x := by cases x <;> simp

variable {H : Nat}

abbrev Control (B : Stream.Block H) :=
  Sum (Option B.Q) (Phase × Fin H × Option B.Q)

def call {B : Stream.Block H} (p : Phase) (h : Fin H) (q : Option B.Q) : Control B :=
  .inr (p,h,q)

def instr (B : Stream.Block H) : Control B → Ins (Control B) H
 | .inl none => .halt
 | .inl (some q) =>
   match B.code q with
   | .stop => .halt
   | .next k => .go (.inl k)
   | .emit b k => .emit b (.inl k)
   | .move h _ _ | .read h _ _ _ _ => .go (call .seek h (some q))
 | .inr (.seek,h,q) => .work h fun _ b =>
      (.idle,call (if b.isSome then .dec else .arrive) h q)
 | .inr (.dec,h,q) => .work h fun _ b =>
      match b with
      | some false => (.right true,call .dec h q)
      | _ => (.right false,call .test h q)
 | .inr (.test,h,q) => .work h fun _ b =>
      (.left,call (if b.isSome then .homeD else .erase) h q)
 | .inr (.erase,h,q) => .work h fun _ _ => (.replace none,call .homeD h q)
 | .inr (.homeD,h,q) => .work h fun at0 _ =>
      if at0 then (.idle,call .ahead h q) else (.left,call .homeD h q)
 | .inr (.ahead,h,q) => .move true (call .seek h q)
 | .inr (.arrive,_,none) => .halt
 | .inr (.arrive,h,some q) =>
    match B.code q with
    | .move _ d k => .move d (call .ret h k)
    | .read _ l f t r => .read fun c =>
        call .ret h (match c with | .left => l | .digit false => f | .digit true => t | .right => r)
    | _ => .halt
 | .inr (.ret,h,q) => .read fun c =>
      match c with | .left => .inl q | _ => call .back h q
 | .inr (.back,h,q) => .move false (call .inc h q)
 | .inr (.inc,h,q) => .work h fun _ b =>
      match b with
      | some true => (.right false,call .inc h q)
      | _ => (.replace (some true),call .homeU h q)
 | .inr (.homeU,h,q) => .work h fun at0 _ =>
      if at0 then (.idle,call .ret h q) else (.left,call .homeU h q)

def compile (B : Stream.Block H) : Machine H where
  Q := Control B
  start := .inl (some B.start)
  code := instr B

abbrev Run (B : Stream.Block H) (w : Word) :=
  Path (step (compile B) w) (Safe (logWidth w) (compile B))

def slot (m : Mem H) (h : Fin H) (p : Nat) (l r : Word) : Mem H :=
  ⟨put m.work h (tape l r),p,m.out⟩

def loc {B : Stream.Block H} (m : Mem H) (h : Fin H) (q : Option B.Q)
    (s : Phase) (p : Nat) (l r : Word) : State (compile B) :=
  (call s h q,slot m h p l r)

def Parked (m : Mem H) := ∀ h, (m.work h).past = []

section Local
variable {B : Stream.Block H} {m : Mem H} {w : Word} {h : Fin H}
  {q : Option B.Q} {s : Phase} {p : Nat} {l r : Word}

theorem local_safe (hm : Parked m) (hl : l.length ≤ logWidth w) :
    Safe (logWidth w) (compile B) (loc m h q s p l r) := by
  intro i
  by_cases e : i=h
  · subst i
    simpa [loc,slot,put,tape] using hl
  · simp [loc,slot,put,e,hm i]

@[simp] theorem here_tape (m : Mem H) (h : Fin H) (l r : Word) :
    put m.work h (tape l r) h = tape l r := by simp [put]

@[simp] theorem put_put (x : Fin H → Work) (h : Fin H) (y z : Work) :
    put (put x h y) h z = put x h z := by
  funext k
  by_cases e : k=h <;> simp [put,e]

theorem work_step {s' : Phase} {l' r' : Word}
    {table : Bool → Option Bool → Edit × Control B} {e : Edit}
    (hm : Parked m) (hl : l.length ≤ logWidth w)
    (op : instr B (call s h q) = .work h table)
    (ht : table l.isEmpty r.head? = (e,call s' h q))
    (he : edit (tape l r) e = tape l' r') :
    Run B w (loc m h q s p l r) (loc m h q s' p l' r') 1 := by
  apply Path.one (local_safe hm hl)
  change act w (slot m h p l r) (instr B (call s h q)) = _
  rw [op]
  have d : (tape l r).here 0 = r.head? := by cases r <;> rfl
  simp only [act,slot,here_tape,d,show (tape l r).past=l from rfl,ht,he,put_put]
  rfl
end Local

end FixedOctal.OneHead
