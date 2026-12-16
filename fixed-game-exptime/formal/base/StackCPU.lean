import SingleHead

/-!
A finite program of Boolean stacks. Stacks are top-first lists. On the
physical tape each stack occupies its own track, bottom at the origin.
A shared origin bit is installed without a scan. Push scans right to
the first blank of one track, writes there, and rewinds. Pop scans to
the first blank, steps left to clear the old top when nonempty, and
rewinds. Other tracks are not touched.
-/
namespace StopOctal.Stack
open StopOctal.Steps StopOctal.Listed StopOctal.Binary

inductive Command (Q R : Type) where
  | halt
  | goto (target : Q)
  | push (r : R) (b : Bool) (target : Q)
  | pop (r : R) (empty zero one : Q)

structure Program (Q R : Type) where
  start : Q
  code : Q → Command Q R
  input : R

abbrev Store (R : Type) := R → Bits
abbrev State (Q R : Type) := Q × Store R

variable {Q R : Type} [DecidableEq R]

def load (r : R) (w : Bits) : Store R := put (fun _ => []) r w.reverse

def initial (M : Program Q R) (w : Bits) : State Q R := (M.start,load M.input w)

def act (s : Store R) : Command Q R → Option (State Q R)
  | .halt => none
  | .goto q => some (q,s)
  | .push r b q => some (q,put s r (b::s r))
  | .pop r empty zero one =>
    match s r with
    | [] => some (empty,s)
    | b::t => some (if b then one else zero,put s r t)

def step (M : Program Q R) (c : State Q R) := act c.2 (M.code c.1)

def Accepts (M : Program Q R) (w : Bits) : Prop := Stops (step M) (initial M w)

inductive Phase where
  | start | scan | take | rewind
  deriving DecidableEq

instance : Listed Phase where
  all := [.start,.scan,.take,.rewind]
  mem p := by cases p <;> simp

abbrev Control (Q : Type) := Phase × Q
abbrev Cell (R : Type) := Bool × (R → Option Bool)
abbrev CellState (Q R : Type) := Single.Conf (Control Q) (Cell R)

def blank : Cell R := (false,fun _ => none)

def letter (r : R) (b : Bool) : Cell R := (false,put (fun _ => none) r (some b))

def mark (c : Cell R) : Cell R := (true,c.2)

def write (c : Cell R) (r : R) (v : Option Bool) : Cell R := (c.1,put c.2 r v)

def instr (M : Program Q R) (p : Control Q) (c : Cell R) :
    Option (Control Q × Cell R × Tape.Move) :=
  match p.1 with
  | .start => some ((.scan,p.2),mark c,.stay)
  | .rewind =>
    if c.1 then some ((.scan,p.2),c,.stay)
    else some (p,c,.left)
  | .take =>
    match M.code p.2 with
    | .pop r _ zero one =>
      some ((.rewind,if (c.2 r).getD false then one else zero),write c r none,.stay)
    | _ => none
  | .scan =>
    match M.code p.2 with
    | .halt => none
    | .goto q => some ((.scan,q),c,.stay)
    | .push r b q =>
      if (c.2 r).isSome then some (p,c,.right)
      else some ((.rewind,q),write c r (some b),.stay)
    | .pop r empty _ _ =>
      if (c.2 r).isSome then some (p,c,.right)
      else if c.1 then some ((.scan,empty),c,.stay)
      else some ((.take,p.2),c,.left)

def cpu (M : Program Q R) : Single.CPU (Control Q) (Cell R) where
  start := (.start,M.start)
  blank := blank
  letter := letter M.input
  instr := instr M

/-- Every rightward track ends at its own length. The tape to the
left of the origin is never visited and remains blank. -/
def image (s : Store R) (pos : Int) : Cell R :=
  if 0≤pos then (decide (pos=0),fun r => (s r).reverse[pos.toNat]?)
  else blank

def slot (s : Store R) (i : Nat) (r : R) := (s r).reverse[i]?

def atPos (p : Phase) (q : Q) (s : Store R) (i : Nat) : CellState Q R :=
  ⟨(p,q),i,image s⟩

def represent (x : State Q R) : CellState Q R := atPos .scan x.1 x.2 0

omit [DecidableEq R] in
theorem image_nat (s : Store R) (i : Nat) :
    image s i = (decide (i=0),slot s i) := by
  simp [image]
  rfl

omit [DecidableEq R] in
theorem slot_some (s : Store R) (i : Nat) (r : R) :
    (slot s i r).isSome=decide (i<(s r).length) := by
  unfold slot
  by_cases h : i<(s r).reverse.length
  · rw [List.getElem?_eq_getElem h]
    simp [List.length_reverse] at h
    simp [h]
  · rw [List.getElem?_eq_none (Nat.le_of_not_lt h)]
    simp [List.length_reverse] at h
    simp [h]

theorem append_bit (xs : Bits) (b : Bool) (i : Nat) :
    (b::xs).reverse[i]? = if i=xs.length then some b else xs.reverse[i]? := by
  rw [List.reverse_cons]
  by_cases he : i=xs.length
  · subst i
    have h := List.getElem?_concat_length (l:=xs.reverse) (a:=b)
    simp only [↓reduceIte]
    rwa [List.length_reverse] at h
  · rw [ite_eq_right he]
    by_cases hl : i<xs.reverse.length
    · exact List.getElem?_append_left hl
    · have h : (xs.reverse++[b]).length≤i := by
        simp at hl
        simp
        omega
      rw [List.getElem?_eq_none h,List.getElem?_eq_none (Nat.le_of_not_lt hl)]

theorem remove_bit (xs : Bits) (b : Bool) (i : Nat) :
    xs.reverse[i]? = if i=xs.length then none else (b::xs).reverse[i]? := by
  rw [append_bit]
  by_cases hi : i=xs.length
  · simp [hi]
  · simp [hi]

theorem alter (s : Store R) (r : R) (t : Bits) (n : Nat) (v : Option Bool)
    (h : ∀ i : Nat, t.reverse[i]? = if i=n then v else (s r).reverse[i]?) :
    put (image s) (n:Int) (write (image s n) r v) = image (put s r t) := by
  funext z
  by_cases hn : 0≤z
  · obtain ⟨i,rfl⟩ := Int.eq_ofNat_of_zero_le hn
    unfold put
    rw [image_nat,image_nat,image_nat]
    by_cases hi : i=n
    · subst i
      simp only [↓reduceIte,write,Prod.mk.injEq,true_and]
      funext j
      by_cases hj : j=r
      · subst j
        simp [put,slot,h]
      · simp [put,slot,hj]
    · simp only [Int.ofNat_inj,hi,↓reduceIte,Prod.mk.injEq,true_and]
      funext j
      by_cases hj : j=r
      · subst j
        simp [slot,h,hi]
      · simp [slot,hj]
  · simp [put,show z≠(n:Int) by omega,image,hn]

theorem push_tape (s : Store R) (r : R) (b : Bool) :
    put (image s) ((s r).length:Int) (write (image s (s r).length) r (some b)) =
    image (put s r (b::s r)) :=
  alter _ _ _ _ _ (append_bit _ _)

theorem pop_tape (s : Store R) (r : R) (b : Bool) (xs : Bits) (h : s r=b::xs) :
    put (image s) (xs.length:Int) (write (image s xs.length) r none) =
    image (put s r xs) := by
  apply alter
  rw [h]
  exact remove_bit xs b

def raw (r : R) (w : Bits) (i : Int) : Cell R :=
  if 0≤i then (w[i.toNat]?.map (letter r)).getD blank else blank

theorem raw_pos (r : R) (w : Bits) (i : Nat) :
    raw r w i = (false,slot (load r w) i) := by
  simp only [raw,Int.natCast_nonneg,↓reduceIte,Int.toNat_natCast]
  cases h : w[i]? with
  | none =>
    simp only [Option.map_none,Option.getD_none,blank,Prod.mk.injEq,true_and]
    funext j
    by_cases hj : j=r <;> simp [slot,load,put,hj,h]
  | some b =>
    simp only [Option.map_some,Option.getD_some,letter,Prod.mk.injEq,true_and]
    funext j
    by_cases hj : j=r <;> simp [slot,load,put,hj,h]

theorem init_tape (r : R) (w : Bits) :
    put (raw r w) 0 (mark (raw r w 0)) = image (load r w) := by
  funext z
  by_cases hp : 0≤z
  · obtain ⟨i,rfl⟩ := Int.eq_ofNat_of_zero_le hp
    change (if (i:Int)=0 then mark (raw r w (0:Nat)) else raw r w i) = _
    rw [raw_pos,raw_pos,image_nat]
    by_cases h : i=0 <;> simp [mark,h]
  · simp [put,show z≠0 by omega,image,hp,raw]

theorem initialize_step (M : Program Q R) (w : Bits) :
    Single.step (cpu M) (Single.initial (cpu M) w) = some (represent (initial M w)) := by
  change some (Single.act (Single.initial (cpu M) w)
    ((.scan,M.start),mark (raw M.input w 0),.stay)) = _
  unfold Single.act
  change some (Single.Conf.mk (Phase.scan,M.start) (0+Tape.delta .stay)
    (put (raw M.input w) 0 (mark (raw M.input w 0)))) = _
  rw [init_tape]
  rfl

end StopOctal.Stack


