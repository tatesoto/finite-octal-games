import ShortNorm

/-! The manuscript's literal address layout at n₀=11+2w, w arbitrary.
    The nonfixed primary numbers are 0,3,5,…,n₀−4; the auxiliary
    numbers are 2,4,…,n₀−1. -/

namespace Octal.Binary.Short.Board.Literal

variable (w : Nat)

abbrev P := Fin (w+4)
abbrev A := Fin (w+5)
abbrev Name := Atom (P w) (A w)
abbrev Site := Mark (P w) (A w)
def n₀ := 11+2*w
def last := 12 + 2*(n₀ w+2)

def pNum (i : P w) : Nat := if i.val=0 then 0 else 2*i.val+1
def aNum (i : A w) : Nat := 2*i.val+2

inductive Port (w : Nat) where
  | key (k : Key)
  | prim (p : P w)
  | aux (a : A w)

def index : Port w → Nat
  | .key .master => 1
  | .key .final => n₀ w-2
  | .key (.reserve b) => n₀ w + b.toNat
  | .prim i => pNum w i
  | .aux i => aNum w i

theorem within (s : Port w) : index w s < n₀ w + 2 := by
  cases s with
  | key k =>
    cases k with
    | reserve b => cases b <;> simp [index,n₀] <;> omega
    | _ => simp [index,n₀] <;> omega
  | prim i => simp [index,n₀,pNum];split <;> omega
  | aux i => simp [index,n₀,aNum];omega

def read (n : Nat) : Port w :=
  if n = 1 then .key .master
  else if n = n₀ w - 2 then .key .final
  else if n ≥ n₀ w then .key (.reserve (decide (n > n₀ w)))
  else if n=0 ∨ n%2=1 then .prim ⟨(n/2)%(w+4),Nat.mod_lt _ (by omega)⟩
  else .aux ⟨(n/2-1)%(w+5),Nat.mod_lt _ (by omega)⟩

theorem read_index (s : Port w) : read w (index w s) = s := by
  cases s with
  | key k =>
    cases k with
    | master => simp [index,read]
    | final =>
      unfold read
      rw [index,ite_eq_right (by unfold n₀;omega),ite_eq_left rfl]
    | reserve b =>
      unfold read
      cases b <;> rw [index,ite_eq_right (by unfold n₀;omega),ite_eq_right (by unfold n₀;omega),
          ite_eq_left (by omega)]
      · simp
      · simp
  | prim i =>
    have e : pNum w i/2 = i.val := by unfold pNum;split <;> omega
    unfold read
    rw [index,ite_eq_right (by unfold pNum;split <;> omega),
      ite_eq_right (by unfold n₀ pNum;split <;> omega),
      ite_eq_right (by unfold n₀ pNum;split <;> omega),
      ite_eq_left (by unfold pNum;split <;> omega)]
    apply congrArg Port.prim
    apply Fin.ext
    simp [e,Nat.mod_eq_of_lt i.isLt]
  | aux i =>
    have e : aNum w i/2-1 = i.val := by unfold aNum;omega
    unfold read
    rw [index,ite_eq_right (by unfold aNum;omega),
      ite_eq_right (by unfold n₀ aNum;omega),
      ite_eq_right (by unfold n₀ aNum;omega),
      ite_eq_right (by unfold aNum;omega)]
    apply congrArg Port.aux
    apply Fin.ext
    simp [e,Nat.mod_eq_of_lt i.isLt]

theorem index_inj (s t : Port w) (h : index w s = index w t) : s=t := by
  simpa only [read_index] using congrArg (read w) h

inductive Place (w : Nat) where
  | basic (i : Fin 13)
  | track (y : Bool) (s : Port w)

def locate : Name w → Place w
  | .fixed .d => .basic 0
  | .fixed .Q => .basic 1
  | .fixed .M => .basic 2
  | .fixed (.f .A) => .basic 3
  | .fixed (.f .D) => .basic 4
  | .fixed (.f .P) => .basic 5
  | .fixed (.f .H) => .basic 6
  | .fixed (.f .G) => .basic 7
  | .fixed .J => .basic 8
  | .fixed .I => .basic 9
  | .fixed .ra => .basic 10
  | .fixed .rb => .basic 11
  | .fixed .rc => .basic 12
  | .fixed (.X k) => .track false (.key k)
  | .fixed (.Y k) => .track true (.key k)
  | .prim i y => .track y (.prim i)
  | .aux i y => .track y (.aux i)

def decode : Place w → Name w
  | .basic i => .fixed ([.d,.Q,.M,.f .A,.f .D,.f .P,.f .H,.f .G,.J,.I,.ra,.rb,.rc] : List Symbol)[i.val]
  | .track false (.key k) => .fixed (.X k)
  | .track true (.key k) => .fixed (.Y k)
  | .track y (.prim i) => .prim i y
  | .track y (.aux i) => .aux i y

theorem undo (i : Name w) : decode w (locate w i) = i := by
  cases i with
  | fixed s => cases s with
    | f b => cases b <;> rfl
    | _ => rfl
  | prim i b | aux i b => cases b <;> rfl

def number : Place w → Nat
  | .basic i => i.val
  | .track false t => 13 + index w t
  | .track true t => 13 + (n₀ w+2) + index w t

theorem number_inj (s t : Place w) (h : number w s = number w t) : s=t := by
  cases s with
  | basic i => cases t with
    | basic j => congr;exact Fin.ext h
    | track b t => cases b <;> simp only [number] at h <;> omega
  | track b s =>
    cases t with
    | basic i => cases b <;> simp only [number] at h <;> omega
    | track c t =>
      have := within w s
      have := within w t
      cases b <;> cases c <;> simp only [number] at h
      all_goals first | omega | (apply congrArg (Place.track _); apply index_inj;omega)

def position (s : Name w) := number w (locate w s)

theorem ordinal_inj (s t : Name w) (h : position w s = position w t) : s=t := by
  have he := number_inj w (locate w s) (locate w t) h
  simpa only [undo] using congrArg (decode w) he

theorem ordinal_top (s : Name w) : position w s ≤ last w := by
  unfold position
  cases locate w s with
  | basic i => simp only [number,last];omega
  | track b t => have := within w t;cases b <;> simp only [number,last] <;> omega

def tExact : Val
  | .X .final => 23000+10000*((n₀ w:Int)-2)
  | .Y .final => 20000+10000*((n₀ w:Int)-2)
  | .X (.reserve b) => 10000*((n₀ w:Int)+4)+2*(b.toNat:Int)-4066
  | .Y (.reserve b) => 10000*((n₀ w:Int)+4)+2*(b.toNat:Int)-4079
  | s => tData s

def tint (c : Tint) : Name w → Int :=
  combine c.fixed (fun _ => c.prim) (fun _ => c.aux)

def clock : Name w → Int :=
  combine (tExact w) (fun i => regularT (pNum w i)) (fun j => regularT (aNum w j))

private theorem phases (s : Name w) : 0 ≤ tint w phase s ∧ tint w phase s < 20000 := by
  cases s with
  | fixed s =>
    change 0 ≤ uData s ∧ uData s < 20000
    cases s with
    | f b => cases b <;> decide
    | X k | Y k => cases k with
      | reserve b => cases b <;> decide
      | _ => decide
    | _ => decide
  | prim i b | aux i b =>
    change 0 ≤ halfU b ∧ halfU b < 20000
    cases b <;> decide

private theorem bits (s : Name w) : 0 ≤ tint w par s ∧ tint w par s ≤ 1 := by
  cases s with
  | fixed s => cases s <;> simp [tint,combine,par,piData]
  | prim i b | aux i b => cases b <;> simp [tint,combine,par,halfPi]

def layout : Layout (Name w) where
  last := last w
  pos := position w
  inject := ordinal_inj w
  top := ordinal_top w
  t := clock w
  u := tint w phase
  bit := tint w par
  ub := phases w
  bb := bits w

def time (m : Site w) : Int := evalAt (clock w) m
def addr (m : Site w) : Int := evalAt (layout w).address m
def removal : Int := (layout w).address (.fixed .d)

theorem addr_time (m : Site w) (h : legal m) :
    -(layout w).tick < 100*(addr w m - (layout w).tick * time w m) ∧
      100*(addr w m - (layout w).tick * time w m) < (layout w).tick :=
  (layout w).time_error ((markNorm m h).inc (by decide))

private theorem lane_floor (k : Kind) (r : Role) :
    laneBase k r tData ≤ laneBase k r (tExact w) := by
  cases r with
  | fixed s =>
    cases s with
    | master => cases k <;> exact Int.le_refl _
    | final => cases k <;> simp [laneBase,tExact,tData,n₀] <;> omega
    | reserve b => cases k <;> simp [laneBase,tExact,tData,n₀] <;> omega
  | _ => cases k <;> exact Int.le_refl _

private theorem core_floor (t : Shape) : core t tData ≤ core t (tExact w) := by
  cases t with
  | lane k r => exact lane_floor w k r
  | sum b i =>
    have h₁ := lane_floor w .T (firstInput i)
    have h₂ := lane_floor w .T .aux
    cases b <;> simp only [core,tExact] <;> omega
  | Z => simp [core,tExact,tData,n₀];omega
  | E i => have := lane_floor w .T (.fixed (.reserve i));simp only [core,tExact];omega
  | O i => have := lane_floor w .U (.fixed (.reserve i));simp only [core,tExact];omega
  | _ => exact Int.le_refl _

private theorem ready_info (t : Shape) (h : ready t = true) :
    core t (tExact w) = core t tData ∧ pSlot t = none ∧ aSlot t = none := by
  cases t with
  | lane k r =>
    cases r with
    | fixed p =>
      cases p with
      | master => cases k <;> simp [ready,single,pSlot,aSlot] at h ⊢ <;> rfl
      | _ => cases k <;> simp [ready,single] at h
    | _ => cases k <;> simp [ready,single] at h
  | sum b i | E i | O i => simp [ready,single] at h
  | Z => simp [ready,single] at h
  | _ => exact ⟨rfl,rfl,rfl⟩

private theorem p_floor (i : Option (P w × Bool)) :
    score i (fun _ => start.prim) ≤ score i (fun j => regularT (pNum w j)) := by
  cases i with
  | none => simp [score]
  | some i => rcases i with ⟨i,b⟩; cases b <;> simp [start,score,regularT] <;> omega

private theorem a_floor (i : Option (A w × Bool)) :
    score i (fun _ => start.aux) ≤ score i (fun j => regularT (aNum w j)) := by
  cases i with
  | none => simp [score]
  | some i => rcases i with ⟨i,b⟩; cases b <;> simp [start,score,regularT,aNum] <;> omega

theorem time_lower (m : Site w) (h : legal m) : paint start m.tag ≤ time w m := by
  rw [←paint_value start m h]
  have p := p_floor w m.primary
  have a := a_floor w m.auxiliary
  have c := core_floor w m.tag
  unfold time clock
  rw [evalAt_combine]
  unfold value
  exact Int.add_le_add (Int.add_le_add c p) a

theorem time_fixed (m : Site w) (h : legal m) (hr : ready m.tag = true) :
    time w m = paint start m.tag := by
  obtain ⟨hc,hp,ha⟩ := ready_info w m.tag hr
  rw [←paint_value start m h]
  have p := h.1.trans hp
  have a := h.2.trans ha
  simp at p a
  unfold time clock
  rw [evalAt_combine]
  unfold value
  rw [hc,p,a]
  simp only [score,start]

private theorem clock_bounds (s : Name w) :
    -(150000 + 20000*(w:Int)) ≤ clock w s ∧ clock w s ≤ 150000 + 20000*(w:Int) := by
  cases s with
  | fixed s =>
    change -(150000+20000*(w:Int)) ≤ tExact w s ∧ tExact w s ≤ 150000+20000*(w:Int)
    cases s with
    | X k | Y k => cases k with
      | reserve b => cases b <;> simp [tExact,n₀] <;> omega
      | _ => simp [tExact,tData,n₀] <;> omega
    | f b => cases b <;> simp [tExact,tData] <;> omega
    | _ => simp [tExact,tData] <;> omega
  | prim i b =>
    cases b <;> simp [clock,combine,regularT,pNum] <;> split <;> omega
  | aux i b =>
    cases b <;> simp [clock,combine,regularT,aNum] <;> omega

theorem time_upper (m : Site w) (h : legal m) :
    time w m < 1000000 * ((11+2*(w:Int))+5) := by
  have g := (markNorm m h).bound (clock w) (150000+20000*(w:Int)) (by omega) (clock_bounds w)
  unfold time
  omega

end Octal.Binary.Short.Board.Literal
