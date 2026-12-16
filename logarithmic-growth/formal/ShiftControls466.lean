import ShiftRules466

/-! Moving the two splitting digits of the 466-place game.
    Controls use a finite set of representative windows, with a proof
    of transfer for every admissible parameter. ShiftLoss466 discharges
    Early and LateLoss using the all-size formula for the full game. -/

namespace Shift466.Controls
open StopOctal
open Small466 (B Bcongr initial U Ubd Obd one low_eq)
set_option maxHeartbeats 4000000
set_option maxRecDepth 30000

/-- The list xs contains the unshifted amounts. -/
def moved (s : Nat) (xs : List Nat) := variant s (xs.map (·+s))
abbrev Subset (xs : List Nat) := ∀ h ∈ xs, h ∈ Small466.two

theorem bits (s : Nat) {xs : List Nat} (hxs : Subset xs) (n : Nat) :
    (allow (moved s xs) 0 n ↔ n ∈ allOut s) ∧
    (allow (moved s xs) 1 n ↔ n ∈ one) ∧
    (allow (moved s xs) 2 n ↔ ∃ h ∈ xs, h+s=n) := by
  have e : ∀ x y z, (Small466.encode x y z).testBit 0 = x ∧
    (Small466.encode x y z).testBit 1 = y ∧ (Small466.encode x y z).testBit 2 = z :=
    by decide +kernel
  have h0 : n ∈ allOut s → 0 < n ∧ n ≤ 466+s := by simp [allOut]; omega
  have h1 : n ∈ one → 0 < n ∧ n ≤ 466+s := by intro h; have := Obd _ h; omega
  have h2 : (∃ h ∈ xs, h+s=n) → 0 < n ∧ n ≤ 466+s := by
    rintro ⟨h,hh,rfl⟩
    have := hxs h hh
    simp [Small466.two,Small466.shift] at this
    omega
  simp only [allow,moved,variant,(e _ _ _).1,(e _ _ _).2.1,(e _ _ _).2.2,
    decide_eq_true_eq,List.mem_map]
  exact ⟨⟨fun h => h.2.2,fun h => ⟨(h0 h).1,(h0 h).2,h⟩⟩,
         ⟨fun h => h.2.2,fun h => ⟨(h1 h).1,(h1 h).2,h⟩⟩,
         ⟨fun h => h.2.2,fun h => ⟨(h2 h).1,(h2 h).2,h⟩⟩⟩

theorem background {n : Nat} (hn : 202<n) : initial n = B (n+199) := by
  have hu : n+199 ∉ U := by intro h; have := Ubd _ h; omega
  simp [initial,show n≠0 by omega,hu,low_eq (show 209<n+199 by omega)]

theorem init_congr {n k : Nat} (hn : 202<n) (hk : 202<k) (h : n%64 = k%64) :
    initial n = initial k := by
  rw [background hn,background hk]
  exact Bcongr (by omega)


def shadowWord (s n : Nat) :=
  if n=460+s ∨ n=462+s ∨ n=466+s then 4 else initial n

private def rep (s n : Nat) :=
  if n<320 then n else if n<460+s then 320+n%64 else
  if n<576+s then n-s else 576+n%64

private theorem rep_spec {s : Nat} (hs : s%64=0) (n : Nat) :
    rep s n<640 ∧ (rep s n=n ∨ (320≤rep s n ∧ 320≤n ∧ rep s n%64=n%64)) ∧
    (∀ d, d≤96 → (n-d=460+s ∨ n-d=462+s ∨ n-d=466+s ↔
                      rep s n-d=460 ∨ rep s n-d=462 ∨ rep s n-d=466)) := by
  unfold rep
  repeat' split
  all_goals refine ⟨by omega,by omega,?_⟩ <;> intro d hd <;> omega

private def front : List Nat := [1,2,3,6,7,10,16,24,26,34,38,42,68,194,198,202]

private theorem hit {s : Nat} (hs : s%64=0) (n : Nat) :
    n∈allOut s ↔ rep s n∈Small466.allOut := by
  change n ∈ front ++ [460+s,462+s,466+s] ↔ rep s n ∈ front ++ [460,462,466]
  simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false]
  apply or_congr
  · have hb : ∀ h∈front, h≤202 := by decide +kernel
    rcases (rep_spec hs n).2.1 with he|⟨_,_,_⟩
    · rw [he]
    exact iff_of_false (fun h => by have := hb _ h;omega) (fun h => by have := hb _ h;omega)
  · exact (rep_spec hs n).2.2 0 (by decide)

private theorem copy {s : Nat} (hs : s%64=0) (n d : Nat) (hd : d≤96) :
    shadowWord s (n-d) = shadowWord 0 (rep s n-d) := by
  have h := (rep_spec hs n).2.2 d hd
  unfold shadowWord
  simp only [Nat.add_zero,h]
  split
  · rfl
  rcases (rep_spec hs n).2.1 with e|⟨_,_,_⟩
  · rw [e]
  exact init_congr (by omega) (by omega) (by omega)

private def simple (n : Nat) : List Nat :=
  oneIf (n ∈ Small466.allOut) (fun _ => 0) ++
    one.flatMap (fun h => oneIf (h<n) (fun _ => shadowWord 0 (n-h)))

private theorem simple_table : ∀ n ∈ List.range 640,
    mex (simple n)=shadowWord 0 n ∧ shadowWord 0 n≤5 := by decide +kernel

theorem shadow_mex {s : Nat} (hs : s%64=0) (n : Nat) :
    IsMex (MoveValue (variant s []) (shadowWord s) n) (shadowWord s n) ∧ shadowWord s n≤5 := by
  have hs0 : Subset [] := by simp [Subset]
  have q := copy hs n 0 (by decide)
  simp only [Nat.sub_zero] at q
  have cert := simple_table (rep s n) (List.mem_range.mpr (rep_spec hs n).1)
  have h := mex_correct (simple (rep s n))
  rw [cert.1,←q] at h
  refine ⟨h.convert ?_,by rw [q];exact cert.2⟩
  intro z
  change z ∈ simple (rep s n) ↔ MoveValue (moved s []) (shadowWord s) n z
  simp only [simple,List.mem_append,List.mem_flatMap,mem_oneIf,MoveValue,
    (bits s hs0 _).1,(bits s hs0 _).2.1,(bits s hs0 _).2.2,hit hs,
    List.not_mem_nil,false_and,exists_false,or_false]
  apply or_congr Iff.rfl
  have w := (rep_spec hs n).2.1
  constructor
  · rintro ⟨d,hd,_,e⟩
    have := Obd _ hd
    exact ⟨d,hd,by omega,e.trans (copy hs n d this.2).symm⟩
  · rintro ⟨d,hd,_,e⟩
    have := Obd _ hd
    exact ⟨d,hd,by omega,e.trans (copy hs n d this.2)⟩

theorem shadow {s : Nat} (hs : s%64=0) (n : Nat) :
    game (variant s []) n = shadowWord s n :=
  (game_unique _ _ (fun m => (shadow_mex hs m).1) n).symm

theorem max_five {s : Nat} (hs : s%64=0) :
    (∀ n, game (variant s []) n≤5) ∧ game (variant s []) 194=5 := by
  simp only [shadow hs]
  refine ⟨fun n => (shadow_mex hs n).2,?_⟩
  rw [shadowWord,ite_eq_right (by omega)]
  decide +kernel

def Early (s : Nat) := ∀ n, n<460+s → game (rules s) n=initial n
def LateLoss (s : Nat) := ∀ n, 460+s≤n →
  (game (rules s) n=0 ↔ B (n+199)=0 ∧ n≠460+s ∧ n≠462+s ∧ n≠466+s)

theorem unchanged {s : Nat} (hs : s%64=0) (pre : Early s) (late : LateLoss s) (n : Nat) :
    NormalPlay.losing (variant s []) [n] ↔ NormalPlay.losing (rules s) [n] := by
  simp only [NormalPlay.single,shadow hs,shadowWord]
  by_cases h : n<460+s
  · rw [pre _ h,ite_eq_right (by omega)]
  rw [late _ (by omega),background (by omega)]
  split <;> omega

def sing (s h n : Nat) :=
  if n<460+s then initial n else
    let xs : List Nat := if h=199 then [8,5,8,1,2,8] else [4,1,8,1,2,5]
    (xs[n-(460+s)]?).getD 0

theorem sandwich {s : Nat} (hs : s%64=0) (pre : Early s)
    {h n : Nat} (hh : h∈Small466.two) (hn : n<460+s) :
    IsMex (MoveValue (variant s [h+s]) (sing s h) n) (sing s h n) := by
  have under (j : Nat) (hj : j≤n) : sing s h j=shadowWord s j := by
    rw [sing,ite_eq_left (by omega),shadowWord,ite_eq_right (by omega)]
  have over (j : Nat) (hj : j≤n) : sing s h j=game (rules s) j := by
    rw [sing,ite_eq_left (by omega),pre j (by omega)]
  have maxs : Subset Small466.two := fun _ h => h
  have mids : Subset [h] := by simpa [Subset] using hh
  have mins : Subset [] := by simp [Subset]
  change IsMex (MoveValue (moved s [h]) (sing s h) n) (sing s h n)
  constructor
  · intro a
    have b := (move_congr _ _ _ n (fun j hj => over j (by omega)) _).mp a
    rw [over n (by omega)] at b
    apply (game_spec (rules s) n).1
    change MoveValue (moved s Small466.two) (game (rules s)) n (game (rules s) n)
    simp only [MoveValue,(bits s mids _).1,(bits s mids _).2.1,(bits s mids _).2.2] at b
    simp only [MoveValue,(bits s maxs _).1,(bits s maxs _).2.1,(bits s maxs _).2.2]
    rcases b with u|v|⟨d,x,y,⟨k,hk,e⟩,q⟩
    · exact .inl u
    · exact .inr (.inl v)
    · exact .inr (.inr ⟨d,x,y,⟨k,mids _ hk,e⟩,q⟩)
  · intro w hw
    rw [under _ (by omega)] at hw
    have a : MoveValue (moved s []) (shadowWord s) n w := (shadow_mex hs _).1.2 w hw
    have b := (move_congr _ _ _ n (fun j hj => (under j (by omega)).symm) _).mp a
    simp only [MoveValue,(bits s mins _).1,(bits s mins _).2.1,(bits s mins _).2.2,
      List.not_mem_nil,false_and,exists_false,or_false] at b
    simp only [MoveValue,(bits s mids _).1,(bits s mids _).2.1,(bits s mids _).2.2]
    exact b.elim Or.inl (fun a => .inr (.inl a))

private def short (h n : Nat) : List Nat :=
  oneIf (n ∈ Small466.allOut) (fun _ => 0) ++
  (one.map (fun d => sing 0 h (n-d))) ++
  ((List.range (n-h)).flatMap fun x =>
    oneIf (0<x) (fun _ => initial x ^^^ initial (n-h-x)))

private theorem short_table : ∀ h ∈ Small466.two, ∀ i ∈ List.range 6,
    mex (short h (460+i))=sing 0 h (460+i) := by decide +kernel

private theorem sing_trans {s : Nat} (hs : s%64=0) (h n : Nat) (hn : 202<n) :
    sing s h (n+s)=sing 0 h n := by
  unfold sing
  simp only [Nat.add_zero,Nat.add_lt_add_iff_right,Nat.add_sub_add_right]
  split
  · exact init_congr (by omega) hn (by omega)
  rfl

private theorem window_take {s n : Nat} (hn : 460≤n) :
    n∈Small466.allOut ↔ n+s∈allOut s := by
  let start : List Nat := [1,2,3,6,7,10,16,24,26,34,38,42,68,194,198,202]
  have hb : ∀ k∈start, k≤202 := by decide +kernel
  change n∈start ++ [460,462,466] ↔ n+s∈start ++ [460+s,462+s,466+s]
  have he : n∉start := fun e => by have := hb _ e; omega
  have he' : n+s∉start := fun e => by have := hb _ e; omega
  simp only [List.mem_append,he,he',false_or,List.mem_cons,List.not_mem_nil,
    Nat.add_right_cancel_iff]

private theorem window {s : Nat} (hs : s%64=0) {h n : Nat} (hh : h∈Small466.two)
    (lo : 460≤n) (hi : n≤465) :
    IsMex (MoveValue (variant s [h+s]) (sing s h) (n+s)) (sing s h (n+s)) := by
  have hb : 199≤h := by simp [Small466.two,Small466.shift] at hh;omega
  have hxs : Subset [h] := by simpa [Subset] using hh
  have a := short_table h hh (n-460) (List.mem_range.mpr (by omega))
  rw [show 460+(n-460)=n by omega] at a
  have e := mex_correct (short h n)
  rw [a,←sing_trans hs h n (by omega)] at e
  apply e.convert
  intro z
  change z∈short h n ↔ MoveValue (moved s [h]) (sing s h) (n+s) z
  simp only [short,List.mem_append,mem_oneIf,List.mem_map,List.mem_flatMap,List.mem_range,
    MoveValue,(bits s hxs _).1,(bits s hxs _).2.1,(bits s hxs _).2.2,
    window_take (s:=s) lo,List.mem_singleton,exists_eq_left]
  rw [or_assoc]
  apply or_congr Iff.rfl
  apply or_congr
  · constructor
    · rintro ⟨d,hd,ez⟩
      have := Obd _ hd
      refine ⟨d,hd,by omega,?_⟩
      rw [show n+s-d=n-d+s by omega,sing_trans hs _ _ (by omega)]
      exact ez.symm
    · rintro ⟨d,hd,_,ez⟩
      have := Obd _ hd
      refine ⟨d,hd,?_⟩
      rw [show n+s-d=n-d+s by omega,sing_trans hs _ _ (by omega)] at ez
      exact ez.symm
  · have small (x : Nat) (hx : x<460) : sing s h x=initial x := by
      rw [sing,ite_eq_left (by omega)]
    constructor
    · rintro ⟨x,lt,hx,ez⟩
      refine ⟨h+s,x,n-h-x,rfl,hx,by omega,by omega,?_⟩
      rw [small _ (by omega),small _ (by omega)]
      exact ez
    · rintro ⟨_,x,y,rfl,hx,hy,eq,ez⟩
      refine ⟨x,by omega,hx,?_⟩
      rw [small _ (by omega),small _ (by omega)] at ez
      rw [show n-h-x=y by omega]
      exact ez

theorem single_values {s : Nat} (hs : s%64=0) (pre : Early s)
    {h n : Nat} (hh : h∈Small466.two) (hn : n≤465+s) :
    game (variant s [h+s]) n = sing s h n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    have hm : IsMex (MoveValue (variant s [h+s]) (sing s h) n) (sing s h n) := by
      by_cases hp : n<460+s
      · exact sandwich hs pre hh hp
      have a := window hs hh (n:=n-s) (by omega) (by omega)
      rwa [Nat.sub_add_cancel (by omega : s≤n)] at a
    exact (game_spec _ n).unique (hm.convert
      (move_congr _ _ _ _ (fun j hj => (ih j hj (by omega)).symm)))


/-- A common heap distinguishes both one-permission games: either
    862=199+202+461 or 862=203+194+465, with both child values five.
    The large child and split amount each gain s. -/
theorem one_wins {s : Nat} (hs : s%64=0) (pre : Early s) (h : Nat) (hh : h∈Small466.two) :
    ¬NormalPlay.losing (variant s [h+s]) [862+2*s] := by
  have cases : ∀ h ∈ Small466.two, ∃ a ∈ [202,194],
      0<a ∧ 262+h≤465 ∧ 862=h+a+(262+h) ∧ initial a=5 ∧ sing 0 h (262+h)=5 :=
    by decide +kernel
  obtain ⟨a,ha,hp,ht,e,f,g⟩ := cases h hh
  have hb : 199≤h := by simp [Small466.two,Small466.shift] at hh;omega
  have hxs : Subset [h] := by simpa [Subset] using hh
  have ha2 : allow (variant s [h+s]) 2 (h+s) :=
    (bits s hxs _).2.2.mpr ⟨h,by simp,rfl⟩
  simp only [NormalPlay.single]
  intro z
  apply (game_spec (variant s [h+s]) (862+2*s)).1
  refine .inr (.inr ⟨h+s,a,262+h+s,ha2,hp,by omega,by omega,?_⟩)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  have v : sing s h a=initial a := by rw [sing,ite_eq_left (by omega)]
  rw [z,single_values hs pre hh (by omega : a≤465+s),
    single_values hs pre hh (by omega : 262+h+s≤465+s),
    sing_trans hs _ _ (by omega),v,f,g,Nat.xor_self]

theorem both_cases {s : Nat} (hs : s%64=0) (pre : Early s) (late : LateLoss s) :
    NormalPlay.losing (rules s) [862+2*s] ∧
    NormalPlay.losing (variant s []) [862+2*s] ∧
    ¬NormalPlay.losing (variant s [199+s]) [862+2*s] ∧
    ¬NormalPlay.losing (variant s [203+s]) [862+2*s] := by
  have loss : NormalPlay.losing (rules s) [862+2*s] := by
    rw [NormalPlay.single,late _ (by omega)]
    exact ⟨(Bcongr (m:=1061) (by omega)).trans (by decide +kernel),by omega,by omega,by omega⟩
  exact ⟨loss,(unchanged hs pre late _).mpr loss,one_wins hs pre _ (by decide),
    one_wins hs pre _ (by decide)⟩

#print axioms shadow
#print axioms max_five
#print axioms unchanged
#print axioms single_values
#print axioms one_wins
#print axioms both_cases

end Shift466.Controls

