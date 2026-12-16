import MovingProgression

/-! Exact criterion for adding either lower bit to a terminal 4.
No condition on the earlier digits is needed. A failed test is a
concrete witness that at least one SG term has changed. -/
namespace Moving.Inert
open StopOctal WordCode

abbrev RulesAt (U : OctalWord) (r : Nat) (b : Fin 8) := parse (slot U r b)
abbrev Source (U : OctalWord) (r : Nat) := game (RulesAt U r 4)

variable {U : OctalWord} {r : Nat} {b : Fin 8}

theorem at_end (hr : U.length<r) (b : Fin 8) (k : Nat) :
    allow (RulesAt U r b) k r ↔ b.val.testBit k=true := by
  let t := U ++ List.replicate (r-U.length-1) 0
  have ht : t.length+1=r := by simp only [t,List.length_append,List.length_replicate];omega
  have sz : (RulesAt U r b).width=r := slot_width hr _
  have last : (RulesAt U r b).digit r=b.val := by
    change (if r=0 then 0 else (((t++[b])[r-1]?).getD 0).val)=_
    rw [ite_eq_right (show r≠0 by omega),show r-1=t.length by omega,
      List.getElem?_append_right (Nat.le_refl _),Nat.sub_self]
    rfl
  rw [allow,sz,last]
  exact ⟨fun e => e.2.2,fun e => ⟨by omega,Nat.le_refl _,e⟩⟩

theorem off_end (hr : U.length<r) (b : Fin 8) (k : Nat) {d : Nat} (hd : d≠r) :
    allow (RulesAt U r b) k d ↔ allow (RulesAt U r 4) k d := by
  have sz (a : Fin 8) : (RulesAt U r a).width=r := slot_width hr _
  rw [allow,allow,sz,sz]
  apply and_congr_right
  intro hl
  apply and_congr_right
  intro hu
  let t := U ++ List.replicate (r-U.length-1) 0
  have ht : t.length+1=r := by simp only [t,List.length_append,List.length_replicate];omega
  have he (a : Fin 8) : (RulesAt U r a).digit d=((t[d-1]?).getD 0).val := by
    change (if d=0 then 0 else (((t++[a])[d-1]?).getD 0).val)=_
    rw [ite_eq_right (show d≠0 by omega),List.getElem?_append_left (show d-1<t.length by omega)]
  rw [he,he]

theorem extends_bits (hr : U.length<r) (hb : 4≤b.val) (k d : Nat) (hk : k<3) :
    allow (RulesAt U r 4) k d → allow (RulesAt U r b) k d := by
  by_cases e : d=r
  · rw [e,at_end hr,at_end hr]
    have test : ∀ b : Fin 8, 4≤b.val → ∀ k : Fin 3, (4:Nat).testBit k.val=true →
        b.val.testBit k.val=true := by decide
    exact test b hb ⟨k,hk⟩
  · exact (off_end hr b k e).mpr

def Safe (U : OctalWord) (r : Nat) (b : Fin 8) :=
  (b.val.testBit 0=true → Source U r r ≠ 0) ∧
  (b.val.testBit 1=true → ∀ n, 0<n → Source U r (n+r) ≠ Source U r n)

theorem terminal_iff (hr : U.length<r) (hb : 4≤b.val) :
    game (RulesAt U r b)=Source U r ↔ Safe U r b := by
  constructor
  · intro e
    have hm (n : Nat) : ¬MoveValue (RulesAt U r b) (Source U r) n (Source U r n) := by
      rw [←e]
      exact (game_spec _ _).1
    exact ⟨fun h eq => hm r (.inl ⟨(at_end hr _ _).mpr h,eq⟩),
      fun h n hn eq => hm (n+r) (.inr (.inl ⟨r,(at_end hr _ _).mpr h,by omega,
        by rw [Nat.add_sub_cancel];exact eq⟩))⟩
  · intro h
    symm
    apply funext
    apply game_unique
    intro n
    have e := game_spec (RulesAt U r 4) n
    have ext := extends_bits hr hb
    constructor
    · rintro (⟨hn,he⟩|⟨d,hd,hn,he⟩|⟨d,x,y,hd,hx,hy,he,hv⟩)
      · by_cases q : n=r
        · subst n; exact h.1 ((at_end hr _ _).mp hn) he
        · exact e.1 (.inl ⟨(off_end hr _ _ q).mp hn,he⟩)
      · by_cases q : d=r
        · subst d
          exact h.2 ((at_end hr _ _).mp hd) (n-r) (by omega)
            (by rw [Nat.sub_add_cancel (by omega)];exact he)
        · exact e.1 (.inr (.inl ⟨d,(off_end hr _ _ q).mp hd,hn,he⟩))
      · have h2 : allow (RulesAt U r 4) 2 d := by
          by_cases q : d=r
          · rw [q,at_end hr];decide
          · exact (off_end hr _ _ q).mp hd
        exact e.1 (.inr (.inr ⟨d,x,y,h2,hx,hy,he,hv⟩))
    · intro v hv
      rcases e.2 v hv with ⟨hn,he⟩|⟨d,hd,hn,he⟩|⟨d,x,y,hd,hx,hy,he,hv⟩
      · exact .inl ⟨ext 0 _ (by decide) hn,he⟩
      · exact .inr (.inl ⟨d,ext 1 _ (by decide) hd,hn,he⟩)
      · exact .inr (.inr ⟨d,x,y,ext 2 _ (by decide) hd,hx,hy,he,hv⟩)

theorem all_iff (hr : U.length<r) :
    (∀ b : Fin 8, 4≤b.val → game (RulesAt U r b)=Source U r) ↔
      ∀ n, Source U r (n+r) ≠ Source U r n := by
  constructor
  · intro h n
    have e := (terminal_iff hr (by decide : 4≤(7:Fin 8).val)).mp (h 7 (by decide))
    cases n with
    | zero => simpa only [Nat.zero_add,Source,game_zero] using e.1 (by decide)
    | succ n => exact e.2 (by decide) _ (Nat.succ_pos _)
  · intro h b hb
    apply (terminal_iff hr hb).mpr
    refine ⟨fun _ => ?_,fun _ n _ => h n⟩
    simpa only [Nat.zero_add,Source,game_zero] using h 0

/-- A geometric sufficient condition. No separate check for the
whole-removal bit is necessary: the n=0 comparison includes it. -/
structure Isolated (g : Nat → Nat) (r : Nat) where
  R : Nat
  d : Nat
  H : Nat → Prop
  odd : r%2=1
  phase : r%R=d%R
  parity : ∀ n, g n<4 → g n%2=n%2
  marked : ∀ n, 4≤g n → H (n%R)
  apart : ∀ j, H j → ¬H ((j+d)%R)

theorem Isolated.shifts {g : Nat → Nat} (h : Isolated g r) (n : Nat) :
    g (n+r) ≠ g n := by
  intro he
  by_cases low : g n<4
  · have hu := h.parity (n+r) (by omega)
    have hn := h.parity n low
    have := h.odd
    omega
  · have hh := h.marked (n+r) (by omega)
    have eq : (n+r)%h.R=(n%h.R+h.d)%h.R := by
      rw [Nat.add_mod n r,h.phase,Nat.add_mod (n%h.R) h.d,Nat.mod_mod]
    exact h.apart _ (h.marked n (by omega)) (eq ▸ hh)

theorem inert (hr : U.length<r) (h : Isolated (Source U r) r) :
    ∀ b : Fin 8, 4≤b.val → game (RulesAt U r b)=Source U r :=
  (all_iff hr).mpr h.shifts

end Moving.Inert
