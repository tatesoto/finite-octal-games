import ShortReal

/-! Exact identities on the *physical* columns. Offsets by an even or
    odd number of pages are arbitrary. -/
namespace Octal.Binary.Short.Board.Literal

variable (w : Nat)

def col := column (layout w).R

theorem translate_col (x k : Int) : col w (x+k*(layout w).R)=col w x := by
  unfold col column
  rw [show x+k*(layout w).R-1=x-1+k*(layout w).R by omega,
    Int.add_mul_emod_self_right]

theorem same_col {x y k j : Int} (h : x+k*(layout w).R=y+j*(layout w).R) :
    col w x = col w y := by rw [←translate_col w x k,h,translate_col]

theorem col_value (x y : Site w) (hx : legal x) (hy : legal y)
    (h : col w (addr w x) = col w (addr w y)) : SameMark x y := by
  have e := (layout w).column_equal
    ((markNorm x hx).inc (by decide)) ((markNorm y hy).inc (by decide)) h
  exact fun v p a => e (combine v p a)

theorem column_inj (x y : Site w) (hx : legal x) (hy : legal y)
    (nx : x.tag ≠ .N) (ny : y.tag ≠ .N)
    (h : col w (addr w x) = col w (addr w y)) : x=y := by
  obtain ⟨e,p,a⟩ := mark_unique hx hy (col_value w x y hx hy h)
  have clean (r : Shape) (hr : r ≠ .N) : physical r = r := by
    cases r <;> first | rfl | contradiction
  rw [clean _ nx,clean _ ny] at e
  exact row_eq e p a

theorem mark_clash (x y : Site w) (hx : legal x) (hy : legal y) (k δ : Int)
    (l : -(100*(layout w).R) ≤ δ) (u : δ ≤ 100*(layout w).R)
    (h : addr w x - addr w y = (layout w).C*k+δ) :
    physical x.tag = physical y.tag ∧ x.primary = y.primary ∧ x.auxiliary = y.auxiliary := by
  have e := (layout w).separate_block
    (((markNorm x hx).minus (markNorm y hy)).inc (by decide)) k δ l u h
  exact mark_unique hx hy (fun v p a => Int.eq_of_sub_eq_zero (e (combine v p a)))

theorem mark_away (x : Site w) (hx : legal x) :
    4 < col w (addr w x) := by
  have hp : marked 0 = false := by decide +kernel
  have hn : ¬ ∀v, evalAt v x = 0 := by
    intro h
    have g := h (combine probe.fixed (fun _ => probe.prim) (fun _ => probe.aux))
    rw [evalAt_combine,paint_value probe x hx] at g
    have k := mark_ok x.tag
    rw [g,hp] at k
    cases k
  have o := (layout w).col_away ((markNorm x hx).inc (by decide)) hn
  have hr := (layout w).rpos
  have hm := Int.emod_nonneg (addr w x-1) (Int.ne_of_gt hr)
  unfold col column addr at *
  omega

theorem mark_parity (x : Site w) (hx : legal x) :
    addr w x % 2 = paint par x.tag % 2 := by
  have h := (layout w).parity ((markNorm x hx).inc (by decide))
  rw [show (layout w).bit = tint w par by rfl,tint,evalAt_combine,paint_value par x hx] at h
  exact h

theorem exact_wire (s t x y : Site w) (hs : legal s) (ht : legal t)
    (hx : legal x) (hy : legal y) (v : wire s.tag t.tag=true)
    (h : col w (addr w t - addr w s) = col w (addr w y - addr w x)) :
    s=x ∧ t=y := by
  have e := (layout w).column_equal
    (((markNorm t ht).minus (markNorm s hs)).inc (by decide))
    (((markNorm y hy).minus (markNorm x hx)).inc (by decide)) h
  exact unique_wire hs ht hx hy v (fun f p a => e (combine f p a))

theorem wire_odd (s t : Site w) (hs : legal s) (ht : legal t)
    (v : wire s.tag t.tag=true) (j : Int) :
    (addr w t - addr w s + j*(layout w).R) % 2 = 1 := by
  have u := (wire_info v).1
  have x := mark_parity w s hs
  have y := mark_parity w t ht
  have z : j*(layout w).R%2=0 := by
    rw [Int.mul_emod,(layout w).r_even,Int.mul_zero];decide
  omega

theorem pair_col (x y z : Site w) (hx : legal x) (hy : legal y) (hz : legal z) :
    col w (addr w x + addr w y + removal w) = col w (addr w z) ↔ FormalJoin x y z := by
  rw [←exact_pair hx hy hz]
  constructor
  · intro h
    have e := (layout w).column_equal (requestNorm .pair hx hy)
      ((markNorm z hz).inc (by decide)) h
    exact fun v p a => e (combine v p a)
  · intro h
    have e := h (fun s => (layout w).address (.fixed s))
      (fun i b => (layout w).address (.prim i b)) (fun j b => (layout w).address (.aux j b))
    exact congrArg (col w) e

theorem partner_col (x y z : Site w) (hx : legal x) (hy : legal y) (hz : legal z) :
    col w (addr w x - addr w y - removal w) = col w (addr w z) ↔ FormalJoin y z x := by
  rw [←exact_partner hx hy hz]
  constructor
  · intro h
    have e := (layout w).column_equal (requestNorm .partner hx hy)
      ((markNorm z hz).inc (by decide)) h
    exact fun v p a => e (combine v p a)
  · intro h
    have e := h (fun s => (layout w).address (.fixed s))
      (fun i b => (layout w).address (.prim i b)) (fun j b => (layout w).address (.aux j b))
    exact congrArg (col w) e

theorem partner_unmarked (x y z : Site w) (hx : legal x) (hy : legal y) (hz : legal z)
    (s : Nat) (h : (y.tag,s) ∈ witness x.tag) :
    col w (addr w x - addr w y - removal w) ≠ col w (addr w z) := by
  intro e
  exact witness_safe hx hy hz h
    ((exact_partner hx hy hz).mpr ((partner_col w x y z hx hy hz).mp e))

theorem dormant_unmarked (x y z : Site w) (hx : legal x) (hy : legal y) (hz : legal z)
    (dx : dormant x.tag = true) (dy : dormant y.tag = true) :
    col w (addr w x - addr w y - removal w) ≠ col w (addr w z) := by
  intro e
  exact dormant_safe hx hy hz dx dy
    ((exact_partner hx hy hz).mpr ((partner_col w x y z hx hy hz).mp e))

theorem mixed_hits (x y z : Site w) (hx : legal x) (hy : legal y) (hz : legal z)
    (h : testMixed x.tag y.tag=true)
    (e : col w (addr w x - addr w y - removal w) = col w (addr w z)) :
    ∃ t, (protects x.tag y.tag <|> safeLow x.tag y.tag) = some t ∧
      physical t = physical z.tag :=
  mixed_safe hx hy hz h
    ((exact_partner hx hy hz).mpr ((partner_col w x y z hx hy hz).mp e))

end Octal.Binary.Short.Board.Literal
