import XSim

set_option autoImplicit false

/-! Uniform compilation of multihead transducers, including exact
termination, output, time overhead, and a common logarithmic set
containing *all* work addresses touched in the run. -/
namespace FixedOctal.OneHead
open StopOctal Steps Listed FixedOctal Bits

variable {H : Nat} {B : Stream.Block H} {f : Word → Word}

def blank (H : Nat) : Stream.Mem H := ⟨fun _ => 0,[]⟩

def result (B : Stream.Block H) (out : Word) : State (compile B) :=
  (.inl none,⟨fun _ => tape [] [],0,out⟩)

theorem result_halt (B : Stream.Block H) (w x : Word) :
    step (compile B) w (result B x) = none := rfl

theorem exact_run (w x : Word) {t : Nat}
    (h : iter (Stream.step B w) (Stream.start B (blank H)) t =
     some (Stream.finish B (Stream.mark (blank H) x))) :
    Run B w (initial (compile B)) (result B x) (t*macroTime w) := by
  have h0 : Encodes w (blank H) (initial (compile B)).2 :=
    ⟨rfl,rfl,fun _ => Nat.zero_le _,fun _ => ⟨[],trivial,rfl,rfl⟩⟩
  obtain ⟨⟨work,pos,out⟩,enc,run⟩ := simulate h0 h
  have emp : work=fun _ => tape [] [] := by
    funext i
    obtain ⟨r,hr,er,ey⟩ := enc.tracks i
    obtain rfl := number_zero hr er
    exact ey
  have ep : pos=0 := enc.beginPos
  have eo : out=x := enc.output
  subst work pos out
  exact run

/-- The set of permissible work cells is independent of the time
instant. Positions 0 through logWidth w, inclusive, are allowed. -/
def cells (H : Nat) (w : Word) : List (Fin H × Nat) :=
  (List.finRange H).flatMap fun h => (List.range (logWidth w+1)).map (h,·)

theorem cells_count (H : Nat) (w : Word) :
    (cells H w).length = H * (logWidth w+1) := by
  have aux (hs : List (Fin H)) :
    (hs.flatMap fun h => (List.range (logWidth w+1)).map (h,·)).length =
      hs.length * (logWidth w+1) := by
    induction hs with
    | nil => simp
    | cons i hs ih =>
      simp only [List.flatMap_cons,List.length_append,List.length_map,
        List.length_range,List.length_cons,ih,Nat.succ_mul]
      omega
  simpa [cells] using aux (List.finRange H)

theorem spaces (B : Stream.Block H) (w x : Word) {T : Nat}
    (r : Run B w (initial (compile B)) (result B x) T) :
    ∀ i s, iter (step (compile B) w) (initial (compile B)) i = some s →
      Safe (logWidth w) (compile B) s :=
  r.complete (by intro h; exact Nat.zero_le _) (result_halt B w x)

theorem footprint (B : Stream.Block H) (w x : Word) {T : Nat}
    (r : Run B w (initial (compile B)) (result B x) T) :
    2 * (cells H w).length ≤ (4*H) * logWidth w ∧
    ∀ i s, iter (step (compile B) w) (initial (compile B)) i = some s →
      ∀ h : Fin H, (h,(s.2.work h).past.length) ∈ cells H w := by
  constructor
  · rw [cells_count,←Nat.mul_assoc]
    have a := Nat.mul_le_mul_left (2*H) (by unfold logWidth; omega :
      logWidth w+1 ≤ 2*logWidth w)
    rw [←Nat.mul_assoc,show 2*H*2=4*H by omega] at a
    exact a
  · intro i s hi h
    have e := spaces B w x r i s hi h
    apply List.mem_flatMap.mpr
    refine ⟨h,List.mem_finRange h,List.mem_map.mpr ⟨_,List.mem_range.mpr ?_,rfl⟩⟩
    exact Nat.lt_succ_of_le e

theorem compiled_run (h : Stream.Prints 0 B f) (w : Word) :
    ∃ t, Run B w (initial (compile B)) (result B (f w)) (t * macroTime w) := by
  obtain ⟨t,ht⟩ := h w (blank H) (fun _ _ => rfl)
  exact ⟨t,exact_run w _ ht⟩

theorem of_prints (h : Stream.Prints 0 B f) : LogSpace f := by
  refine ⟨H,compile B,2,?_⟩
  intro w
  obtain ⟨t,ht⟩ := compiled_run h w
  constructor
  · obtain ⟨n,_,e,_⟩ := ht
    exact ⟨n,result B (f w),e,rfl,rfl⟩
  · intro i s hi k
    have e := spaces B w (f w) ht i s hi k
    unfold logWidth at *
    omega

end FixedOctal.OneHead
