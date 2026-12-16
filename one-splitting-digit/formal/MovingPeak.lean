import MovingTally

/-! Running maxima and a literal finite-check certificate. -/
namespace Moving
open StopOctal Binary WordCode Effective

def estimate (base : Nat) (g : Nat → Nat) (n : Nat) := (g n-base)/4

theorem Height.estimate_sup {base : Nat} {g : Nat → Nat} {u : Count}
    (h : Height base g u) : Count.sup (estimate base g)=u := by
  apply Count.ext
  intro k
  constructor
  · rintro ⟨n,hn⟩
    obtain ⟨m,hm,h1⟩ := (h (g n)).mp ⟨n,Nat.le_refl _⟩
    unfold estimate at hn
    exact u.down (by omega) hm
  · intro hk
    obtain ⟨n,hn⟩ := (h (base+4*k)).mpr ⟨k,hk,Nat.le_refl _⟩
    exact ⟨n,by unfold estimate;omega⟩

theorem estimate_ready {f : NatFn} (base : Nat) (h : Ready f) :
    Ready (fun w => estimate base (f w)) := by
  intro X C w n hw hn
  apply (Ground.half (Ground.half ((h hw hn).sub (numer C base)))).eq
  intro x
  dsimp only [estimate]
  rw [Nat.div_div_eq_div_mul]

def peak (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => max (peak f n) (f n)

theorem peak_mono (f : Nat → Nat) : Rising (peak f) := by
  intro i j hij
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le hij
  clear hij
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih => rw [←Nat.add_assoc,peak];omega

theorem peak_ready {f : NatFn} (h : Ready f) : Ready (fun w => peak (f w)) := by
  intro X C w n hw hn
  apply Ground.rec_number hn (fun x => peak (f (w x)))
    (fun x i z => if z≤f (w x) i then f (w x) i else z) (numer C 0)
  · intro r _
    have hz : Number (C.extend (prodCode num num) r) (fun y => y.2.2) := current_value C num r
    have h1 := h (hw.lift (prodCode num num) r) (current_count C num r)
    exact Ground.select_nat (hz.le h1) h1 hz
  · intro x i
    rw [peak]
    split <;> omega

def peaks (f : NatFn) (h : Ready f) : Counter :=
  ⟨fun w => peak (f w),peak_ready h,fun _ => rfl,fun _ => peak_mono _⟩

theorem peak_le (f : Nat → Nat) (n : Nat) : (Count.sup f).has (peak f n) := by
  induction n with
  | zero => exact (Count.sup f).zero
  | succ n ih =>
    rw [peak]
    by_cases e : peak f n≤f n
    · exact ⟨n,by omega⟩
    · rw [Nat.max_eq_left (by omega)]
      exact ih

theorem peak_gt (f : Nat → Nat) {n t : Nat} (h : n<t) : f n≤peak f t := by
  have := peak_mono f (show n+1≤t by omega)
  rw [peak] at this
  omega

theorem peak_total {f : NatFn} (h : Ready f) (w : Bits) :
    (peaks f h).total w=Count.sup (f w) := by
  apply Count.ext
  intro k
  constructor
  · rintro ⟨n,hn⟩
    exact (Count.sup _).down hn (peak_le _ n)
  · rintro ⟨n,hn⟩
    exact ⟨n+1,Nat.le_trans hn (peak_gt _ (Nat.lt_succ_self _))⟩

theorem peak_final {f : Nat → Nat} {t p N : Nat} (hp : 0<p)
    (h : PeriodFrom f t p) (hb : t+p≤N) : Count.sup f=Count.of (peak f N) := by
  have all (n : Nat) : f n≤peak f N := by
    induction n using Nat.strongRecOn with
    | ind n ih =>
      by_cases hn : n<N
      · exact peak_gt f hn
      · have e := h (n-p) (by omega)
        rw [Nat.sub_add_cancel (by omega : p≤n)] at e
        rw [←e];exact ih _ (by omega)
  apply Count.ext
  intro k
  exact ⟨fun ⟨n,hn⟩ => Nat.le_trans hn (all n),fun hk =>
    (Count.sup _).down hk (peak_le _ _)⟩

theorem certified {o : OctalWord} {s : Nat} (h : stage o s=true) :
    ∃ t p, t≤s ∧ p≤s ∧ 0<p ∧ PeriodFrom (game (parse o)) t p := by
  simp only [stage,List.any_eq_true,List.mem_range,checkPeriod_iff] at h
  obtain ⟨t,ht,p,hp,_,hpos,he⟩ := h
  exact ⟨t,p,by omega,by omega,hpos,he⟩

theorem cert_peak {o : OctalWord} {s : Nat} (base : Nat) (h : stage o s=true) :
    Count.sup (estimate base (game (parse o)))=
      Count.of (peak (estimate base (game (parse o))) (s+s)) := by
  obtain ⟨t,p,ht,hp,hpos,he⟩ := certified h
  exact peak_final hpos (t:=t)
    (fun n hn => by unfold estimate;rw [he n hn]) (by omega)

end Moving
