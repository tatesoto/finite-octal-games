import ClockCut

/-!
Grid coordinates and exact predecessor reads. The digit argument also covers
coincident exponents and zero coordinates. No computational enumeration.
-/
namespace StopOctal.Grid
open StopOctal.Clocks
open StopOctal.ClockPhase

def site (i j : Nat) : Nat := 16^i+4*16^j

def full (n : Nat) : Prop := ∃ i j, n=site i j

def square (r n : Nat) : Prop := ∃ i j, i≤r ∧ j≤r ∧ n=site i j

def digit (a n : Nat) : Nat := (n/16^a)%16

def bit (i a : Nat) : Nat := if i=a then 1 else 0

theorem site_pos (i j : Nat) : 0<site i j := by
  have hi : 0<(16:Nat)^i := Nat.pow_pos (by decide)
  have hj : 0<(16:Nat)^j := Nat.pow_pos (by decide)
  unfold site
  omega

theorem power_decompose (i a : Nat) :
    ∃ r q : Nat, 16*r≤16^a ∧ 16^i=r+16^a*(bit i a+16*q) := by
  by_cases h : i=a
  · subst i
    exact ⟨0,0,by simp,by simp [bit]⟩
  by_cases hlt : i<a
  · have hie := Nat.pow_le_pow_right (by decide : 0<(16:Nat)) (show i+1≤a from hlt)
    rw [Nat.pow_succ] at hie
    exact ⟨16^i,0,by omega,by simp [bit,h]⟩
  · obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (show a+1≤i by omega)
    refine ⟨0,16^k,by simp,?_⟩
    simp [bit,h]
    rw [hk,Nat.pow_add,Nat.pow_succ,Nat.mul_assoc]

theorem shifted_digit (i j a k : Nat) :
    digit a (site i j + k*16^a) =
      (bit i a+4*bit j a+k)%16 := by
  obtain ⟨r,q,hr,hi⟩ := power_decompose i a
  obtain ⟨s,t,hs,hj⟩ := power_decompose j a
  have hpos : 0<(16:Nat)^a := Nat.pow_pos (by decide)
  have hsmall : r+4*s < 16^a := by omega
  have he : site i j + k*16^a =
      r+4*s + 16^a*((bit i a+4*bit j a+k)+16*(q+4*t)) := by
    unfold site
    rw [hi,hj]
    grind
  unfold digit
  rw [he,Nat.add_mul_div_left _ _ hpos,Nat.div_eq_of_lt hsmall,
    Nat.zero_add,Nat.add_mul_mod_self_left]

theorem site_digit (i j a : Nat) :
    digit a (site i j) = (bit i a+4*bit j a)%16 := by
  simpa using shifted_digit i j a 0

variable {i j u v a n r z : Nat}

theorem bit_bound (i a : Nat) : bit i a ≤ 1 := by
  unfold bit; split <;> decide

theorem site_injective (he : site i j=site u v) : i=u ∧ j=v := by
  have hm := congrArg (digit i) he
  rw [site_digit,site_digit] at hm
  have h1 := bit_bound j i
  have h2 := bit_bound v i
  have hi : i=u := by
    by_cases h : u=i
    · exact h.symm
    have h0 : bit u i = 0 := by simp [bit,h]
    have h3 : bit i i = 1 := by simp [bit]
    omega
  subst u
  unfold site at he
  have hpow : (16:Nat)^j=16^v := by omega
  exact ⟨rfl,(Nat.pow_right_inj (by decide : 1<(16:Nat))).mp hpow⟩

theorem add_horizontal (i j : Nat) : site i j+15*16^i=site (i+1) j := by
  unfold site; rw [Nat.pow_succ]; omega

theorem add_vertical (i j : Nat) : site i j+60*16^j=site i (j+1) := by
  unfold site; rw [Nat.pow_succ]; omega

/-- No spurious horizontal neighbors: the shift exponent must be i. -/
theorem horizontal_iff :
    site i j+15*16^a=site u v ↔ a=i ∧ u=i+1 ∧ v=j := by
  constructor
  · intro h
    have hm := congrArg (digit a) h
    rw [shifted_digit,site_digit] at hm
    have h1 := bit_bound j a
    have h2 := bit_bound u a
    have h3 := bit_bound v a
    have hi : i=a := by
      by_cases hia : i=a
      · exact hia
      have h0 : bit i a = 0 := by simp [bit,hia]
      omega
    subst a
    rw [add_horizontal] at h
    exact ⟨rfl,site_injective h.symm⟩
  · rintro ⟨rfl,rfl,rfl⟩
    exact add_horizontal _ _

/-- No spurious vertical neighbors: the shift exponent must be j. -/
theorem vertical_iff :
    site i j+60*16^a=site u v ↔ a=j ∧ u=i ∧ v=j+1 := by
  constructor
  · intro h
    have hm := congrArg (digit a) h
    rw [shifted_digit,site_digit] at hm
    have h1 := bit_bound i a
    have h2 := bit_bound u a
    have h3 := bit_bound v a
    have hj : j=a := by
      by_cases hja : j=a
      · exact hja
      have h0 : bit j a = 0 := by simp [bit,hja]
      omega
    subst a
    rw [add_vertical] at h
    exact ⟨rfl,site_injective h.symm⟩
  · rintro ⟨rfl,rfl,rfl⟩
    exact add_vertical _ _

def domain (keep : Word) : Word :=
  Sum (First 1 keep p0) (First 1 keep p2)

def xRead (keep B : Word) : Word := Sum B (First 15 keep p0)
def yRead (keep B : Word) : Word := Sum B (First 15 keep p2)

theorem domain_all : domain allOn n ↔ full n := by
  constructor
  · rintro ⟨x,y,_,_,he,hx,hy⟩
    obtain ⟨i,hi⟩ := uninterrupted_first.mp hx
    obtain ⟨j,hj⟩ := uninterrupted_first.mp hy
    exact ⟨i,j,by simpa [site,coeff,hi,hj] using he.symm⟩
  · rintro ⟨i,j,rfl⟩
    have h : 0<(16:Nat)^j := Nat.pow_pos (by decide)
    refine ⟨16^i,4*16^j,Nat.pow_pos (by decide),by omega,rfl,?_,?_⟩
    · exact uninterrupted_first.mpr ⟨i,by simp [coeff]⟩
    · exact uninterrupted_first.mpr ⟨j,by simp [coeff]⟩

theorem domain_square (hl : 16^r≤z) (hu : z≤5*16^r) :
    domain (through z) n ↔ square r n := by
  constructor
  · rintro ⟨x,y,_,_,he,hx,hy⟩
    obtain ⟨i,h1,hi⟩ := (c_first hl hu).mp hx
    obtain ⟨j,h2,hj⟩ := (c_first hl hu).mp hy
    exact ⟨i,j,h1,h2,by simpa [site,coeff,hi,hj] using he.symm⟩
  · rintro ⟨i,j,h1,h2,rfl⟩
    have h : 0<(16:Nat)^j := Nat.pow_pos (by decide)
    refine ⟨16^i,4*16^j,Nat.pow_pos (by decide),by omega,rfl,?_,?_⟩
    · exact (c_first hl hu).mpr ⟨i,h1,by simp [coeff]⟩
    · exact (c_first hl hu).mpr ⟨j,h2,rfl⟩

theorem domain_from_laws {keep : Word} {t : Trace} (hk : Down keep)
    (ht : Laws 1 keep t) (b₁ b₂ : Bool) :
    Sum (t.first p0 b₁) (t.first p2 b₂) n ↔ domain keep n := by
  exact sum_congr (fun m _ => (solve (by decide) (by decide) hk ht m p0 b₁).2.1)
    (fun m _ => (solve (by decide) (by decide) hk ht m p2 b₂).2.1)

theorem reads_from_laws {keep : Word} {t : Trace} (hk : Down keep)
    (ht : Laws 15 keep t) (B : Word) (b : Bool) :
    (Sum B (t.first p0 b) n ↔ xRead keep B n) ∧
    (Sum B (t.first p2 b) n ↔ yRead keep B n) := by
  constructor
  · exact sum_congr (fun _ _ => Iff.rfl)
      (fun m _ => (solve (by decide) (by decide) hk ht m p0 b).2.1)
  · exact sum_congr (fun _ _ => Iff.rfl)
      (fun m _ => (solve (by decide) (by decide) hk ht m p2 b).2.1)

theorem xRead_iff {B keep : Word} (hb : ∀ m, B m → full m) :
    xRead keep B (site i j) ↔
      ∃ a, i=a+1 ∧ keep (15*16^a) ∧ B (site a j) := by
  constructor
  · rintro ⟨x,y,_,_,he,hx,b,⟨⟨k,hk⟩,hkeep⟩,hy⟩
    simp only [coeff,Nat.one_mul] at hy
    obtain ⟨u,v,hsite⟩ := hb x hx
    rw [hsite,hy,hk] at he
    obtain ⟨h1,h2,h3⟩ := horizontal_iff.mp he
    rw [hk] at hkeep
    subst k; subst j; subst x
    exact ⟨_,h2,hkeep,hx⟩
  · rintro ⟨a,rfl,hkeep,hb'⟩
    exact ⟨_,_,site_pos a j,Nat.mul_pos (by decide) (Nat.pow_pos (by decide)),
      add_horizontal a j,hb',⟨_,⟨⟨a,rfl⟩,hkeep⟩,by simp [coeff]⟩⟩

theorem yRead_iff {B keep : Word} (hb : ∀ m, B m → full m) :
    yRead keep B (site i j) ↔
      ∃ a, j=a+1 ∧ keep (15*16^a) ∧ B (site i a) := by
  constructor
  · rintro ⟨x,y,_,_,he,hx,b,⟨⟨k,hk⟩,hkeep⟩,hy⟩
    simp only [coeff] at hy
    obtain ⟨u,v,hsite⟩ := hb x hx
    have h60 : y=60*16^k := by omega
    rw [hsite,h60] at he
    obtain ⟨h1,h2,h3⟩ := vertical_iff.mp he
    rw [hk] at hkeep
    subst k; subst i; subst x
    exact ⟨_,h3,hkeep,hx⟩
  · rintro ⟨a,rfl,hkeep,hb'⟩
    refine ⟨_,_,site_pos i a,Nat.mul_pos (by decide) (Nat.pow_pos (by decide)),
      add_vertical i a,hb',⟨_,⟨⟨a,rfl⟩,hkeep⟩,?_⟩⟩
    simp only [coeff]
    omega

theorem reads_all {B : Word} (hb : ∀ m, B m → full m) :
    (xRead allOn B (site i j) ↔ ∃ a, i=a+1 ∧ B (site a j)) ∧
    (yRead allOn B (site i j) ↔ ∃ a, j=a+1 ∧ B (site i a)) := by
  simp [xRead_iff hb,yRead_iff hb,allOn]

theorem reads_square {B : Word} (hb : ∀ m, B m → full m)
    (hl : 16^r≤z) (hu : z≤5*16^r) (hi : i≤r) (hj : j≤r) :
    (xRead (through z) B (site i j) ↔ ∃ a, i=a+1 ∧ B (site a j)) ∧
    (yRead (through z) B (site i j) ↔ ∃ a, j=a+1 ∧ B (site i a)) := by
  rw [xRead_iff hb,yRead_iff hb]
  constructor
  · constructor
    · rintro ⟨a,h,_,h'⟩; exact ⟨a,h,h'⟩
    · rintro ⟨a,h,h'⟩
      exact ⟨a,h,(d_exponent hl hu).mpr (by omega),h'⟩
  · constructor
    · rintro ⟨a,h,_,h'⟩; exact ⟨a,h,h'⟩
    · rintro ⟨a,h,h'⟩
      exact ⟨a,h,(d_exponent hl hu).mpr (by omega),h'⟩

theorem grid_sum_horizontal {B : Word} (hb : ∀ m, B m → full m) :
    full n ∧ xRead allOn B n ↔ ∃ a b, B (site a b) ∧ n=site (a+1) b := by
  constructor
  · rintro ⟨⟨x,y,rfl⟩,h⟩
    obtain ⟨a,rfl,h'⟩ := (reads_all hb).1.mp h
    exact ⟨_,_,h',rfl⟩
  · rintro ⟨x,y,h,rfl⟩
    exact ⟨⟨_,_,rfl⟩,(reads_all hb).1.mpr ⟨x,rfl,h⟩⟩

theorem grid_sum_vertical {B : Word} (hb : ∀ m, B m → full m) :
    full n ∧ yRead allOn B n ↔ ∃ a b, B (site a b) ∧ n=site a (b+1) := by
  constructor
  · rintro ⟨⟨x,y,rfl⟩,h⟩
    obtain ⟨a,rfl,h'⟩ := (reads_all hb).2.mp h
    exact ⟨_,_,h',rfl⟩
  · rintro ⟨x,y,h,rfl⟩
    exact ⟨⟨_,_,rfl⟩,(reads_all hb).2.mpr ⟨y,rfl,h⟩⟩

/- Every deterministic local Boolean rule sees the same inputs inside
the retained square. We allow an arbitrary type of output bits. -/
abbrev Bits (ι : Type) := ι → Prop
abbrev Board (ι : Type) := Nat → Bits ι
abbrev Table (ι : Type) := Bits ι → Bits ι → Bits ι

variable {ι : Type} {f g : Board ι} {table : Table ι}

def leftBits (f : Board ι) (i j : Nat) : Bits ι :=
  fun b => ∃ a, i=a+1 ∧ f (site a j) b

def backBits (f : Board ι) (i j : Nat) : Bits ι :=
  fun b => ∃ a, j=a+1 ∧ f (site i a) b

structure Local (keep : Word) (table : Table ι) (f : Board ι) : Prop where
  live : ∀ n b, f n b → domain keep n
  eval : ∀ n, domain keep n →
    f n = table (fun b => xRead keep (fun m => f m b) n)
                (fun b => yRead keep (fun m => f m b) n)

theorem local_all (hf : Local allOn table f) (i j : Nat) :
    f (site i j) = table (leftBits f i j) (backBits f i j) := by
  have h : ∀ b m, f m b → full m := fun b m h => domain_all.mp (hf.live _ _ h)
  have hx : (fun b => xRead allOn (fun m => f m b) (site i j)) = leftBits f i j :=
    funext fun b => propext (reads_all (i:=i) (j:=j) (h b)).1
  have hy : (fun b => yRead allOn (fun m => f m b) (site i j)) = backBits f i j :=
    funext fun b => propext (reads_all (i:=i) (j:=j) (h b)).2
  rw [hf.eval _ (domain_all.mpr ⟨i,j,rfl⟩),hx,hy]

theorem local_square (hg : Local (through z) table g)
    (hl : 16^r≤z) (hu : z≤5*16^r) (hi : i≤r) (hj : j≤r) :
    g (site i j) = table (leftBits g i j) (backBits g i j) := by
  have h : ∀ b m, g m b → full m := by
    intro b m h
    obtain ⟨u,v,_,_,he⟩ := (domain_square hl hu).mp (hg.live _ _ h)
    exact ⟨u,v,he⟩
  have hx : (fun b => xRead (through z) (fun m => g m b) (site i j)) = leftBits g i j :=
    funext fun b => propext (reads_square (h b) hl hu hi hj).1
  have hy : (fun b => yRead (through z) (fun m => g m b) (site i j)) = backBits g i j :=
    funext fun b => propext (reads_square (h b) hl hu hi hj).2
  rw [hg.eval _ ((domain_square hl hu).mpr ⟨i,j,hi,hj,rfl⟩),hx,hy]

theorem crop_identical (hf : Local allOn table f) (hg : Local (through z) table g)
    (hl : 16^r≤z) (hu : z≤5*16^r) (hi : i≤r) (hj : j≤r) :
    g (site i j) = f (site i j) := by
  generalize he : i+j=n
  induction n using Nat.strongRecOn generalizing i j with
  | ind n ih =>
    have hx : leftBits g i j=leftBits f i j := by
      funext b
      apply propext
      apply exists_congr
      intro a
      by_cases ha : i=a+1
      · rw [ih (a+j) (by omega) (i:=a) (j:=j) (by omega) hj rfl]
      · simp [ha]
    have hy : backBits g i j=backBits f i j := by
      funext b
      apply propext
      apply exists_congr
      intro a
      by_cases ha : j=a+1
      · rw [ih (i+a) (by omega) (i:=i) (j:=a) hi (by omega) rfl]
      · simp [ha]
    rw [local_square hg hl hu hi hj,local_all hf i j,hx,hy]

theorem square_prefix (hl : 16^r≤z) (hu : z≤5*16^r)
    (h : full n) (hn : n≤z) : square r n := by
  obtain ⟨i,j,rfl⟩ := h
  unfold site at hn
  have hi : 0<(16:Nat)^i := Nat.pow_pos (by decide)
  have hj : 0<(16:Nat)^j := Nat.pow_pos (by decide)
  exact ⟨i,j,(c_exponent hl hu).mp (by omega),
    (c_exponent hl hu).mp (by omega),rfl⟩

/-- Every true output bit of the stopped board is genuine, even at the
retained sites above the first report. -/
theorem crop_genuine (hf : Local allOn table f) (hg : Local (through z) table g)
    (hl : 16^r≤z) (hu : z≤5*16^r) (n : Nat) (b : ι) (h : g n b) : f n b := by
  obtain ⟨i,j,hi,hj,rfl⟩ := (domain_square hl hu).mp (hg.live _ _ h)
  rwa [←crop_identical hf hg hl hu hi hj]

theorem prefix_identical (hf : Local allOn table f) (hg : Local (through z) table g)
    (hl : 16^r≤z) (hu : z≤5*16^r) (hn : n≤z) :
    g n=f n := by
  funext b
  apply propext
  refine ⟨crop_genuine hf hg hl hu _ _,?_⟩
  intro h
  obtain ⟨i,j,hi,hj,rfl⟩ := square_prefix hl hu (domain_all.mp (hf.live _ _ h)) hn
  rwa [crop_identical hf hg hl hu hi hj]

/-- Feedback through a positive dense carrier reproduces the chosen cutoff.
This is not an assumption that later logical outputs stay true. -/
theorem cutoff_consistent {v : Word} (hf : Local allOn table f)
    (hg : Local (through z) table g) (hv : ∀ m, v m ↔ 0<m)
    (b : ι) (hz : f z b) (hmin : ∀ n, f n b → z≤n) :
    guardFrom (fun n => g n b) v = through z := by
  obtain ⟨i,j,rfl⟩ := domain_all.mp (hf.live _ _ hz)
  obtain ⟨hl,hu⟩ := report_window i j
  have eq := prefix_identical hf hg hl hu (Nat.le_refl _)
  apply guard_cut hv (site_pos i j)
  · exact eq.symm ▸ hz
  · intro n _ h
    exact hmin n (crop_genuine hf hg hl hu n b h)

end StopOctal.Grid
