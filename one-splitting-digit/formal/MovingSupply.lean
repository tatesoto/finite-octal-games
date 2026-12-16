import MovingUniform
/-! For each finite logical table, a single finite NOR topology realizes
both storage gates of every register and both polarities of the clock
inputs, uniformly for all admissible choices of β and s. This uses
complete rows; no bound on their number is needed. -/
namespace Moving.Uniform
open Moving.Early Moving.Clock Moving.Reset Moving.Frame Moving.Frame.Network Moving.Frame.Timing
variable {ι κ : Type} {B : Frame.System.Table ι} {l : List ι}
variable {S : List Wave} {X Y : Wave} {k d : Nat}

def clk (k d : Nat) : Wave := fun e => osc e.A e.L e.b k (256*e.L+d)
def copy (B : Frame.System.Table ι) (t : Nat) (i : ι) : Wave :=
  fun e => store e.A e.L t (Frame.System.evolve e.L B i)
def init (B : Frame.System.Table ι) (l : List ι) : List Wave :=
  [clk 2008 0,clk 2008 1,clk 2000 0,clk 2000 1] ++ l.map (copy B 128) ++ l.map (copy B 129)

def stretch (X : Wave) (t : Nat) : Wave := fun e => chain e.A e.L (X e) t
def strip (k : Nat) : Wave := fun e => Q e.A e.L k
def spur : Wave := fun e => extra e.A e.L

theorem Built.chain (h : Built B S X) (t : Nat) : Built B S (stretch X t) := by
  induction t with
  | zero => exact h
  | succ t ih => exact ih.feed.unary

theorem Feed.chain (h : Feed B S X) {t : Nat} (ht : 0<t) : Built B S (stretch X t) := by
  cases t with
  | zero => omega
  | succ t =>
    induction t with
    | zero => exact h.unary
    | succ t ih => exact (ih (by omega)).feed.unary

theorem clocks (B : Frame.System.Table ι) (l : List ι)
    (hk : k=2008 ∨ k=2000) (hd : d≤1) :
    Built B (init B l) (clk k d) := by
  apply Built.seed
  · exact fun e => .clock k _ hk (by omega)
  · rcases hk with rfl|rfl <;> rcases (show d=0 ∨ d=1 by omega) with rfl|rfl <;> simp [init]

theorem copies (B : Frame.System.Table ι) (hl : Covers l) (i : ι)
    {t : Nat} (h : t=128 ∨ t=129) :
    Built B (init B l) (copy B t i) := by
  apply Built.seed
  · exact fun e => .stored i _ h
  · rcases h with rfl|rfl
    · exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨i,hl i,rfl⟩))
    · exact List.mem_append_right _ (List.mem_map.mpr ⟨i,hl i,rfl⟩)

theorem strip_built (h : 0<k) : Built B S (strip k) := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    match k with
    | 0 => omega
    | 1 => exact Built.high.feed.unary
    | j+2 => exact ((ih (j+1) (by omega) (by omega)).add (ih 1 (by omega) (by omega))).unary.feed.unary

theorem spur_built : Built B S spur := by
  have hu : Built B S (fun e => always e.A) := Built.high
  have hv := (hu.sum hu (fun _ => 1)).unary
  have eq : nor (gap (fun _ => 1) (plus (fun e => always e.A) (fun e => always e.A))) = spur := by
    funext e n
    simp only [nor,neg,gap,plus,wire_gap,spur,extra]
  rwa [eq] at hv

theorem Root.resetting (x : Root B S X) (hk : 0<k) :
    Root B S (fun e n => X e n ∧ ¬reset e.A e.L e.b k n) := by
  have h := root_gap x (fun β => k*(27*β+1)-1) ((strip_built hk).direct _)
  have eq (e : Epoch) : e.L+(k*(27*e.β+1)-1)=e.L+k*e.b-1 := by
    have := Nat.mul_pos hk (show 0<27*e.β+1 by omega)
    unfold Epoch.b
    omega
  simp only [eq,strip] at h
  exact h

theorem Root.stop (x : Root B S X) :
    Root B S (fun e => guarded e.A e.L (X e)) := by
  have hs : Built B S spur := spur_built
  have h := root_add x (hs.feed.merge (hs.add (strip_built (by decide : 0<5))))
  simp only [merge_inputs,spur] at h
  exact h

theorem clock_root (B : Frame.System.Table ι) (l : List ι)
    (hk : k=2008 ∨ k=2000) (hd : d≤1) : Root B (init B l) (clk k d) := by
  have qs : Built B (init B l) (strip (k-8)) := strip_built (by omega)
  have y := (qs.chain 50).direct (fun β => (k-8)*(27*β+1))
  have z := ((clocks B l hk hd).chain (256-2)).direct (fun _ => d)
  have h := (y.merge z).unary.feed.invert.resetting (show 0<k by omega)
  suffices ∀ e : Epoch, clk k d e =
      (fun n => nor (nor (join
          (gap (fun β => (k-8)*(27*β+1)) (stretch (strip (k-8)) 50))
          (gap (fun _ => d) (stretch (clk k d) (256-2))))) e n ∧
          ¬reset e.A e.L e.b k n) by
    rw [funext this]
    exact h
  intro e
  have hfix : clk k d e = step e.A e.L e.b k 256 (256*e.L+d) (clk k d e) := fixed e.pos
  apply hfix.trans
  simp only [step,show 256*e.L+d-256*e.L=d by omega,branch,nor]
  rfl

theorem signed (x : Built B S X) (y : Built B S Y) (t : Nat) :
    Built B S (fun e => positive e.A e.L t (X e) (Y e)) ∧
    Built B S (fun e => negative e.A e.L t (X e) (Y e)) := by
  by_cases h : t%2=0
  · simp only [positive,negative,h,↓reduceIte]
    exact ⟨x.chain _,y.chain _⟩
  · simp only [positive,negative,h,↓reduceIte]
    exact ⟨y.chain _,x.chain _⟩

theorem tapped (B : Frame.System.Table ι) (l : List ι) (a : Bool) :
    Built B (init B l) (fun e => (inputs e.A e.L e.b).pos a) ∧
    Built B (init B l) (fun e => (inputs e.A e.L e.b).neg a) := by
  cases a <;> simp only [inputs,combine,clockPair,Bool.false_eq_true,↓reduceIte]
  · exact signed (clocks B l (.inl rfl) (d:=0) (by decide))
      (clocks B l (.inr rfl) (d:=0) (by decide)) 256
  · exact signed (clocks B l (.inl rfl) (d:=1) (by decide))
      (clocks B l (.inr rfl) (d:=1) (by decide)) 0

theorem masked (u : Feed B (init B l) X) (t : Nat) :
    Root B (init B l) (fun e => Masked e.A e.L e.b t (X e)) := by
  have h := (signed (clocks B l (.inl rfl) (d:=0) (by decide))
      (clocks B l (.inr rfl) (d:=0) (by decide)) t).2
  simp only [Masked,controller,mask,mainClock,earlyClock]
  exact ((h.feed.merge u).invert.resetting (by decide : 0<2008)).stop

def panel (B : Frame.System.Table ι) (e : Epoch) :=
  Frame.System.wires e.A e.L e.b (fun i => copy B 128 i e) (fun i => copy B 129 i e)

theorem fed (B : Frame.System.Table ι) (h : Covers l) (a : Port ι Bool) :
    Built B (init B l) (fun e => (panel B e).pos a) ∧
    Built B (init B l) (fun e => (panel B e).neg a) := by
  cases a <;> simp only [panel,Frame.System.wires]
  case tap d =>
    exact ⟨(tapped B l d).1.chain 126,(tapped B l d).2.chain 126⟩
  case prev i =>
    exact ⟨(copies B h i (.inl rfl)).chain 254,(copies B h i (.inr rfl)).chain 253⟩
  case add i j =>
    exact ⟨((copies B h i (.inl rfl)).add (copies B h j (.inl rfl))).chain
      (by decide : 0<126),((copies B h i (.inr rfl)).add (copies B h j (.inl rfl))).chain
      (by decide : 0<125)⟩

theorem selected {t : List κ} (ht : Covers t)
    {P : Epoch → Pins κ} (h : ∀ i, Built B S (fun e => (P e).pos i) ∧
                                     Built B S (fun e => (P e).neg i))
    (r : κ → Prop) :
    Built B S (fun e => row e.A e.L (P e) r) := by
  apply Feed.unary (X:=fun e n => ∃ i,
    (¬r i ∧ (P e).pos i n) ∨ (r i ∧ (P e).neg i n))
  exact Feed.union (U:=fun i e n => (¬r i ∧ (P e).pos i n) ∨ (r i ∧ (P e).neg i n))
    (fun i => (feed_if (h i).1.feed (¬r i)).merge (feed_if (h i).2.feed (r i))) ht

theorem rows_fed (B : Frame.System.Table ι) (h : Covers l)
    (b : (Port ι Bool → Prop) → Prop) :
    Feed B (init B l) (fun e => rows e.A e.L (panel B e) b) :=
  Feed.union (U:=fun r e n => b r ∧ row e.A e.L (panel B e) r n)
    (fun r => feed_if (selected (enumerate_all h) (P:=panel B) (fed B h) r).feed (b r))
    (assignments_all (enumerate_all h))

theorem first (B : Frame.System.Table ι) (h : Covers l) (i : ι) :
    Root B (init B l) (copy B 128 i) := by
  have eq (e : Epoch) : copy B 128 i e =
      writeFirst e.A e.L e.b (panel B e) (B i) :=
    (Frame.System.physical e.fits (Frame.System.logical _ _) i).1.symm
  rw [funext eq]
  exact masked (rows_fed B h (fun r => ¬B i r)) 127

theorem second (B : Frame.System.Table ι) (h : Covers l) (i : ι) :
    Root B (init B l) (copy B 129 i) := by
  have eq (e : Epoch) : copy B 129 i e =
      writeSecond e.A e.L e.b (panel B e) (B i) :=
    (Frame.System.physical e.fits (Frame.System.logical _ _) i).2.symm
  rw [funext eq]
  exact masked (rows_fed B h (B i)).unary.feed 128

theorem supply (B : Frame.System.Table ι) (h : Covers l) :
    Nonempty (Loom B (init B l)) := by
  apply compile
  intro X hx
  simp only [init,List.mem_append,List.mem_map,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with ((rfl|rfl|rfl|rfl)|⟨i,_,rfl⟩)|⟨i,_,rfl⟩
  · exact clock_root _ _ (.inl rfl) (by decide)
  · exact clock_root _ _ (.inl rfl) (by decide)
  · exact clock_root _ _ (.inr rfl) (by decide)
  · exact clock_root _ _ (.inr rfl) (by decide)
  · exact first B h i
  · exact second B h i


end Moving.Uniform
