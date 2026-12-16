import MovingFeedQuery

/-! Position n+1 of the input stream has colour (n+1) mod 3. After
the deterministic delay, the colours test R, D, H in sequence. The same
time dilation works for all three outputs, including on silent ticks. -/
namespace Moving.Feed
open StopOctal Binary Moving.Serial
open StopOctal.Second.Universal (unrank)

variable {L n p e : Nat} (P : Pulse)

theorem below (h : L=width p e) (hn : den L*den L≤n/3) : p<n ∧ e<n := by
  have hl : 0<L := h.symm ▸ width_pos p e
  have le : den L≤den L*den L := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  have hk : p<2^p := Nat.lt_pow_self (by decide)
  have ha : 2^p≤L := h.symm ▸ Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  have hb : 2*e+1≤L := h.symm ▸ Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)
  unfold den at *
  omega

theorem query (h : L=width p e) :
    fires P (word L n)=true ↔
    den L*den L≤n/3 ∧ label P e (n/3-den L*den L) (n%3)=true := by
  have hl : 0<L := h.symm ▸ width_pos p e
  simp only [fires,scan_eq,length,ticket,Bool.and_eq_true]
  constructor
  · rintro ⟨i,_,j,_,⟨hv,hs⟩,hq⟩
    have hz := sound hl hv
    have ha : width i j=width p e := by unfold den at hz;omega
    obtain ⟨rfl,rfl⟩ := width_inj ha
    rw [h]
    exact ⟨of_decide_eq_true hs,hq⟩
  · rintro ⟨hs,hq⟩
    have ⟨a,b⟩ := below h hs
    refine ⟨p,a,e,b,?_⟩
    rw [←h]
    exact ⟨⟨complete hl (by omega),decide_eq_true hs⟩,hq⟩

def colour (n : Nat) : Fin 3 := ⟨(n+1)%3,Nat.mod_lt _ (by decide)⟩

def report (L : Nat) (j : Fin 3) (n : Nat) :=
  decide (colour n=j) && fires P (word L (n+1))

def priority (e t : Nat) :=
  if P.R (unrank e) t then 0 else if P.D (unrank e) t then 1 else 2

def position (L e t : Nat) := 3*(den L*den L+t)+priority P e t-1

theorem small (e t : Nat) : priority P e t<3 := by
  unfold priority
  split <;> first | decide | split <;> decide

theorem expands (L e : Nat) : Expands (position P L e) := by
  intro i j hj
  have := small P e i
  have hx : 0<den L*den L := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
  unfold position
  omega

theorem delivered (h : L=width p e) (j : Fin 3) {v : Nat → Bool}
    (hx : ∀ t, label P e t j.val=v t)
    (hc : ∀ t, v t=true → priority P e t=j.val) :
    Lookup.Delay (position P L e) v (report P L j) := by
  intro t
  have hp : 0<den L*den L := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
  rw [report,Bool.and_eq_true,decide_eq_true_eq,query P h]
  constructor
  · rintro ⟨he,hl,hq⟩
    have a : (t+1)%3=j.val := congrArg Fin.val he
    rw [a,hx] at hq
    refine ⟨_,?_,hq⟩
    rw [position,hc _ hq]
    omega
  · rintro ⟨i,rfl,hi⟩
    have h1 : (position P L e i+1)%3=j.val := by rw [position,hc _ hi];omega
    have h2 : (position P L e i+1)/3=den L*den L+i := by rw [position,hc _ hi];omega
    refine ⟨Fin.ext h1,by omega,?_⟩
    rw [h1,h2,Nat.add_sub_cancel_left,hx]
    exact hi

theorem recs (h : L=width p e) :
    Lookup.Delay (position P L e) (P.R (unrank e)) (report P L 0) := by
  apply delivered P h
  · intro t;simp [label]
  · intro t v;simp [priority,v]

theorem dels (h : L=width p e) :
    Lookup.Delay (position P L e) (P.D (unrank e)) (report P L 1) := by
  apply delivered P h
  · intro t;simp [label]
  · intro t v
    have a : ¬P.R (unrank e) t=true := fun u => (P.unique _ _).1 u v
    simp [priority,v,a]

theorem halt (h : L=width p e) :
    Lookup.Delay (position P L e) (P.H (unrank e)) (report P L 2) := by
  apply delivered P h
  · intro t;simp [label]
  · intro t v
    have a : ¬P.R (unrank e) t=true := fun u => (P.unique _ _).2.1 u v
    have b : ¬P.D (unrank e) t=true := fun u => (P.unique _ _).2.2 u v
    simp [priority,a,b]

end Moving.Feed
