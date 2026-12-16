import XCarryGrid

/-! Exact six-phase power and unequal-pair sets used in §3.1. -/
namespace FixedOctal.PowFilter

abbrev Sig := Nat → Prop

def both (S T : Sig) (n : Nat) := ∃ a b, S a ∧ T b ∧ n=a+b
def wire (c : Nat) (S : Sig) (n : Nat) := ∃ a,S a ∧ n=c+a

abbrev Bank := Nat → Sig

def prev (i : Nat) := (i+5)%6
def atom (c k : Nat) := c*2^k

def pure (c : Nat) : Bank := fun i n => ∃ k, k%6=i ∧ n=atom c k
def mixed (c : Nat) : Bank := fun i n =>
  ∃ j k, j<k ∧ (j+1)%6=i ∧ (k+1)%6=i ∧ n=atom c j+atom c k

def T (D : Bank) (i : Nat) := both (D (prev i)) (D (prev i))
def reject (c : Nat) (D B : Bank) (i n : Nat) :=
  both (B (prev i)) (T D (prev i)) n ∨ (i=1 ∧ wire c (T D 0) n)

def high (c : Nat) (D B : Bank) (i n : Nat) :=
  (T D i n ∧ ¬reject c D B i n) ∨ (i=0 ∧ n=c)
def low (c : Nat) (D B : Bank) (i n : Nat) :=
  T D i n ∧ reject c D B i n

variable {c i n : Nat}

theorem double (c j : Nat) : atom c (j+1)=atom c j+atom c j := by
  rw [atom,atom,Nat.pow_succ,←Nat.mul_assoc];omega

theorem sum (c n : Nat) (hi : i<6) :
    T (pure c) i n ↔ ∃ j k, (j+1)%6=i ∧ (k+1)%6=i ∧ n=atom c j+atom c k := by
  constructor
  · rintro ⟨_,_,⟨j,hj,rfl⟩,⟨k,hk,rfl⟩,e⟩
    unfold prev at hj hk
    exact ⟨j,k,by omega,by omega,e⟩
  · rintro ⟨j,k,hj,hk,rfl⟩
    exact ⟨_,_,⟨j,by unfold prev;omega,rfl⟩,⟨k,by unfold prev;omega,rfl⟩,rfl⟩

theorem half {j k : Nat} (h : j<k) (hj : (j+1+1)%6=i) (hk : (k+1+1)%6=i) :
    mixed c (prev i) (atom c j+atom c k) :=
  ⟨j,k,h,by unfold prev;omega,by unfold prev;omega,rfl⟩

theorem remove (hm : mixed c i n) : reject c (pure c) (mixed c) i n := by
  obtain ⟨j,k,h,hj,hk,rfl⟩ := hm
  cases k with
  | zero => omega
  | succ k =>
    cases j with
    | zero =>
      refine .inr ⟨by omega,atom c (k+1),?_,?_⟩
      · exact (sum _ _ (show 0<6 by decide)).mpr ⟨k,k,by omega,by omega,double _ _⟩
      · simp [atom]
    | succ j =>
      have e : mixed c (prev i) (atom c j+atom c k) := half (by omega) hj hk
      have f : T (pure c) (prev i) (atom c j+atom c k) :=
        (sum c _ (by unfold prev;omega)).mpr ⟨j,k,by unfold prev;omega,by unfold prev;omega,rfl⟩
      exact .inl ⟨_,_,e,f,by rw [double c j,double c k];omega⟩

theorem quarter {j r : Nat} (hi : r%6=i) (hj : (j+1)%6=prev i)
    (h : 2^j<2^r) : 4*2^j≤2^r := by
  have hlt := (Nat.pow_lt_pow_iff_right (by decide : 1<(2:Nat))).mp h
  unfold prev at hj
  have hh := Nat.pow_le_pow_of_le (by decide : 1<(2:Nat)) (show j+2≤r by omega)
  rw [Nat.pow_add] at hh
  omega

theorem keep (hc : 0<c) {r : Nat} (hr : r%6=i) :
    ¬reject c (pure c) (mixed c) i (atom c r) := by
  rintro (⟨_,_,⟨j,k,hjk,hj,hk,rfl⟩,t,e⟩|⟨hi,_,v,e⟩)
  · obtain ⟨a,b,ha,hb,rfl⟩ := (sum c _ (by unfold prev;omega)).mp t
    unfold atom at e
    rw [←Nat.mul_add,←Nat.mul_add,←Nat.mul_add] at e
    have he := Nat.eq_of_mul_eq_mul_left hc e
    have p := Nat.two_pow_pos j
    have q := Nat.two_pow_pos k
    have x := Nat.two_pow_pos a
    have y := Nat.two_pow_pos b
    have h1 := quarter hr hj (by omega)
    have h2 := quarter hr hk (by omega)
    have h3 := quarter hr ha (by omega)
    have h4 := quarter hr hb (by omega)
    have := Nat.pow_lt_pow_of_lt (by decide : 1<(2:Nat)) hjk
    omega
  · obtain ⟨j,k,hj,hk,rfl⟩ := (sum c _ (show 0<6 by decide)).mp v
    unfold atom at e
    rw [←Nat.mul_add] at e
    have eq : c+c*(2^j+2^k)=c*(1+(2^j+2^k)) := by grind only
    rw [eq] at e
    have he := Nat.eq_of_mul_eq_mul_left hc e
    cases j with
    | zero => omega
    | succ j =>
      cases k with
      | zero => omega
      | succ k =>
        cases r with
        | zero => omega
        | succ r => rw [Nat.pow_succ,Nat.pow_succ,Nat.pow_succ] at he;omega

theorem partition (hc : 0<c) (hi : i<6) (n : Nat) :
    (pure c i n ↔ high c (pure c) (mixed c) i n) ∧
    (mixed c i n ↔ low c (pure c) (mixed c) i n) := by
  have split : T (pure c) i n → pure c i n ∨ mixed c i n := by
    intro h
    obtain ⟨j,k,hj,hk,he⟩ := (sum c n hi).mp h
    rcases Nat.lt_trichotomy j k with lt|rfl|gt
    · exact .inr ⟨j,k,lt,hj,hk,he⟩
    · exact .inl ⟨j+1,hj,he.trans (double c j).symm⟩
    · exact .inr ⟨k,j,gt,hk,hj,he.trans (Nat.add_comm _ _)⟩
  have ok : pure c i n → ¬reject c (pure c) (mixed c) i n := by
    rintro ⟨r,h,rfl⟩
    exact keep hc h
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩
  · rintro ⟨r,h,rfl⟩
    cases r with
    | zero => exact .inr ⟨h.symm,by simp [atom]⟩
    | succ r => exact .inl ⟨(sum c _ hi).mpr ⟨r,r,h,h,double _ _⟩,keep hc h⟩
  · rintro (⟨ht,he⟩|⟨rfl,rfl⟩)
    · exact (split ht).resolve_right fun h => he (remove h)
    · exact ⟨0,rfl,by simp [atom]⟩
  · intro h
    refine ⟨?_,remove h⟩
    obtain ⟨j,k,_,hj,hk,e⟩ := h
    exact (sum c n hi).mpr ⟨j,k,hj,hk,e⟩
  · rintro ⟨ht,he⟩
    exact (split ht).resolve_left fun h => ok h he


def Q (c : Nat) (D : Bank) (i n : Nat) :=
  T D i n ∨ i=0 ∧ n=c

def Proper (D : Bank) := ∀ i n,D i n → 0<n
def Solves (c : Nat) (D F : Bank) :=
  Proper D ∧ Proper F ∧
  ∀ i n,i<6 →
    (D i n ↔ Q c D i n ∧ ¬reject c D F i n) ∧
    (F i n ↔ Q c D i n ∧ ¬D i n)

theorem T_pos {D : Bank} (h : Proper D) (i n : Nat) (p : T D i n) : 0<n := by
  obtain ⟨a,b,u,v,rfl⟩ := p
  have := h _ _ u
  omega

theorem solution (c : Nat) (hc : 0<c) : Solves c (pure c) (mixed c) := by
  have d : Proper (pure c) := by
    rintro i n ⟨k,_,rfl⟩
    exact Nat.mul_pos hc (Nat.two_pow_pos k)
  have f : Proper (mixed c) := by
    rintro i n ⟨j,k,_,_,_,rfl⟩
    have := Nat.mul_pos hc (Nat.two_pow_pos j)
    unfold atom at *
    omega
  refine ⟨d,f,fun i n hi => ?_⟩
  obtain ⟨a,b⟩ := partition hc hi n
  have z : i=0 ∧ n=c → ¬reject c (pure c) (mixed c) i n := by
    rintro ⟨rfl,hn⟩
    rw [hn]
    simpa [atom] using (keep (c:=c) (i:=0) hc (r:=0) rfl)
  have d' : pure c i n ↔ Q c (pure c) i n ∧ ¬reject c (pure c) (mixed c) i n := by
    rw [a]
    constructor
    · rintro (⟨t,r⟩|p)
      · exact ⟨.inl t,r⟩
      · exact ⟨.inr p,z p⟩
    · rintro ⟨t,r⟩
      exact t.elim (fun h => .inl ⟨h,r⟩) Or.inr
  refine ⟨d',?_⟩
  rw [b]
  constructor
  · exact fun ⟨t,e⟩ => ⟨.inl t,fun h => (d'.mp h).2 e⟩
  · rintro ⟨q,r⟩
    have z' : reject c (pure c) (mixed c) i n := by
      apply Classical.byContradiction
      exact fun h => r (d'.mpr ⟨q,h⟩)
    refine ⟨?_,z'⟩
    exact q.elim id (fun t => False.elim (z t z'))

theorem both_congr {D F X Y : Sig} {n : Nat}
    (d : ∀ a,D a → 0<a) (f : ∀ a,F a → 0<a)
    (x : ∀ a,X a → 0<a) (y : ∀ a,Y a → 0<a)
    (p : ∀ a,a<n → (D a ↔ X a)) (q : ∀ a,a<n → (F a ↔ Y a)) :
    both D F n ↔ both X Y n := by
  constructor
  · rintro ⟨a,b,da,fb,rfl⟩
    exact ⟨a,b,(p a (by have := f _ fb;omega)).mp da,(q b (by have := d _ da;omega)).mp fb,rfl⟩
  · rintro ⟨a,b,da,fb,rfl⟩
    exact ⟨a,b,(p a (by have := y _ fb;omega)).mpr da,(q b (by have := x _ da;omega)).mpr fb,rfl⟩

theorem T_congr {D G : Bank} {n i : Nat}
    (d : Proper D) (g : Proper G)
    (h : ∀ a,a<n → ∀ j,j<6 → (D j a ↔ G j a)) :
    T D i n ↔ T G i n := by
  unfold T
  have p : prev i<6 := by unfold prev;omega
  exact both_congr (d _) (d _) (g _) (g _) (fun a t => h a t _ p) (fun a t => h a t _ p)

theorem unique {c : Nat} (hc : 0<c) {D F G H : Bank}
    (u : Solves c D F) (v : Solves c G H) :
    ∀ n i,i<6 → (D i n ↔ G i n) ∧ (F i n ↔ H i n) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro i hi
    have d (a : Nat) (b : a<n) (j : Nat) (h : j<6) : D j a ↔ G j a := (ih a b j h).1
    have f (a : Nat) (b : a<n) (j : Nat) (h : j<6) : F j a ↔ H j a := (ih a b j h).2
    have q : Q c D i n ↔ Q c G i n := by unfold Q;rw [T_congr u.1 v.1 d]
    have hid : reject c D F i n ↔ reject c G H i n := by
      unfold reject
      have p : prev i<6 := by unfold prev;omega
      have t (a : Nat) (ha : a<n) : T D (prev i) a ↔ T G (prev i) a :=
        T_congr u.1 v.1 (fun j h => d j (Nat.lt_trans h ha))
      rw [both_congr (u.2.1 _) (T_pos u.1 _) (v.2.1 _) (T_pos v.1 _) (fun a h => f a h _ p) t]
      unfold wire
      constructor
      · rintro (e|⟨e,a,ht,rfl⟩)
        · exact .inl e
        exact .inr ⟨e,a,(T_congr u.1 v.1 (fun k h => d k (by omega))).mp ht,rfl⟩
      · rintro (e|⟨e,a,ht,rfl⟩)
        · exact .inl e
        exact .inr ⟨e,a,(T_congr u.1 v.1 (fun k h => d k (by omega))).mpr ht,rfl⟩
    have agree : D i n ↔ G i n := by
      rw [(u.2.2 i n hi).1,(v.2.2 i n hi).1,q,hid]
    refine ⟨agree,?_⟩
    rw [(u.2.2 i n hi).2,(v.2.2 i n hi).2,q,agree]

theorem powers {c : Nat} (hc : 0<c) {D F : Bank}
    (h : Solves c D F) (n : Nat) : D 0 n ↔ ∃ k,n=c*64^k := by
  rw [(unique hc h (solution c hc) n 0 (by decide)).1]
  constructor
  · rintro ⟨k,h,rfl⟩
    refine ⟨k/6,?_⟩
    have u : k=6*(k/6) := by omega
    rw [show atom c k=c*2^k from rfl]
    conv => lhs; rw [u,Nat.pow_mul]
  · rintro ⟨k,rfl⟩
    refine ⟨6*k,by omega,?_⟩
    rw [atom,Nat.pow_mul]

end FixedOctal.PowFilter


