import MovingDemandCheck

/-! Appendix C positive witnesses in increasing order of required option.
For X₁ the last two entries are omitted when forming actual requests. -/
namespace Moving.Addr.Demand
open Moving.Catalogue
variable {n : Nat} {x y z : Mark}

def supply : Role → List (Nat × Role)
  | .C => [(4,.pM),(5,.LV),(6,.pLD),(7,.LD)]
  | .O => [(4,.pM),(5,.LV),(6,.pLD),(7,.LD),(8,.J),(9,.V),(10,.I),(11,.G)]
  | .V => [(4,.pM),(5,.LH),(6,.pLD),(7,.LD)]
  | .M => [(4,.pLD)]
  | .D => [(4,.pM),(5,.LH),(6,.pLD),(7,.LV),(8,.J)]
  | .H => [(4,.pM),(5,.LV),(6,.pLD),(7,.Q)]
  | .G => [(4,.pM),(5,.LD),(6,.pLD),(7,.Q)]
  | .J => [(4,.LV),(5,.M),(6,.LH),(7,.pM)]
  | .I => [(4,.LV),(5,.pJ),(6,.LH),(7,.pM)]
  | .Xp | .Xa | .Xs => [(4,.LV),(5,.pI),(6,.LH),(7,.pM),(9,.J),(10,.V)]
  | .Yz | .Yp | .Ys => [(4,.pM),(5,.LV),(6,.pLD),(7,.LD),(9,.V),(10,.J)]
  | .Tp => [(4,.LV),(5,.M),(6,.LD),(7,.pM)]
  | .Uz | .Up => [(4,.pM),(5,.LV),(6,.pLD),(7,.Q)]
  | .Ta => [(4,.LV),(5,.M),(6,.LD),(7,.pM),(8,.V),(9,.J),(10,.H)]
  | .Ts => [(4,.LV),(5,.pJ),(6,.LD),(7,.pM),(8,.V),(9,.J),(10,.H)]
  | .Us => [(4,.pM),(5,.LD),(6,.pLD),(7,.LV)]
  | .E => [(4,.LD),(5,.pI),(6,.LV),(7,.pM),(8,.V),(9,.J),(10,.H),(11,.D)]
  | .A => [(4,.LD),(5,.pLD),(6,.LH),(7,.pM),(8,.V),(9,.I),(10,.H),(11,.J),(12,.O),(13,.E)]
  | .P => [(4,.LV),(5,.pM)]
  | .Ba | .Bs => [(4,.LV),(5,.pI),(6,.LD),(7,.pM)]
  | .UV => [(4,.pM),(5,.LV),(6,.pLD),(7,.Q),(8,.J),(9,.H),(10,.I)]
  | .RR => [(4,.pM),(5,.LD),(6,.pLD),(7,.LV),(8,.J),(9,.H),(10,.I),(11,.V)]
  | .S0 | .S1 => [(4,.LV),(5,.pM),(6,.LD),(7,.pLD),(8,.V),(9,.J),(10,.H),(11,.I),(12,.O),(13,.A),(14,.RR),(15,.E)]
  | .R0 | .R1 => [(4,.pM),(5,.LD),(6,.pLD),(7,.LV),(8,.J),(9,.H),(10,.I),(11,.V),(12,.E),(13,.RR),(14,.A),(15,.O)]
  | _ => []

def donor : Role → Mark
  | .A => .A
  | .D => .E0 .D
  | .E => .E
  | .G => .E0 .G
  | .H => .E0 .H
  | .I => .I
  | .J => .J
  | .LD => .L .D
  | .LH => .L .H
  | .LV => .L .V
  | .M => .M
  | .O => .O
  | .Q => .Q
  | .RR => .RR
  | .V => .E0 .V
  | .pI => .pI
  | .pJ => .pJ
  | .pLD => .pL .D
  | .pM => .pM
  | _ => .Q

def fixed : Role → Bool
  | .A | .D | .E | .G | .H | .I | .J | .LD | .LH | .LV | .M | .O | .Q | .RR | .V | .pI | .pJ | .pLD | .pM => true
  | _ => false

def label (b : Role) : Nat := (info b).labels.headD 0

theorem fixed_sound (n : Nat) (b : Role) (hf : fixed b) :
    (donor b).valid n ∧ role n (donor b)=b ∧ (info b).labels=[label b] := by
  cases b <;> try contradiction
  all_goals exact ⟨trivial,rfl,rfl⟩

def earlyX : Role → Bool
  | .Xp | .Xa | .Xs => true
  | _ => false

def whenNeeded (a : Role) (k : Nat) :=
  if earlyX a && decide (8<k) then 9 else (info a).lead

def desired (a : Role) (k : Nat) : Bool :=
  decide (a≠.Q) && !(info a).labels.contains k && decide (4≤k) &&
    decide (k<16) && (info a).labels.any (fun t => decide (k<t))

def request (k : Nat) (b : Role) : Int := ↑(k ^^^ label b)

def tableOK (a : Role) :=
  ((List.range 16).all fun k =>
    desired a k == (supply a).any (fun m => m.1==k)) &&
  ((supply a).all fun m =>
    fixed m.2 && decide ((info m.2).lead < whenNeeded a m.1) &&
      decide (FitsPair false a m.2 (request m.1 m.2)))

set_option maxHeartbeats 2000000 in
theorem generated (a : Role) : tableOK a := by
  cases a <;> decide +kernel


theorem entry_ok (a b : Role) {k : Nat} (h : (k,b)∈supply a) :
    fixed b ∧ (info b).lead < whenNeeded a k ∧ FitsPair false a b (request k b) := by
  have hw := List.all_eq_true.mp (Bool.and_eq_true_iff.mp (generated a)).2 (k,b) h
  simpa only [Bool.and_eq_true_iff,decide_eq_true_eq,and_assoc] using hw

theorem covers (a : Role) {k : Nat} (h : desired a k) : ∃ b, (k,b)∈supply a := by
  have hk : k<16 := by
    simp only [desired,Bool.and_eq_true_iff,decide_eq_true_eq] at h
    exact h.1.2
  have hv := List.all_eq_true.mp (Bool.and_eq_true_iff.mp (generated a)).1 k
    (List.mem_range.mpr hk)
  rw [h] at hv
  have hw : (supply a).any (fun m => m.1==k) := by simpa using hv
  obtain ⟨⟨j,b⟩,hm,hj⟩ := List.any_eq_true.mp hw
  have he : j=k := by simpa using hj
  exact ⟨b,by rw [←he];exact hm⟩

def witness (n : Nat) (v : List Int) (c : Int) :=
  ∃ (a : Mark) (k : Nat) (b : Role), a.valid n ∧
    (k,b)∈supply (role n a) ∧ (a=.X 1 → k≤7) ∧
    coords n (pair n false a (donor b))=v ∧ request k b=c

theorem safe_witness (hn : 15≤n) (ho : n%2=1) {v : List Int} {c : Int}
    (h : witness n v c) : Safe n v c := by
  obtain ⟨a,k,b,ha,hb,_,rfl,rfl⟩ := h
  obtain ⟨hf,_,hc⟩ := entry_ok (role n a) b hb
  obtain ⟨hv,hr,_⟩ := fixed_sound n b hf
  exact safe_pair hn ho ha hv (up := false) (by rw [hr];exact hc)

def labelled (n : Nat) (a : Mark) (u : Nat) :=
  u∈(info (role n a)).labels ∧ (a=.X 1 → u=8)

def forbid (n : Nat) (w : List Int) (c : Int) :=
  ∃ (up : Bool) (a b : Mark) (u v : Nat), a.valid n ∧ b.valid n ∧
    labelled n a u ∧ labelled n b v ∧ permitted up (role n a) (role n b) ∧
    relevant (role n a) (role n b) u v ∧
    coords n (pair n up a b)=w ∧ low (role n a) (role n b) u v=c

theorem safe_forbid (hn : 15≤n) (ho : n%2=1) {w : List Int} {c : Int}
    (h : forbid n w c) : Safe n w c := by
  obtain ⟨up,a,b,u,v,ha,hb,hu,hv,hp,hr,rfl,rfl⟩ := h
  exact safe_pair hn ho ha hb (up:=up) (ok_exclusion _ _ _ hu.1 hv.1 hp hr)

def all_asks (n : Nat) (v : List Int) (c : Int) :=
  Moving.AddressBook.basic n v c ∨ forbid n v c ∨ witness n v c

theorem goals (hn : 15≤n) (ho : n%2=1) : Goals (board n) (ell n) (all_asks n) := by
  apply goals_of_safe hn
  rintro v c (h|h|h)
  · exact safe_basic hn ho h
  · exact safe_forbid hn ho h
  · exact safe_witness hn ho h

theorem basic_sub {v : List Int} {c : Int} (h : Moving.AddressBook.basic n v c) :
    all_asks n v c := Or.inl h


end Moving.Addr.Demand
