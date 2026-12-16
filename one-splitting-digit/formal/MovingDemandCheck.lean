import MovingDemandFit

/-! The 68 abstract roles cover every odd board. This file contains
only the Appendix C selector rules; no arbitrary precomputed pairs. -/
namespace Moving.Addr.Demand
open Moving.Catalogue
variable {n : Nat} {x y z : Mark}

def roles : List Role := [.C,.O,.W,.V,.Q,.M,.D,.H,.G,.J,.I,.N,.Xp,.Xa,.Xs,.Yz,.Yp,.Ys,.pM,.LD,.pLD,.LH,.pLH,.LG,.pLG,.LV,.pLV,.LC,.pLC,.pJ,.pI,.pXp,.FYz,.FFYz,.pFFYz,.Tp,.Uz,.pXa,.FYp,.FFYp,.pFFYp,.Ta,.Up,.pXs,.FYs,.FFYs,.pFFYs,.Ts,.Us,.FO,.FFO,.pFFO,.pW,.WW,.E,.A,.P,.Z,.Ka,.Ba,.Ks,.Bs,.UV,.RR,.S0,.R0,.S1,.R1]

theorem roles_all (a : Role) : a ∈ roles := by
  cases a <;> decide +kernel

/-- Special pairs from the activation table. N is not Q:
an N contact has the wrong parity for activation. -/
def starts : Role → Role → Bool
  | .A, .O => true
  | .C, .D => true
  | .D, .Ts => true
  | .D, .V => true
  | .D, .Xa => true
  | .D, .Xp => true
  | .D, .Xs => true
  | .D, .Yp => true
  | .D, .Ys => true
  | .D, .Yz => true
  | .FFO, .LD => true
  | .FFYp, .LD => true
  | .FFYs, .LD => true
  | .FFYz, .LD => true
  | .FO, .Q => true
  | .FYp, .Q => true
  | .FYs, .Q => true
  | .FYz, .Q => true
  | .J, .Yz => true
  | .Ka, .P => true
  | .Ks, .P => true
  | .LC, .M => true
  | .LD, .M => true
  | .LD, .pFFO => true
  | .LD, .pFFYp => true
  | .LD, .pFFYs => true
  | .LD, .pFFYz => true
  | .LD, .pI => true
  | .LD, .pJ => true
  | .LD, .pXa => true
  | .LD, .pXp => true
  | .LD, .pXs => true
  | .LG, .M => true
  | .LG, .W => true
  | .LH, .M => true
  | .LH, .W => true
  | .LV, .M => true
  | .LV, .WW => true
  | .LV, .pW => true
  | .Q, .pLC => true
  | .Q, .pLD => true
  | .Q, .pLG => true
  | .Q, .pLH => true
  | .Q, .pLV => true
  | .Q, .pM => true
  | .Ta, .Tp => true
  | .Tp, .Ts => true
  | .UV, .Us => true
  | _, _ => false

/-- Special pairs where the intended partner is forced high. -/
def insured : Role → Role → Bool
  | .W, .LV => true
  | .M, .Q => true
  | .LD, .pLD => true
  | .LH, .pLH => true
  | .LG, .pLG => true
  | .LV, .pLV => true
  | .LC, .pLC => true
  | .FYz, .LD => true
  | .FFYz, .LD => true
  | .Uz, .D => true
  | .FYp, .LD => true
  | .FFYp, .LD => true
  | .Up, .D => true
  | .FYs, .LD => true
  | .FFYs, .LD => true
  | .Us, .D => true
  | .FO, .LD => true
  | .FFO, .LD => true
  | .WW, .LH => true
  | .Tp, .D => true
  | .Ta, .D => true
  | .Ts, .D => true
  | _, _ => false

def endRole : Role → Bool
  | .S0 | .R0 | .S1 | .R1 => true
  | _ => false

def shift : Role → Nat
  | .N => 2
  | _ => 0

/-- N is physically displaced by an odd number of R from its
formal address. This changes the prescribed background by xor 2. -/
def low (a b : Role) (u v : Nat) : Int := ↑(u ^^^ v ^^^ 2 ^^^ shift a ^^^ shift b)

def permitted (up : Bool) (a b : Role) : Bool :=
  if up then !(starts a b || starts b a)
  else !(endRole a && endRole b || insured a b ||
         (info a).early && decide ((info a).lead ≤ (info b).lead))

def relevant (a b : Role) (u v : Nat) : Bool :=
  decide (u ^^^ v ≤ 3) &&
  decide (((info a).base+(info b).base+1)%2 = low a b u v%2)

def exclusions (up : Bool) (a b : Role) : Bool :=
  !permitted up a b ||
    (info a).labels.all fun u => (info b).labels.all fun v =>
      !relevant a b u v || decide (FitsPair up a b (low a b u v))

def checked (a : Role) : Bool :=
  roles.all fun b => exclusions true a b && exclusions false a b


set_option maxHeartbeats 5000000 in
theorem checked_all (a : Role) : checked a := by
  cases a <;> decide +kernel

theorem ok_exclusion (a b : Role) (up : Bool) {u v : Nat}
    (ha : u∈(info a).labels) (hb : v∈(info b).labels)
    (hp : permitted up a b) (hv : relevant a b u v) :
    FitsPair up a b (low a b u v) := by
  have h := Bool.and_eq_true_iff.mp (List.all_eq_true.mp (checked_all a) b (roles_all b))
  have e : exclusions up a b := by cases up; exact h.2; exact h.1
  simp only [exclusions,hp,Bool.not_true,Bool.false_or] at e
  have j := List.all_eq_true.mp (List.all_eq_true.mp e u ha) v hb
  simpa only [hv,Bool.not_true,Bool.false_or,decide_eq_true_eq] using j


end Moving.Addr.Demand
