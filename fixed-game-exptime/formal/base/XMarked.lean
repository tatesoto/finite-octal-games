import XHook
import ShortDigits

namespace FixedOctal.Board
open Octal.Binary.Short Octal.Binary.Short.Board Octal.Binary.Short.Board.Literal
open Octal.Binary.Short.Board.Timing Numerical
open Moving.Bands StopOctal

structure Fires {w : Nat} (S : Signals w) (c : Site w) (u : Int) (v : Nat) where
  a : Site w
  b : Site w
  ha : legal a
  hb : legal b
  names : trigger a.tag b.tag=some (c.tag,v)
  base : addr w a+addr w b+removal w=addr w c
  i : Int
  j : Int
  time : u=i+j
  aVal : Nat
  bVal : Nat
  ap : paintValue S a i=some aVal
  bp : paintValue S b j=some bVal
  color : v=(aVal^^^bVal)

theorem Fires.low_option {w : Nat} {G : Rules} {n d v : Nat} {c : Site w} {S : Signals w}
    (g : allow G 2 d) (hd : (d:Int)=removal w)
    (m : Fires S c ((n:Int)-addr w c) v) :
    Cheap G (lab S) n v := by
  let x := addr w m.a+m.i
  let y := addr w m.b+m.j
  have p := (timed w m.a m.ha).site (frame w) (paintValue_occ S m.ap)
  have q := (timed w m.b m.hb).site (frame w) (paintValue_occ S m.bp)
  have rp := (frame w).scale
  have xp : 0<x := by dsimp [x];omega
  have yp : 0<y := by dsimp [y];omega
  have a₀ : (x.toNat:Int)=x := Int.toNat_of_nonneg (by omega)
  have b₀ : (y.toNat:Int)=y := Int.toNat_of_nonneg (by omega)
  have e := m.base
  have e' := m.time
  have t : x.toNat+y.toNat+d=n := by dsimp [x,y] at *;omega
  have xa := paint_high S (low w) (low_lt w) (low_par w) m.ha m.ap
  have ya := paint_high S (low w) (low_lt w) (low_par w) m.hb m.bp
  change lab S x.toNat=m.aVal at xa
  change lab S y.toNat=m.bVal at ya
  exact .inr (.inr ⟨d,x.toNat,y.toNat,g,by omega,by omega,t,
    by rw [xa];have := (paintValue_range S m.ap).2;omega,
    by rw [ya];have := (paintValue_range S m.bp).2;omega,
    by rw [xa,ya]; exact m.color⟩)

theorem marked_fire {w : Nat} {S : Signals w} {n d v : Nat} {c : Site w}
    (hc : legal c) (cc : col w n=col w (addr w c)) (off : col w n≠crownCol w)
    (hd : (d:Int)=removal w) (v0 : v<4) (vp : v%2=n%2)
    (h : Double (lab S) d n v) : Nonempty (Fires S c ((n:Int)-addr w c) v) := by
  obtain ⟨a,b,ha,hb,rt,ab,i,j,_,_,z,l,m,t,u,p⟩ := marked_double S hc cc off hd v0 vp h
  exact ⟨⟨a,b,ha,hb,rt,ab,i,j,by omega,l,m,t,u,p⟩⟩

theorem whole_default {w : Nat} {t : Shape} {k : Int} (u : WholeAt w t k) :
    defaultLow t=0 := by
  unfold WholeAt at u
  cases t with
  | lane kind role => cases kind <;> cases role <;>
      simp_all [physical,AtOffset,defaultLow,Octal.Binary.Short.Board.paint,par,piData,laneBase,
        pSlot,aSlot,blend,halfPi,core,yKind]
  | _ => simp_all [physical,AtOffset,defaultLow,Octal.Binary.Short.Board.paint,par,piData,core,
      pSlot,aSlot,blend]

theorem marked_hook {w : Nat} (W : Wires w) (S : Signals w) {n v : Nat}
    {c : Site w} (hc : legal c) (cc : col w n=col w (addr w c)) (off : col w n≠crownCol w)
    (big : (layout w).R<(n:Int)) (v0 : v<4) (vp : v%2=n%2)
    (h : Hook (W.rules true) (lab S) (Wires.splitAmount w true) n v) :
    v=defaultLow c.tag ∧
    (WholeAt w c.tag ((n:Int)-addr w c) ∨ Nonempty (Fires S c ((n:Int)-addr w c) v)) := by
  rcases h with ⟨h,rfl⟩|h
  · have p := (whole_iff_at w big c hc cc).mp ((W.whole_iff true n).mp h)
    exact ⟨(whole_default p).symm,.inl p⟩
  · have hr := (split_bounds w).1
    have hd : (Wires.splitAmount w true:Int)=removal w := by
      change (↑(removal w).toNat:Int)=removal w
      exact
      Int.toNat_of_nonneg (by have := (layout w).rpos;omega)
    obtain ⟨m⟩ := marked_fire hc cc off hd v0 vp h
    exact ⟨gate_color m.names,.inr ⟨m⟩⟩

end FixedOctal.Board
