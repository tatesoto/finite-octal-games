import XFire
import XPlain
import XAt

namespace FixedOctal.Board
open Octal.Binary.Short Octal.Binary.Short.Board Octal.Binary.Short.Board.Literal
open Octal.Binary.Short.Board.Timing
open Moving.Bands

theorem marked_double {w : Nat} (S : Signals w) {n d v : Nat} {c : Site w}
    (hc : legal c) (cc : col w n=col w (addr w c)) (off : col w n≠Numerical.crownCol w)
    (hd : (d:Int)=removal w) (v0 : v<4) (vp : v%2=n%2)
    (h : Double (lab S) d n v) :
    ∃ a b : Site w, legal a ∧ legal b ∧ trigger a.tag b.tag=some (c.tag,v) ∧
      addr w a+addr w b+removal w=addr w c ∧
      ∃ k j : Int, Occurs (layout w).R (layout w).C a.tag k ∧
        Occurs (layout w).R (layout w).C b.tag j ∧ (n:Int)=addr w c+k+j ∧
        ∃ l m : Nat, paintValue S a k=some l ∧ paintValue S b j=some m ∧ v=(l^^^m) := by
  obtain ⟨x,y,_,_,_,he,hx,hy,_,hxy⟩ := h
  let P := paint S (low w) (low_lt w) (low_par w)
  obtain ⟨a,ha,pa⟩ := P.label_high hx
  obtain ⟨b,hb,pb⟩ := P.label_high hy
  change paintValue S a _=some _ at pa
  change paintValue S b _=some _ at pb
  have hi := paintValue_occ S pa
  have hj := paintValue_occ S pb
  have e : (n:Int)=addr w a+((x:Int)-addr w a)+(addr w b+((y:Int)-addr w b))+removal w := by omega
  have t : FormalJoin a b c := (pair_col w a b c ha hb hc).mp (by rw [←cc,e,col_pair hi hj])
  obtain ⟨u,hu,up⟩ := t.1
  have q : v%2=(Op.pair.point par a.tag b.tag%2).toNat := by
    have ra := hi.even (layout w).r_even (Numerical.even_stride w)
    have rb := hj.even (layout w).r_even (Numerical.even_stride w)
    have ma := mark_parity w a ha
    have mb := mark_parity w b hb
    have rd := (Numerical.split_bounds w).2.2.2
    unfold Op.point Op.run
    have du : par.fixed .d=1 := by decide
    rw [du,vp]
    change n%2=((Octal.Binary.Short.Board.paint par a.tag+Octal.Binary.Short.Board.paint par b.tag+1)%2).toNat
    omega
  have z := sameLow_mem (pv_labels S pa) (pv_labels S pb) (by omega : (lab S x^^^lab S y)<4)
    (by change (lab S x^^^lab S y)%2=_; rw [←hxy];exact q)
  change (lab S x^^^lab S y)∈sameLow a.tag b.tag at z
  rw [←hxy] at z
  obtain ⟨ut,un⟩ := target_ne_crown _ _ _ hu
  have cp : physical c.tag=c.tag := by
    have no := off_crown hc cc off
    unfold physical
    split <;> simp_all
  rw [ut,cp] at up
  subst u
  have hbase := ((exact_pair ha hb hc).mpr t)
    (fun s => (layout w).address (.fixed s))
    (fun i b => (layout w).address (.prim i b))
    (fun j b => (layout w).address (.aux j b))
  change Op.pair.form a b _ _ _ = _ at hbase
  unfold Op.form Op.run at hbase
  simp only [←evalAt_combine] at hbase
  have ab : addr w a+addr w b+removal w=addr w c := hbase
  exact ⟨a,b,ha,hb,firing_value hu z,ab,_,_,hi,hj,by omega,_,_,pa,pb,hxy⟩

end FixedOctal.Board
