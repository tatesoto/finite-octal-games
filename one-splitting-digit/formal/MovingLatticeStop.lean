import MovingLatticeTable

/-! Stop proof. The pure plane is used only for comparison. The
implemented equations refer to earlier stop cells, not to a precomputed
stopping time. Arbitrary recurrences on the finite alphabet are allowed. -/
namespace Moving.Lattice
open Moving.Early Moving.Frame Moving.Assembly

variable {α : Type} {L n : Nat} {r : Rule α} {h : Flags α}
  {V : Key α → Sig}

theorem arguments (eq : ∀ m, m<n → ∀ i, V i m ↔ value r h L i m) :
    localArg L V n=pins r h L n := by
  funext p
  apply propext
  cases p with
  | tap d => cases d <;> exact Iff.rfl
  | prev i => exact and_congr_right (fun _ => eq _ (by omega) i)
  | add i j =>
    constructor
    · rintro ⟨a,b,⟨ha,hu⟩,⟨hb,hv⟩,he⟩
      exact ⟨a,b,⟨ha,(eq a (by omega) i).mp hu⟩,⟨hb,(eq b (by omega) j).mp hv⟩,he⟩
    · rintro ⟨a,b,⟨ha,hu⟩,⟨hb,hv⟩,he⟩
      exact ⟨a,b,⟨ha,(eq a (by omega) i).mpr hu⟩,⟨hb,(eq b (by omega) j).mpr hv⟩,he⟩

theorem before_stop (hl : 0<L) (e : System.Logic L (table r h) V)
    (cl : Reader.Clear (V (.out 2)) n) (k : Key α) :
    V k n ↔ value r h L k n := by
  induction n using Nat.strongRecOn generalizing k with
  | ind n ih =>
    have hx := arguments (L:=L) (V:=V) (r:=r) (h:=h) (n:=n)
      (fun m hm i => ih m hm (cl.down (Nat.le_of_lt hm)) i)
    rw [e,solved r h hl,table,Reader.opened (embedded r h) e n,
      or_iff_right_iff_imp.mpr (fun _ => cl),and_iff_right cl]
    exact and_congr_right fun _ => by rw [hx];rfl

theorem observed (hl : 0<L) (e : System.Logic L (table r h) V) (j : Fin 3) (t : Nat) :
    V (.out j) t ↔ Reader.Clear (V (.out 2)) t ∧ mark r L (h j) t := by
  constructor
  · intro z
    have a := ((e (.out j) t).mp z).2.1
    have cl := (Reader.opened (embedded r h) e t).mp (a.resolve_left id)
    exact ⟨cl,(before_stop hl e cl _).mp z⟩
  · exact fun ⟨cl,u⟩ => (before_stop hl e cl _).mpr u

theorem stop (hl : 0<L) (e : System.Logic L (table r h) V) :
    Reader.Seen (V (.out 2)) ↔ ∃ n, mark r L (h 2) n := by
  constructor
  · exact fun ⟨n,_,v⟩ => ⟨n,((observed hl e 2 n).mp v).2⟩
  · rintro ⟨n,v⟩
    by_cases z : Reader.Seen (V (.out 2))
    · exact z
    · have cl : Reader.Clear (V (.out 2)) n := fun ⟨i,hi,he,_⟩ => z ⟨i,hi,he⟩
      exact ⟨n,late (r:=r) (h:=h) (L:=L) (.out 2) v,(observed hl e 2 n).mpr ⟨cl,v⟩⟩

theorem survives (hl : 0<L) (e : System.Logic L (table r h) V) (j : Fin 3)
    (order : ∀ u v, mark r L (h 2) u → mark r L (h j) v → v≤u) :
    V (.out j)=mark r L (h j) := by
  funext n
  apply propext
  rw [observed hl e j n]
  refine ⟨And.right,fun v => ⟨?_,v⟩⟩
  rintro ⟨u,_,hu,he⟩
  have := order u n ((observed hl e 2 u).mp hu).2 v
  omega

theorem quiet (e : System.Logic L (table r h) V) (z : Reader.Seen (V (.out 2)))
    (k : Key α) (ns : ∀ i, k≠.src i) : Stable (V k) := by
  by_cases a : k=.always
  · subst k
    refine ⟨51,fun m hm => ?_⟩
    exact propext (iff_of_true ((e _ _).mpr ⟨hm,.inl trivial,trivial⟩)
      ((e _ _).mpr ⟨Nat.le_refl _,.inl trivial,trivial⟩))
  · have bad : ¬immune k := by
      cases k with
      | src i => exact False.elim (ns i rfl)
      | always => exact False.elim (a rfl)
      | _ => exact id
    obtain ⟨t,ht,hs⟩ := z
    have off (m : Nat) (hm : t+51≤m) : ¬V k m := by
      intro v
      have h' := ((e k m).mp v).2.1.resolve_left bad
      exact (Reader.opened (embedded r h) e m).mp h' ⟨t,ht,hs,hm⟩
    exact ⟨t+51,fun n hn => propext (iff_of_false (off n hn) (off _ (Nat.le_refl _)))⟩

end Moving.Lattice
