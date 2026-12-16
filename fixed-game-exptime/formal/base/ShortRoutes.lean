import ShortFusion

/-! Names of literal endpoints for a legal circuit. -/
namespace Octal.Binary.Short.Board.Literal

variable (w : Nat)

def mode : Port w → Role
  | .key k => .fixed k
  | .prim _ => .prim
  | .aux _ => .aux

def isPrimary (s : Port w) := principal (mode w s)

def ordinary (s : Port w) := !(master (mode w s)) && !(reserved (mode w s))

def lane (k : Kind) : Port w → Site w
  | .key t => ⟨.lane k (.fixed t),none,none⟩
  | .prim i => ⟨.lane k .prim,some (i,yKind k),none⟩
  | .aux j => ⟨.lane k .aux,none,some (j,yKind k)⟩

def sumSite (final : Bool) (s : Port w) (j : A w) : Site w :=
  let code := (fromPrim (mode w s)).getD (some false)
  let slot := match s with | .prim i => some (i,false) | _ => none
  ⟨.sum final code,slot,some (j,false)⟩

def joinSite (s : Port w) (j : A w) := sumSite w true s j

theorem lane_tag (k : Kind) (s : Port w) : (lane w k s).tag = .lane k (mode w s) := by
  cases s <;> rfl

theorem lane_legal (k : Kind) (s : Port w) : legal (lane w k s) := by
  cases s <;> exact ⟨rfl,rfl⟩

theorem sum_legal (b : Bool) (s : Port w) (j : A w) : legal (sumSite w b s j) := by
  cases s with
  | key k => cases k <;> exact ⟨rfl,rfl⟩
  | _ => exact ⟨rfl,rfl⟩

theorem join_legal (s : Port w) (j : A w) : legal (joinSite w s j) := sum_legal w true s j

theorem no_master (s : Port w) : master (mode w s) = false ↔ s ≠ .key .master := by
  cases s with
  | key k => cases k <;> simp [mode,master]
  | _ => simp [mode,master]

def takeWire (s t : Port w) : Int := addr w (lane w .X t) - addr w (lane w .U s)
def fireWire (s t : Port w) (u : Int) : Int :=
  addr w (lane w .Y t) + u*(layout w).C - addr w (lane w .T s)
def addWire (s : Port w) (j : A w) (t : Port w) : Int :=
  addr w (lane w .Y t) + (10000*((n₀ w:Int)+5))*(layout w).C - addr w (joinSite w s j)
def masterWire : Int :=
  takeWire w (.key .master) (.key .master) - (layout w).C + 2*(layout w).R
def twinWire (t : Port w) : Int :=
  addr w (lane w .Y t) - 2*(layout w).R - addr w (lane w .T (.key .master))

end Octal.Binary.Short.Board.Literal
