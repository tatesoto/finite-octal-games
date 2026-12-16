import One17Generic

namespace StopOctal.One17

theorem same_allow {ws : List Wire} {t : Nat} (h : span ws<amount (.seed t 0)) (j n : Nat) :
    allow (addSeed ws t) j n ↔ allow (rules (.seed t 0 :: ws)) j n :=
  capAllow (w:=.seed t 0) (ws:=ws) h j n

theorem same_game {ws : List Wire} {t : Nat} (h : span ws<amount (.seed t 0)) :
    game (addSeed ws t)=game (rules (.seed t 0 :: ws)) :=
  agree (R:=addSeed ws t) (S:=rules (.seed t 0 :: ws)) (same_allow h)

end StopOctal.One17
