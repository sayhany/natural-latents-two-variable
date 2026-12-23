import Solution.Verified.W167
import Solution.Verified.W175
import Solution.Verified.W180
import Solution.Verified.W200
import Solution.Verified.W220
import Solution.Verified.W225
import Solution.Verified.W233
import Solution.Verified.W250
import Solution.Widths.W100
import Solution.Widths.W117
import Solution.Widths.W133
import Solution.Widths.W150
import Solution.Schedule

/-!
# From the twelve weighted optima to the deterministic bound

For each of the eight higher weights the corresponding module in
`Verified` proves `paid` by tiling the width and fourth-moment plane.
The race parameters below convert those estimates into bounds on
the weighted optima. The four lower weights use the interval estimates
in `Widths`. See `connected` for the entire descent.
-/

namespace Solution.Schedule
open NaturalLatents.General stoch_to_det Solution.Symmetric

-- Each race has the same arithmetic obligations. Supply the rebate,
-- the four information prices, the fraction of the shift used and the
-- two triples witnessing Seed.Funded. The shift itself is determined
-- by the weight b and exponent a through Seed.Rule.basis.
local macro "check_race " paid:ident "[" curve:ident "," target:ident "]" b:term:max a:term:max
    v:term:max eta:term:max xi:term:max u:term:max t:term:max r:term:max : tactic =>
  `(tactic|
    refine ⟨$paid, ?_, ?_, ?_, ?_, ?_, ?_,
      ⟨$v, $eta, $xi, (3*$a-1-2*$b)/(6*$a*(1+$b)), $u,
       ⟨?_, ?_, ?_, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ⟨$t, $r, ?_⟩, ?_, ?_⟩⟩,
       ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩ <;>
      norm_num [$curve:ident, Profile.ρ, Basis.Level.deg, Basis.Level.gain, $target:ident,
        Target.g, Target.κ, Target.β, Target.C, Target.U, Target.ς,
        Profile.cut, Profile.upper, Profile.floor, Pair.individual, Pair.threshold, Seed.odds,
        Seed.Funded, Seed.funding, Seed.pay, Seed.quartic, max_def, min_def,
        Seed.rebate, Exposed.weight, priceCap, lastTerms, Seed.squareError, Seed.errorForm])

section
set_option maxHeartbeats 1000000

private lemma race250 : Race W250.curve W250.target (5/2) 5.24237 1.84921486 0 .four := by
  check_race W250.paid [W250.curve, W250.target] (5/2) 5.24237
    0.25917041 0.67020086 ⟨0.95455239,0.89244718,0.80693405⟩ 1
    ⟨0.8,0.89,0.967⟩ ⟨0.47944564,0.57389388,0.68865566⟩

private lemma race233 : Race W233.curve W233.target (7/3) 4.68113 2.18550609 0.17910295 .four := by
  check_race W233.paid [W233.curve, W233.target] (7/3) 4.68113
    0.29200472 0.64721402 ⟨0.94858004,0.88873113,0.78818089⟩ 1
    ⟨0.72,0.836,0.967⟩ ⟨0.48536404,0.56810092,0.68208017⟩

private lemma race225 : Race W225.curve W225.target (9/4) 4.60072 2.28572692 0.10259218 .four := by
  check_race W225.paid [W225.curve, W225.target] (9/4) 4.60072
    0.29739903 0.6436516 ⟨0.95039637,0.89492916,0.78745761⟩ 1
    ⟨0.72,0.836,0.967⟩ ⟨0.47814872,0.55423398,0.67714914⟩

private lemma race220 : Race W220.curve W220.target (11/5) 4.46282 2.40202375 0.07791708 .four := by
  check_race W220.paid [W220.curve, W220.target] (11/5) 4.46282
    0.30712609 0.63736781 ⟨0.94974553,0.89528999,0.78238975⟩ 0.99999258
    ⟨0.72,0.836,0.967⟩ ⟨0.47380298,0.54675758,0.67474029⟩

private lemma race200 : Race W200.curve W200.target (2) 4.20145 2.75573253 0.39694495 .four := by
  check_race W200.paid [W200.curve, W200.target] (2) 4.20145
    0.32740903 0.62480876 ⟨0.95251807,0.90455329,0.77597679⟩ 1
    ⟨0.72,0.836,0.967⟩ ⟨0.45600951,0.51916118,0.6634141⟩

private lemma race180 : Race W180.curve W180.target (9/5) 4.00002 3.15804476 0.45584167 .four := by
  check_race W180.paid [W180.curve, W180.target] (9/5) 4.00002
    0.34494822 0.61449264 ⟨0.95573444,0.90665859,0.77214899⟩ 1
    ⟨0.72,0.836,0.967⟩ ⟨0.43886044,0.50522779,0.65165287⟩

private lemma race175 : Race W175.curve W175.target (7/4) 4.00003 3.22914439 0.11526519 .four := by
  check_race W175.paid [W175.curve, W175.target] (7/4) 4.00003
    0.3449473 0.61449316 ⟨0.9572939,0.90776623,0.7740279⟩ 1
    ⟨0.72,0.836,0.967⟩ ⟨0.4351198,0.50358345,0.64881086⟩

private lemma race167 : Race W167.curve W167.target (5/3) 3.90649 3.4518225 0.20774923 .three := by
  check_race W167.paid [W167.curve, W167.target] (5/3) 3.90649
    0.35374029 0.60949556 ⟨0.95817693,0.90619474,0.77133544⟩ 0.99999937
    ⟨0.72,0.836,0.967⟩ ⟨0.42817351,0.50069532,0.6443838⟩

end

theorem connected {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    {p : Law X Y} (hp : IsPMF p) (hc : IsConnected (support p)) :
    TNat p ≤ 5.447985627*tauNat p := by
  have h250 : BoundAt p (5/2) 3.00956213 := by
    apply last hp hc race250 <;>
      norm_num [med,red,W250.target,Target.β,Target.ς,Exposed.weight]
  have h233 : BoundAt p (7/3) 3.1186444 := by
    apply step hp hc race233 h250 (w:=0.30229544)
      (δ:=(1-Exposed.weight (5/2)/Exposed.weight (7/3))/W233.target.ς) <;>
      norm_num [med,red,W233.target,Target.β,Target.ς,Exposed.weight]
  have h220 : BoundAt p (11/5) 3.220141782 := by
    apply consecutive hp hc race220 race225 h233
      (w:=0.09459749758) 0.15803344505 2.88873365514 0.00906887926
      ((1-Exposed.weight (9/4)/Exposed.weight (11/5))/W220.target.ς)
      ((1-Exposed.weight (7/3)/Exposed.weight (9/4))/W225.target.ς) <;>
      norm_num [med,red,W220.target,W225.target,Target.β,Target.ς,Exposed.weight]
  have h180 : BoundAt p (9/5) 3.642670049 := by
    apply consecutive hp hc race180 race200 h220
      (w:=0.23929005666) 0.19062279697 2.59408397139 0.0013395708
      ((1-Exposed.weight 2/Exposed.weight (9/5))/W180.target.ς)
      ((1-Exposed.weight (11/5)/Exposed.weight 2)/W200.target.ς) <;>
      norm_num [med,red,W180.target,W200.target,Target.β,Target.ς,Exposed.weight]
  have h175 : BoundAt p (7/4) 3.708701587 := by
    apply step hp hc race175 h180 (w:=0.0807004566)
      (δ:=(1-Exposed.weight (9/5)/Exposed.weight (7/4))/W175.target.ς) <;>
      norm_num [med,red,W175.target,Target.β,Target.ς,Exposed.weight]
  have h167 : BoundAt p (5/3) 3.830002431 := by
    apply step hp hc race167 h175 (w:=0.1217920416)
      (δ:=(1-Exposed.weight (7/4)/Exposed.weight (5/3))/W167.target.ς) <;>
      norm_num [med,red,W167.target,Target.β,Target.ς,Exposed.weight]
  have h150 := Ranges.W150.transport hp hc h167
  have h133 := Ranges.W133.transport hp hc h150
  have h117 := Ranges.W117.transport hp hc h133
  have h100 := Ranges.W100.transport hp hc h117
  exact finish hp h100

end Solution.Schedule
