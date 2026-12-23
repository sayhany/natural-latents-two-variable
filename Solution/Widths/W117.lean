import Solution.Widths.W117Part10
import Solution.Widths.W117Part13

/-! Close adjacent width intervals, then descend one weight. -/

namespace Solution.Symmetric.Ranges.W117
open stoch_to_det NaturalLatents.General Solution.Schedule
open Solution.Symmetric.Fixed Solution.Seed Solution.Seed.Rank

theorem all_widths : Clear C 7 13 (7/13) (4/3) 0 1 :=
  Clear.join first_interval <|
    Clear.join Part01.interval <| Clear.join Part02.interval <|
    Clear.join Part03.interval <| Clear.join Part04.interval <|
    Clear.join Part05.interval <| Clear.join Part06.interval <|
    Clear.join Part07.interval <| Clear.join Part08.interval <|
    Clear.join Part09.interval <| Clear.join Part10.interval <|
    Clear.join Part11.interval <| Clear.join Part12.interval <|
    Clear.join Part13.interval <| Clear.join Part14.interval <|
    Clear.join Part15.interval <| Clear.join Part16.interval <|
    Clear.join Part17.interval <| Clear.join Part18.interval <|
    Clear.join Part19.interval <| Clear.join Part20.interval <|
    Clear.join Part21.interval Part22.interval

theorem transport {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    {p : Law X Y} (hp : IsPMF p) (hc : IsConnected (support p))
    (h : BoundAt p (4/3) 4.43072426) : BoundAt p (7/6) 4.865091743 := by
  have hpaid : C.Paid (7/6) (4/3) := by
    refine Clear.paid all_widths valid ?_ ?_ ?_ ?_ shape <;> norm_num [Exposed.weight]
  refine Campaign.next_bound hp hc (works.valid allowed) more hpaid h ?_ ?_ ?_ ?_ <;>
    norm_num [Campaign.first,Campaign.second,Calibration.campaign,Menu.book,readNat,unit,S,F,P]

end Solution.Symmetric.Ranges.W117
