import MathProofs.Erdos151.RamseyWeighted97
import MathProofs.Erdos151.RamseyBudgetFloor
import MathProofs.Erdos151.RamseyPackNineteen

/-! A different supporting line for order 25. Only one 18/30 table
replaces all 479 order-25 tests on 20/45. Replay just the eight codes
of RamseyPackLower needed for this branch. -/
namespace Erdos151.ActiveCuts.RowMasks.CutSearch.PackedCuts.Slope97
open Weight97

set_option maxRecDepth 65536
set_option maxHeartbeats 800000000
set_option Elab.async false

def table : List ℕ :=
  [133122, 66561, 10256, 17440, 131588, 65800, 16768, 8768, 32864, 32912, 4106, 4101, 199680,
   163972, 98376, 25344, 20514, 12305]

private def codes : List ℕ :=
  [438706391826395769955823321088,
   16456516266411872166392169472,
   650281285778848411097665732608,
   56070596342952420245752872960,
   439943122939862661467094843392,
   16417830640220198744960074752,
   650242637931552571836376383488,
   56031910716760746824320778240]

def prices : Prices :=
  [(36941,6,7), (65933,6,2), (37005,6,3), (4877,6,2), (36965,6,13), (20645,6,2),
   (37029,6,3), (21029,6,4), (99397,6,4), (66949,6,2), (20869,6,10), (99461,6,5),
   (21253,6,5), (12377,6,4), (98393,6,4), (37017,6,3), (98457,6,2), (74009,6,7),
   (12873,6,2), (74313,6,3), (74505,6,3), (36977,6,7), (17585,6,2), (37041,6,3),
   (25649,6,5), (28721,6,9), (74833,6,3), (99409,6,2), (17809,6,2), (20881,6,5),
   (99473,6,10), (75025,6,3), (28945,6,9), (12897,6,4), (26145,6,4), (75329,6,13),
   (75521,6,7), (29441,6,9), (131662,6,2), (36942,6,3), (37006,6,7), (4878,6,2),
   (36966,6,3), (163942,6,2), (20646,6,4), (164006,6,4), (148006,6,7), (20870,6,2),
   (147846,6,3), (148230,6,3), (12378,6,2), (36954,6,3), (37018,6,13), (12570,6,4),
   (133706,6,2), (12874,6,10), (165962,6,5), (166026,6,4), (13066,6,5), (10354,6,2),
   (36978,6,3), (37042,6,7), (26674,6,5), (28722,6,9), (20882,6,4), (26898,6,4),
   (10850,6,2), (12898,6,5), (165986,6,10), (149666,6,4), (166050,6,1), (150050,6,3),
   (29218,6,9), (149890,6,13), (150274,6,7), (29442,6,9), (197196,6,5), (229452,6,9),
   (197004,6,5), (229516,6,9), (197388,6,10), (164964,6,4), (148644,6,7), (149028,6,13),
   (198212,6,4), (148868,6,3), (230532,6,9), (149252,6,4), (198404,6,1), (75864,6,7),
   (100504,6,4), (76056,6,13), (76360,6,3), (231496,6,9), (199048,6,4), (76552,6,3),
   (199432,6,2), (35952,6,2), (36016,6,2), (27696,6,10), (76880,6,3), (101520,6,5),
   (27920,6,2), (77072,6,3), (167008,6,5), (150688,6,3), (28192,6,2), (151072,6,3),
   (77376,6,7), (232512,6,9), (150912,6,7), (232576,6,9), (77568,6,4), (151296,6,4)]

theorem single {V : Type} [Fintype V] : Known V 6 18 30 [table] := by
  have cert : verify tight14 5 3 7 18 [table] codes = true := by decide +kernel
  intro G S thin size massS
  refine assemble (V := V) (k := 5) (n := 18) (e := 30) (gs := [table]) 2 54 [(3,20)]
    (by decide) (by decide) (by decide +kernel) ?_ thin size massS
  intro z mem
  obtain rfl := List.mem_singleton.mp mem
  intro H T h n m a i degree cut
  exact branch (V := V) (d := 3) (n := 18) (e := 30) (t := 7) known14
    (Verified.cons cert Verified.nil) rfl rfl h n m a i degree cut

theorem blocked : survivors table 6 6 28 false = [] :=
  Weight97.empty (ps := prices) (c := 33) (b := 252)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem floor25_of_19 {V : Type} [Fintype V] (last : Blocked family19_38 6 5 21) :
    Floor V 7 25 65 := by
  refine from_cuts (n := 25) (e := 64) 6 98 [(4,44),(5,37),(5,38),(6,30)]
    (by decide) (by decide +kernel) ?_
  intro z mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl
  · exact via_budget covered20_44 block25_20_44 rfl rfl
  · exact via_budget covered19_37 block25_19_37 rfl rfl
  · exact via_budget covered19_38 last rfl rfl
  exact via_budget single (Blocked.cons blocked Blocked.nil) rfl rfl

end Erdos151.ActiveCuts.RowMasks.CutSearch.PackedCuts.Slope97
