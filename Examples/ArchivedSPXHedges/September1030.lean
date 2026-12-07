import Examples.ArchivedSPXDual.Common
import Examples.ArchivedSPXPrimal.September1030
import DufetelleMath.MathematicalFinance.TwoFixingHedgeCertificate
import Mathlib.Data.Fin.VecNotation

/-! Generated from the exact V13 portfolio data at the September1030 snapshot. -/

namespace DufetelleMath.Examples.ArchivedSPXPrimal.SemiStatic.September1030

open MathematicalFinance DufetelleMath.MeasureTheory DufetelleMath.Optimization
open scoped BigOperators

namespace Case054

private def firstFixing : Fixing := { September1030.fixing0 with forward := (87169400 / 19909), discount := (19909 / 20000) }

private def lastFixing : Fixing := { September1030.fixing1 with forward := (87057600 / 19823), discount := (19823 / 20000) }

def contract : ThresholdPayoff := thresholdContract .autocall firstFixing lastFixing

def firstStrip : FixingPutStrip (Fin 11) where
  strike := ![
    (776451 / 871694),
    (398180 / 435847),
    (816269 / 871694),
    (418089 / 435847),
    (856087 / 871694),
    (437998 / 435847),
    (895905 / 871694),
    (457907 / 435847),
    (935723 / 871694),
    (477816 / 435847),
    (975541 / 871694)]
  quote := ![
    ⟨some (500 / 435847), some (520 / 435847)⟩,
    ⟨some (760 / 435847), some (790 / 435847)⟩,
    ⟨some (1270 / 435847), some (1300 / 435847)⟩,
    ⟨some (2290 / 435847), some (2330 / 435847)⟩,
    ⟨some (4240 / 435847), some (4300 / 435847)⟩,
    ⟨some (7790 / 435847), some (7890 / 435847)⟩,
    ⟨some (13780 / 435847), some (14020 / 435847)⟩,
    ⟨some (22260 / 435847), some (22550 / 435847)⟩,
    ⟨some (31920 / 435847), some (32220 / 435847)⟩,
    ⟨some (41820 / 435847), some (42120 / 435847)⟩,
    ⟨some (51750 / 435847), some (52050 / 435847)⟩]

def lastStrip : FixingPutStrip (Fin 11) where
  strike := ![
    (257699 / 290192),
    (99115 / 108822),
    (812743 / 870576),
    (19823 / 20728),
    (852389 / 870576),
    (218053 / 217644),
    (297345 / 290192),
    (455929 / 435288),
    (931681 / 870576),
    (19823 / 18137),
    (138761 / 124368)]
  quote := ![
    ⟨some (115 / 36274), some (235 / 72548)⟩,
    ⟨some (985 / 217644), some (335 / 72548)⟩,
    ⟨some (725 / 108822), some (35 / 5182)⟩,
    ⟨some (545 / 54411), some (1105 / 108822)⟩,
    ⟨some (275 / 18137), some (1675 / 108822)⟩,
    ⟨some (715 / 31092), some (1265 / 54411)⟩,
    ⟨some (7555 / 217644), some (2545 / 72548)⟩,
    ⟨some (3705 / 72548), some (2810 / 54411)⟩,
    ⟨some (15475 / 217644), some (5205 / 72548)⟩,
    ⟨some (3375 / 36274), some (20395 / 217644)⟩,
    ⟨some (2095 / 18137), some (25285 / 217644)⟩]

def firstGrid : RationalCutGrid 11 where
  cut := ![
    0,
    (776451 / 871694),
    (398180 / 435847),
    (816269 / 871694),
    (418089 / 435847),
    (856087 / 871694),
    (437998 / 435847),
    (895905 / 871694),
    (457907 / 435847),
    (935723 / 871694),
    (477816 / 435847),
    (975541 / 871694)]
  zero := by decide +kernel
  increasing := by unfold StrictMono; decide +kernel

def lastGrid : RationalCutGrid 12 where
  cut := ![
    0,
    (257699 / 290192),
    (654159 / 725480),
    (99115 / 108822),
    (812743 / 870576),
    (19823 / 20728),
    (852389 / 870576),
    (218053 / 217644),
    (297345 / 290192),
    (455929 / 435288),
    (931681 / 870576),
    (19823 / 18137),
    (138761 / 124368)]
  zero := by decide +kernel
  increasing := by unfold StrictMono; decide +kernel

namespace Upper

def payout : ThresholdPayoff := contract

def hedge : TwoFixingHedge (Fin 12) (Fin 11) (Fin 11) where
  cash := (258817 / 250000)
  forward := 0
  first := ![
    0,
    0,
    0,
    0,
    0,
    (-210377 / 125000),
    (398953 / 625000),
    0,
    0,
    0,
    0]
  last := ![
    (1469097 / 156250),
    (-1142631 / 78125),
    (326466 / 78125),
    0,
    0,
    0,
    (163233 / 156250),
    0,
    0,
    0,
    0]
  delta := ![
    (163233 / 156250),
    (163233 / 156250),
    (163233 / 156250),
    (163233 / 156250),
    (163233 / 156250),
    (163233 / 156250),
    0,
    0,
    0,
    0,
    0,
    0]

def cost : ℚ := (114938977311 / 108961750000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : hedge.verify firstStrip lastStrip payout firstGrid.cell lastGrid.cell cost = true := by
  decide +kernel

def certified : TwoFixingHedge.Instance 11 12 (Fin 11) (Fin 11) :=
  ⟨firstGrid, lastGrid, firstStrip, lastStrip, payout, hedge, cost, accepted⟩

theorem witness_gap :
    0 ≤ cost - (September1030.Fixings01Autocall.highLaw.price September1030.Fixings01Autocall.contract) ∧ cost - (September1030.Fixings01Autocall.highLaw.price September1030.Fixings01Autocall.contract) ≤ (1 / 100000 : ℚ) := by
  rw [September1030.Fixings01Autocall.high_price]
  decide +kernel

end Upper

namespace Lower

def payout : ThresholdPayoff := contract.scale (-1)

def hedge : TwoFixingHedge (Fin 12) (Fin 11) (Fin 11) where
  cash := (-902436903991995571 / 871694000000000000)
  forward := 0
  first := ![
    0,
    0,
    0,
    0,
    (1540055490281 / 1000000000000),
    (-1540055490281 / 1000000000000),
    0,
    0,
    0,
    0,
    0]
  last := ![
    0,
    (-6450176727273 / 1000000000000),
    (1859866909091 / 250000000000),
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0]
  delta := ![
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0]

def cost : ℚ := (-32459156931455948790499 / 31619828156000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : hedge.verify firstStrip lastStrip payout firstGrid.cell lastGrid.cell cost = true := by
  decide +kernel

def certified : TwoFixingHedge.Instance 11 12 (Fin 11) (Fin 11) :=
  ⟨firstGrid, lastGrid, firstStrip, lastStrip, payout, hedge, cost, accepted⟩

theorem witness_gap :
    0 ≤ cost - (-(September1030.Fixings01Autocall.lowLaw.price September1030.Fixings01Autocall.contract)) ∧ cost - (-(September1030.Fixings01Autocall.lowLaw.price September1030.Fixings01Autocall.contract)) ≤ (1 / 100000 : ℚ) := by
  rw [September1030.Fixings01Autocall.low_price]
  decide +kernel

end Lower

end Case054

namespace Case055

private def firstFixing : Fixing := { September1030.fixing0 with forward := (87169400 / 19909), discount := (19909 / 20000) }

private def lastFixing : Fixing := { September1030.fixing1 with forward := (87057600 / 19823), discount := (19823 / 20000) }

def contract : ThresholdPayoff := thresholdContract .memory firstFixing lastFixing

def firstStrip : FixingPutStrip (Fin 11) where
  strike := ![
    (776451 / 871694),
    (398180 / 435847),
    (816269 / 871694),
    (418089 / 435847),
    (856087 / 871694),
    (437998 / 435847),
    (895905 / 871694),
    (457907 / 435847),
    (935723 / 871694),
    (477816 / 435847),
    (975541 / 871694)]
  quote := ![
    ⟨some (500 / 435847), some (520 / 435847)⟩,
    ⟨some (760 / 435847), some (790 / 435847)⟩,
    ⟨some (1270 / 435847), some (1300 / 435847)⟩,
    ⟨some (2290 / 435847), some (2330 / 435847)⟩,
    ⟨some (4240 / 435847), some (4300 / 435847)⟩,
    ⟨some (7790 / 435847), some (7890 / 435847)⟩,
    ⟨some (13780 / 435847), some (14020 / 435847)⟩,
    ⟨some (22260 / 435847), some (22550 / 435847)⟩,
    ⟨some (31920 / 435847), some (32220 / 435847)⟩,
    ⟨some (41820 / 435847), some (42120 / 435847)⟩,
    ⟨some (51750 / 435847), some (52050 / 435847)⟩]

def lastStrip : FixingPutStrip (Fin 11) where
  strike := ![
    (257699 / 290192),
    (99115 / 108822),
    (812743 / 870576),
    (19823 / 20728),
    (852389 / 870576),
    (218053 / 217644),
    (297345 / 290192),
    (455929 / 435288),
    (931681 / 870576),
    (19823 / 18137),
    (138761 / 124368)]
  quote := ![
    ⟨some (115 / 36274), some (235 / 72548)⟩,
    ⟨some (985 / 217644), some (335 / 72548)⟩,
    ⟨some (725 / 108822), some (35 / 5182)⟩,
    ⟨some (545 / 54411), some (1105 / 108822)⟩,
    ⟨some (275 / 18137), some (1675 / 108822)⟩,
    ⟨some (715 / 31092), some (1265 / 54411)⟩,
    ⟨some (7555 / 217644), some (2545 / 72548)⟩,
    ⟨some (3705 / 72548), some (2810 / 54411)⟩,
    ⟨some (15475 / 217644), some (5205 / 72548)⟩,
    ⟨some (3375 / 36274), some (20395 / 217644)⟩,
    ⟨some (2095 / 18137), some (25285 / 217644)⟩]

def firstGrid : RationalCutGrid 12 where
  cut := ![
    0,
    (776451 / 871694),
    (398180 / 435847),
    (816269 / 871694),
    (4160981 / 4358470),
    (418089 / 435847),
    (856087 / 871694),
    (437998 / 435847),
    (895905 / 871694),
    (457907 / 435847),
    (935723 / 871694),
    (477816 / 435847),
    (975541 / 871694)]
  zero := by decide +kernel
  increasing := by unfold StrictMono; decide +kernel

def lastGrid : RationalCutGrid 13 where
  cut := ![
    0,
    (257699 / 290192),
    (654159 / 725480),
    (99115 / 108822),
    (812743 / 870576),
    (4143007 / 4352880),
    (19823 / 20728),
    (852389 / 870576),
    (218053 / 217644),
    (297345 / 290192),
    (455929 / 435288),
    (931681 / 870576),
    (19823 / 18137),
    (138761 / 124368)]
  zero := by decide +kernel
  increasing := by unfold StrictMono; decide +kernel

namespace Upper

def payout : ThresholdPayoff := contract

def hedge : TwoFixingHedge (Fin 13) (Fin 11) (Fin 11) where
  cash := (389042840112756205793311 / 379437937872000000000000)
  forward := 0
  first := ![
    0,
    (7 / 1000000000000),
    (-1 / 125000000000),
    (-338095455221 / 500000000000),
    (112698485073 / 1000000000000),
    (-1182106335811 / 1000000000000),
    (170413450867 / 250000000000),
    (1 / 1000000000000),
    0,
    0,
    0]
  last := ![
    (2327632791081 / 1000000000000),
    (-3959319452793 / 1000000000000),
    (2846289959607 / 1000000000000),
    (-531061915119 / 250000000000),
    (204595915119 / 500000000000),
    (1 / 1000000000000),
    (250226266171 / 500000000000),
    (1 / 1000000000000),
    (-1 / 1000000000000),
    0,
    0]
  delta := ![
    (1063944957711 / 1000000000000),
    (1063944957711 / 1000000000000),
    (1063944957711 / 1000000000000),
    (1063944957711 / 1000000000000),
    (500452532343 / 1000000000000),
    (500452532343 / 1000000000000),
    (250226266171 / 500000000000),
    0,
    0,
    0,
    0,
    0,
    0]

def cost : ℚ := (392753809898474400398011 / 379437937872000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : hedge.verify firstStrip lastStrip payout firstGrid.cell lastGrid.cell cost = true := by
  decide +kernel

def certified : TwoFixingHedge.Instance 12 13 (Fin 11) (Fin 11) :=
  ⟨firstGrid, lastGrid, firstStrip, lastStrip, payout, hedge, cost, accepted⟩

theorem witness_gap :
    0 ≤ cost - (September1030.Fixings01Memory.highLaw.price September1030.Fixings01Memory.contract) ∧ cost - (September1030.Fixings01Memory.highLaw.price September1030.Fixings01Memory.contract) ≤ (1 / 100000 : ℚ) := by
  rw [September1030.Fixings01Memory.high_price]
  decide +kernel

end Upper

namespace Lower

def payout : ThresholdPayoff := contract.scale (-1)

def hedge : TwoFixingHedge (Fin 13) (Fin 11) (Fin 11) where
  cash := (-53316111548545126517687 / 45171183080000000000000)
  forward := (8682606383 / 62500000000)
  first := ![
    (-70314999781 / 500000000000),
    0,
    0,
    (-102309723927 / 125000000000),
    (2071021525941 / 1000000000000),
    (-556811016199 / 500000000000),
    0,
    0,
    0,
    0,
    0]
  last := ![
    0,
    (-1386691172147 / 500000000000),
    (3901594955513 / 1000000000000),
    (-889098893617 / 500000000000),
    (1639276085107 / 1000000000000),
    0,
    0,
    0,
    0,
    0,
    (8682606383 / 62500000000)]
  delta := ![
    (8682606383 / 62500000000),
    0,
    0,
    0,
    0,
    (8682606383 / 62500000000),
    (8682606383 / 62500000000),
    (8682606383 / 62500000000),
    (8682606383 / 62500000000),
    (8682606383 / 62500000000),
    (8682606383 / 62500000000),
    (8682606383 / 62500000000),
    0]

def cost : ℚ := (-956149081305911540341687 / 948594844680000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : hedge.verify firstStrip lastStrip payout firstGrid.cell lastGrid.cell cost = true := by
  decide +kernel

def certified : TwoFixingHedge.Instance 12 13 (Fin 11) (Fin 11) :=
  ⟨firstGrid, lastGrid, firstStrip, lastStrip, payout, hedge, cost, accepted⟩

theorem witness_gap :
    0 ≤ cost - (-(September1030.Fixings01Memory.lowLaw.price September1030.Fixings01Memory.contract)) ∧ cost - (-(September1030.Fixings01Memory.lowLaw.price September1030.Fixings01Memory.contract)) ≤ (1 / 100000 : ℚ) := by
  rw [September1030.Fixings01Memory.low_price]
  decide +kernel

end Lower

end Case055

namespace Case056

private def firstFixing : Fixing := { September1030.fixing0 with forward := (87169400 / 19909), discount := (19909 / 20000) }

private def lastFixing : Fixing := { September1030.fixing2 with forward := (43480200 / 9869), discount := (9869 / 10000) }

def contract : ThresholdPayoff := thresholdContract .autocall firstFixing lastFixing

def firstStrip : FixingPutStrip (Fin 11) where
  strike := ![
    (776451 / 871694),
    (398180 / 435847),
    (816269 / 871694),
    (418089 / 435847),
    (856087 / 871694),
    (437998 / 435847),
    (895905 / 871694),
    (457907 / 435847),
    (935723 / 871694),
    (477816 / 435847),
    (975541 / 871694)]
  quote := ![
    ⟨some (500 / 435847), some (520 / 435847)⟩,
    ⟨some (760 / 435847), some (790 / 435847)⟩,
    ⟨some (1270 / 435847), some (1300 / 435847)⟩,
    ⟨some (2290 / 435847), some (2330 / 435847)⟩,
    ⟨some (4240 / 435847), some (4300 / 435847)⟩,
    ⟨some (7790 / 435847), some (7890 / 435847)⟩,
    ⟨some (13780 / 435847), some (14020 / 435847)⟩,
    ⟨some (22260 / 435847), some (22550 / 435847)⟩,
    ⟨some (31920 / 435847), some (32220 / 435847)⟩,
    ⟨some (41820 / 435847), some (42120 / 435847)⟩,
    ⟨some (51750 / 435847), some (52050 / 435847)⟩]

def lastStrip : FixingPutStrip (Fin 11) where
  strike := ![
    (128297 / 144934),
    (197380 / 217401),
    (404629 / 434802),
    (69083 / 72467),
    (424367 / 434802),
    (217118 / 217401),
    (148035 / 144934),
    (226987 / 217401),
    (463843 / 434802),
    (78952 / 72467),
    (483581 / 434802)]
  quote := ![
    ⟨some (1205 / 217401), some (1220 / 217401)⟩,
    ⟨some (1615 / 217401), some (545 / 72467)⟩,
    ⟨some (2195 / 217401), some (2225 / 217401)⟩,
    ⟨some (1010 / 72467), some (3070 / 217401)⟩,
    ⟨some (1400 / 72467), some (1415 / 72467)⟩,
    ⟨some (1950 / 72467), some (1965 / 72467)⟩,
    ⟨some (2715 / 72467), some (8215 / 217401)⟩,
    ⟨some (3765 / 72467), some (11365 / 217401)⟩,
    ⟨some (15205 / 217401), some (15350 / 217401)⟩,
    ⟨some (19675 / 217401), some (19825 / 217401)⟩,
    ⟨some (8145 / 72467), some (8195 / 72467)⟩]

def firstGrid : RationalCutGrid 11 where
  cut := ![
    0,
    (776451 / 871694),
    (398180 / 435847),
    (816269 / 871694),
    (418089 / 435847),
    (856087 / 871694),
    (437998 / 435847),
    (895905 / 871694),
    (457907 / 435847),
    (935723 / 871694),
    (477816 / 435847),
    (975541 / 871694)]
  zero := by decide +kernel
  increasing := by unfold StrictMono; decide +kernel

def lastGrid : RationalCutGrid 12 where
  cut := ![
    0,
    (128297 / 144934),
    (325677 / 362335),
    (197380 / 217401),
    (404629 / 434802),
    (69083 / 72467),
    (424367 / 434802),
    (217118 / 217401),
    (148035 / 144934),
    (226987 / 217401),
    (463843 / 434802),
    (78952 / 72467),
    (483581 / 434802)]
  zero := by decide +kernel
  increasing := by unfold StrictMono; decide +kernel

namespace Upper

def payout : ThresholdPayoff := contract

def hedge : TwoFixingHedge (Fin 12) (Fin 11) (Fin 11) where
  cash := (196190685364795116518029 / 189507147294000000000000)
  forward := 0
  first := ![
    0,
    0,
    0,
    0,
    0,
    (-515091909091 / 500000000000),
    0,
    0,
    0,
    0,
    0]
  last := ![
    (2568057 / 250000),
    (-3164675309091 / 200000000000),
    (4520964727273 / 1000000000000),
    0,
    0,
    0,
    (107459909091 / 250000000000),
    (300172090909 / 500000000000),
    0,
    0,
    0]
  delta := ![
    (515091909091 / 500000000000),
    (515091909091 / 500000000000),
    (515091909091 / 500000000000),
    (515091909091 / 500000000000),
    (515091909091 / 500000000000),
    (515091909091 / 500000000000),
    0,
    0,
    0,
    0,
    0,
    0]

def cost : ℚ := (66381215029931205980963 / 63169049098000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : hedge.verify firstStrip lastStrip payout firstGrid.cell lastGrid.cell cost = true := by
  decide +kernel

def certified : TwoFixingHedge.Instance 11 12 (Fin 11) (Fin 11) :=
  ⟨firstGrid, lastGrid, firstStrip, lastStrip, payout, hedge, cost, accepted⟩

theorem witness_gap :
    0 ≤ cost - (September1030.Fixings02Autocall.highLaw.price September1030.Fixings02Autocall.contract) ∧ cost - (September1030.Fixings02Autocall.highLaw.price September1030.Fixings02Autocall.contract) ≤ (1 / 100000 : ℚ) := by
  rw [September1030.Fixings02Autocall.high_price]
  decide +kernel

end Upper

namespace Lower

def payout : ThresholdPayoff := contract.scale (-1)

def hedge : TwoFixingHedge (Fin 12) (Fin 11) (Fin 11) where
  cash := (-2615875804862665560343 / 2526761963920000000000)
  forward := 0
  first := ![
    0,
    0,
    0,
    0,
    (133908731207 / 100000000000),
    (-133908731207 / 100000000000),
    0,
    0,
    0,
    0,
    0]
  last := ![
    0,
    (-6442975090909 / 1000000000000),
    (1486232290909 / 200000000000),
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0]
  delta := ![
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0]

def cost : ℚ := (-12858676292715857938591 / 12633809819600000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : hedge.verify firstStrip lastStrip payout firstGrid.cell lastGrid.cell cost = true := by
  decide +kernel

def certified : TwoFixingHedge.Instance 11 12 (Fin 11) (Fin 11) :=
  ⟨firstGrid, lastGrid, firstStrip, lastStrip, payout, hedge, cost, accepted⟩

theorem witness_gap :
    0 ≤ cost - (-(September1030.Fixings02Autocall.lowLaw.price September1030.Fixings02Autocall.contract)) ∧ cost - (-(September1030.Fixings02Autocall.lowLaw.price September1030.Fixings02Autocall.contract)) ≤ (1 / 100000 : ℚ) := by
  rw [September1030.Fixings02Autocall.low_price]
  decide +kernel

end Lower

end Case056

namespace Case057

private def firstFixing : Fixing := { September1030.fixing0 with forward := (87169400 / 19909), discount := (19909 / 20000) }

private def lastFixing : Fixing := { September1030.fixing2 with forward := (43480200 / 9869), discount := (9869 / 10000) }

def contract : ThresholdPayoff := thresholdContract .memory firstFixing lastFixing

def firstStrip : FixingPutStrip (Fin 11) where
  strike := ![
    (776451 / 871694),
    (398180 / 435847),
    (816269 / 871694),
    (418089 / 435847),
    (856087 / 871694),
    (437998 / 435847),
    (895905 / 871694),
    (457907 / 435847),
    (935723 / 871694),
    (477816 / 435847),
    (975541 / 871694)]
  quote := ![
    ⟨some (500 / 435847), some (520 / 435847)⟩,
    ⟨some (760 / 435847), some (790 / 435847)⟩,
    ⟨some (1270 / 435847), some (1300 / 435847)⟩,
    ⟨some (2290 / 435847), some (2330 / 435847)⟩,
    ⟨some (4240 / 435847), some (4300 / 435847)⟩,
    ⟨some (7790 / 435847), some (7890 / 435847)⟩,
    ⟨some (13780 / 435847), some (14020 / 435847)⟩,
    ⟨some (22260 / 435847), some (22550 / 435847)⟩,
    ⟨some (31920 / 435847), some (32220 / 435847)⟩,
    ⟨some (41820 / 435847), some (42120 / 435847)⟩,
    ⟨some (51750 / 435847), some (52050 / 435847)⟩]

def lastStrip : FixingPutStrip (Fin 11) where
  strike := ![
    (128297 / 144934),
    (197380 / 217401),
    (404629 / 434802),
    (69083 / 72467),
    (424367 / 434802),
    (217118 / 217401),
    (148035 / 144934),
    (226987 / 217401),
    (463843 / 434802),
    (78952 / 72467),
    (483581 / 434802)]
  quote := ![
    ⟨some (1205 / 217401), some (1220 / 217401)⟩,
    ⟨some (1615 / 217401), some (545 / 72467)⟩,
    ⟨some (2195 / 217401), some (2225 / 217401)⟩,
    ⟨some (1010 / 72467), some (3070 / 217401)⟩,
    ⟨some (1400 / 72467), some (1415 / 72467)⟩,
    ⟨some (1950 / 72467), some (1965 / 72467)⟩,
    ⟨some (2715 / 72467), some (8215 / 217401)⟩,
    ⟨some (3765 / 72467), some (11365 / 217401)⟩,
    ⟨some (15205 / 217401), some (15350 / 217401)⟩,
    ⟨some (19675 / 217401), some (19825 / 217401)⟩,
    ⟨some (8145 / 72467), some (8195 / 72467)⟩]

def firstGrid : RationalCutGrid 12 where
  cut := ![
    0,
    (776451 / 871694),
    (398180 / 435847),
    (816269 / 871694),
    (4160981 / 4358470),
    (418089 / 435847),
    (856087 / 871694),
    (437998 / 435847),
    (895905 / 871694),
    (457907 / 435847),
    (935723 / 871694),
    (477816 / 435847),
    (975541 / 871694)]
  zero := by decide +kernel
  increasing := by unfold StrictMono; decide +kernel

def lastGrid : RationalCutGrid 13 where
  cut := ![
    0,
    (128297 / 144934),
    (325677 / 362335),
    (197380 / 217401),
    (404629 / 434802),
    (2062621 / 2174010),
    (69083 / 72467),
    (424367 / 434802),
    (217118 / 217401),
    (148035 / 144934),
    (226987 / 217401),
    (463843 / 434802),
    (78952 / 72467),
    (483581 / 434802)]
  zero := by decide +kernel
  increasing := by unfold StrictMono; decide +kernel

namespace Upper

def payout : ThresholdPayoff := contract

def hedge : TwoFixingHedge (Fin 13) (Fin 11) (Fin 11) where
  cash := (971521182336131931960143 / 947535736470000000000000)
  forward := 0
  first := ![
    0,
    0,
    (1 / 1000000000000),
    (-40095981027 / 62500000000),
    (13365327009 / 125000000000),
    (-111033503107 / 200000000000),
    (20910627139 / 500000000000),
    0,
    0,
    0,
    0]
  last := ![
    (1650841726699 / 500000000000),
    (-1068208320103 / 200000000000),
    (1658420457437 / 500000000000),
    (-91090082321 / 40000000000),
    (121605757253 / 250000000000),
    0,
    0,
    (64168282657 / 125000000000),
    0,
    0,
    0]
  delta := ![
    (209591868323 / 200000000000),
    (209591868323 / 200000000000),
    (209591868323 / 200000000000),
    (209591868323 / 200000000000),
    (64168282657 / 125000000000),
    (64168282657 / 125000000000),
    (64168282657 / 125000000000),
    0,
    0,
    0,
    0,
    0,
    0]

def cost : ℚ := (977679793788612734629493 / 947535736470000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : hedge.verify firstStrip lastStrip payout firstGrid.cell lastGrid.cell cost = true := by
  decide +kernel

def certified : TwoFixingHedge.Instance 12 13 (Fin 11) (Fin 11) :=
  ⟨firstGrid, lastGrid, firstStrip, lastStrip, payout, hedge, cost, accepted⟩

theorem witness_gap :
    0 ≤ cost - (September1030.Fixings02Memory.highLaw.price September1030.Fixings02Memory.contract) ∧ cost - (September1030.Fixings02Memory.highLaw.price September1030.Fixings02Memory.contract) ≤ (1 / 100000 : ℚ) := by
  rw [September1030.Fixings02Memory.high_price]
  decide +kernel

end Upper

namespace Lower

def payout : ThresholdPayoff := contract.scale (-1)

def hedge : TwoFixingHedge (Fin 13) (Fin 11) (Fin 11) where
  cash := (-589823930851 / 500000000000)
  forward := (27753319149 / 200000000000)
  first := ![
    (-35006746347 / 250000000000),
    0,
    0,
    (-400814906557 / 500000000000),
    (186235434537 / 100000000000),
    (-921957936511 / 1000000000000),
    0,
    0,
    0,
    0,
    0]
  last := ![
    0,
    (-1385142928433 / 500000000000),
    (3897238816247 / 1000000000000),
    (-444053106383 / 250000000000),
    (1637445829787 / 1000000000000),
    0,
    0,
    0,
    0,
    0,
    (27753319149 / 200000000000)]
  delta := ![
    (27753319149 / 200000000000),
    0,
    0,
    0,
    0,
    (27753319149 / 200000000000),
    (27753319149 / 200000000000),
    (27753319149 / 200000000000),
    (27753319149 / 200000000000),
    (27753319149 / 200000000000),
    (27753319149 / 200000000000),
    (27753319149 / 200000000000),
    0]

def cost : ℚ := (-15810292946067384067779 / 15792262274500000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : hedge.verify firstStrip lastStrip payout firstGrid.cell lastGrid.cell cost = true := by
  decide +kernel

def certified : TwoFixingHedge.Instance 12 13 (Fin 11) (Fin 11) :=
  ⟨firstGrid, lastGrid, firstStrip, lastStrip, payout, hedge, cost, accepted⟩

theorem witness_gap :
    0 ≤ cost - (-(September1030.Fixings02Memory.lowLaw.price September1030.Fixings02Memory.contract)) ∧ cost - (-(September1030.Fixings02Memory.lowLaw.price September1030.Fixings02Memory.contract)) ≤ (1 / 100000 : ℚ) := by
  rw [September1030.Fixings02Memory.low_price]
  decide +kernel

end Lower

end Case057

namespace Case058

private def firstFixing : Fixing := { September1030.fixing0 with forward := (87169400 / 19909), discount := (19909 / 20000) }

private def lastFixing : Fixing := { September1030.fixing3 with forward := (86904600 / 19561), discount := (19561 / 20000) }

def contract : ThresholdPayoff := thresholdContract .autocall firstFixing lastFixing

def firstStrip : FixingPutStrip (Fin 11) where
  strike := ![
    (776451 / 871694),
    (398180 / 435847),
    (816269 / 871694),
    (418089 / 435847),
    (856087 / 871694),
    (437998 / 435847),
    (895905 / 871694),
    (457907 / 435847),
    (935723 / 871694),
    (477816 / 435847),
    (975541 / 871694)]
  quote := ![
    ⟨some (500 / 435847), some (520 / 435847)⟩,
    ⟨some (760 / 435847), some (790 / 435847)⟩,
    ⟨some (1270 / 435847), some (1300 / 435847)⟩,
    ⟨some (2290 / 435847), some (2330 / 435847)⟩,
    ⟨some (4240 / 435847), some (4300 / 435847)⟩,
    ⟨some (7790 / 435847), some (7890 / 435847)⟩,
    ⟨some (13780 / 435847), some (14020 / 435847)⟩,
    ⟨some (22260 / 435847), some (22550 / 435847)⟩,
    ⟨some (31920 / 435847), some (32220 / 435847)⟩,
    ⟨some (41820 / 435847), some (42120 / 435847)⟩,
    ⟨some (51750 / 435847), some (52050 / 435847)⟩]

def lastStrip : FixingPutStrip (Fin 11) where
  strike := ![
    (254293 / 289682),
    (391220 / 434523),
    (802001 / 869046),
    (136927 / 144841),
    (841123 / 869046),
    (430342 / 434523),
    (293415 / 289682),
    (449903 / 434523),
    (919367 / 869046),
    (156488 / 144841),
    (958489 / 869046)]
  quote := ![
    ⟨some (1530 / 144841), some (1550 / 144841)⟩,
    ⟨some (5720 / 434523), some (1930 / 144841)⟩,
    ⟨some (7160 / 434523), some (7250 / 434523)⟩,
    ⟨some (3010 / 144841), some (3040 / 144841)⟩,
    ⟨some (3810 / 144841), some (3840 / 144841)⟩,
    ⟨some (14530 / 434523), some (14630 / 434523)⟩,
    ⟨some (18470 / 434523), some (18650 / 434523)⟩,
    ⟨some (23530 / 434523), some (23800 / 434523)⟩,
    ⟨some (29830 / 434523), some (10040 / 144841)⟩,
    ⟨some (37370 / 434523), some (12560 / 144841)⟩,
    ⟨some (15280 / 144841), some (15390 / 144841)⟩]

def firstGrid : RationalCutGrid 11 where
  cut := ![
    0,
    (776451 / 871694),
    (398180 / 435847),
    (816269 / 871694),
    (418089 / 435847),
    (856087 / 871694),
    (437998 / 435847),
    (895905 / 871694),
    (457907 / 435847),
    (935723 / 871694),
    (477816 / 435847),
    (975541 / 871694)]
  zero := by decide +kernel
  increasing := by unfold StrictMono; decide +kernel

def lastGrid : RationalCutGrid 12 where
  cut := ![
    0,
    (254293 / 289682),
    (645513 / 724205),
    (391220 / 434523),
    (802001 / 869046),
    (136927 / 144841),
    (841123 / 869046),
    (430342 / 434523),
    (293415 / 289682),
    (449903 / 434523),
    (919367 / 869046),
    (156488 / 144841),
    (958489 / 869046)]
  zero := by decide +kernel
  increasing := by unfold StrictMono; decide +kernel

namespace Upper

def payout : ThresholdPayoff := contract

def hedge : TwoFixingHedge (Fin 12) (Fin 11) (Fin 11) where
  cash := (299898504776019561 / 289682000000000000)
  forward := 0
  first := ![
    (-11983639209 / 31250000000),
    0,
    0,
    0,
    0,
    (-5392845573 / 7812500000),
    0,
    0,
    0,
    0,
    0]
  last := ![
    (7363031822341 / 1000000000000),
    (-11274642477959 / 1000000000000),
    (1610663211137 / 500000000000),
    0,
    0,
    0,
    0,
    (5392845573 / 7812500000),
    0,
    0,
    0]
  delta := ![
    (214700327811 / 200000000000),
    (5392845573 / 7812500000),
    (5392845573 / 7812500000),
    (5392845573 / 7812500000),
    (5392845573 / 7812500000),
    (5392845573 / 7812500000),
    0,
    0,
    0,
    0,
    0,
    0]

def cost : ℚ := (395597528979173415332321 / 378771091962000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : hedge.verify firstStrip lastStrip payout firstGrid.cell lastGrid.cell cost = true := by
  decide +kernel

def certified : TwoFixingHedge.Instance 11 12 (Fin 11) (Fin 11) :=
  ⟨firstGrid, lastGrid, firstStrip, lastStrip, payout, hedge, cost, accepted⟩

theorem witness_gap :
    0 ≤ cost - (September1030.Fixings03Autocall.highLaw.price September1030.Fixings03Autocall.contract) ∧ cost - (September1030.Fixings03Autocall.highLaw.price September1030.Fixings03Autocall.contract) ≤ (1 / 100000 : ℚ) := by
  rw [September1030.Fixings03Autocall.high_price]
  decide +kernel

end Upper

namespace Lower

def payout : ThresholdPayoff := contract.scale (-1)

def hedge : TwoFixingHedge (Fin 12) (Fin 11) (Fin 11) where
  cash := (-19606479541661386309097 / 18938554598100000000000)
  forward := 0
  first := ![
    0,
    0,
    0,
    0,
    (92060063509 / 100000000000),
    (-920600635089 / 1000000000000),
    0,
    0,
    0,
    0,
    0]
  last := ![
    0,
    (-3219420409091 / 500000000000),
    (7426393090909 / 1000000000000),
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0]
  delta := ![
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0]

def cost : ℚ := (-19004660076279986337023 / 18938554598100000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : hedge.verify firstStrip lastStrip payout firstGrid.cell lastGrid.cell cost = true := by
  decide +kernel

def certified : TwoFixingHedge.Instance 11 12 (Fin 11) (Fin 11) :=
  ⟨firstGrid, lastGrid, firstStrip, lastStrip, payout, hedge, cost, accepted⟩

theorem witness_gap :
    0 ≤ cost - (-(September1030.Fixings03Autocall.lowLaw.price September1030.Fixings03Autocall.contract)) ∧ cost - (-(September1030.Fixings03Autocall.lowLaw.price September1030.Fixings03Autocall.contract)) ≤ (1 / 100000 : ℚ) := by
  rw [September1030.Fixings03Autocall.low_price]
  decide +kernel

end Lower

end Case058

namespace Case059

private def firstFixing : Fixing := { September1030.fixing0 with forward := (87169400 / 19909), discount := (19909 / 20000) }

private def lastFixing : Fixing := { September1030.fixing3 with forward := (86904600 / 19561), discount := (19561 / 20000) }

def contract : ThresholdPayoff := thresholdContract .memory firstFixing lastFixing

def firstStrip : FixingPutStrip (Fin 11) where
  strike := ![
    (776451 / 871694),
    (398180 / 435847),
    (816269 / 871694),
    (418089 / 435847),
    (856087 / 871694),
    (437998 / 435847),
    (895905 / 871694),
    (457907 / 435847),
    (935723 / 871694),
    (477816 / 435847),
    (975541 / 871694)]
  quote := ![
    ⟨some (500 / 435847), some (520 / 435847)⟩,
    ⟨some (760 / 435847), some (790 / 435847)⟩,
    ⟨some (1270 / 435847), some (1300 / 435847)⟩,
    ⟨some (2290 / 435847), some (2330 / 435847)⟩,
    ⟨some (4240 / 435847), some (4300 / 435847)⟩,
    ⟨some (7790 / 435847), some (7890 / 435847)⟩,
    ⟨some (13780 / 435847), some (14020 / 435847)⟩,
    ⟨some (22260 / 435847), some (22550 / 435847)⟩,
    ⟨some (31920 / 435847), some (32220 / 435847)⟩,
    ⟨some (41820 / 435847), some (42120 / 435847)⟩,
    ⟨some (51750 / 435847), some (52050 / 435847)⟩]

def lastStrip : FixingPutStrip (Fin 11) where
  strike := ![
    (254293 / 289682),
    (391220 / 434523),
    (802001 / 869046),
    (136927 / 144841),
    (841123 / 869046),
    (430342 / 434523),
    (293415 / 289682),
    (449903 / 434523),
    (919367 / 869046),
    (156488 / 144841),
    (958489 / 869046)]
  quote := ![
    ⟨some (1530 / 144841), some (1550 / 144841)⟩,
    ⟨some (5720 / 434523), some (1930 / 144841)⟩,
    ⟨some (7160 / 434523), some (7250 / 434523)⟩,
    ⟨some (3010 / 144841), some (3040 / 144841)⟩,
    ⟨some (3810 / 144841), some (3840 / 144841)⟩,
    ⟨some (14530 / 434523), some (14630 / 434523)⟩,
    ⟨some (18470 / 434523), some (18650 / 434523)⟩,
    ⟨some (23530 / 434523), some (23800 / 434523)⟩,
    ⟨some (29830 / 434523), some (10040 / 144841)⟩,
    ⟨some (37370 / 434523), some (12560 / 144841)⟩,
    ⟨some (15280 / 144841), some (15390 / 144841)⟩]

def firstGrid : RationalCutGrid 12 where
  cut := ![
    0,
    (776451 / 871694),
    (398180 / 435847),
    (816269 / 871694),
    (4160981 / 4358470),
    (418089 / 435847),
    (856087 / 871694),
    (437998 / 435847),
    (895905 / 871694),
    (457907 / 435847),
    (935723 / 871694),
    (477816 / 435847),
    (975541 / 871694)]
  zero := by decide +kernel
  increasing := by unfold StrictMono; decide +kernel

def lastGrid : RationalCutGrid 13 where
  cut := ![
    0,
    (254293 / 289682),
    (645513 / 724205),
    (391220 / 434523),
    (802001 / 869046),
    (4088249 / 4345230),
    (136927 / 144841),
    (841123 / 869046),
    (430342 / 434523),
    (293415 / 289682),
    (449903 / 434523),
    (919367 / 869046),
    (156488 / 144841),
    (958489 / 869046)]
  zero := by decide +kernel
  increasing := by unfold StrictMono; decide +kernel

namespace Upper

def payout : ThresholdPayoff := contract

def hedge : TwoFixingHedge (Fin 13) (Fin 11) (Fin 11) where
  cash := (9708977849959572306739 / 9469277299050000000000)
  forward := 0
  first := ![
    (-82323173739 / 1000000000000),
    (53951435589 / 500000000000),
    (-33134428161 / 50000000000),
    (-45294805913 / 1000000000000),
    (7549134319 / 1000000000000),
    (-19601990803 / 50000000000),
    0,
    0,
    0,
    0,
    0]
  last := ![
    (1004571518987 / 500000000000),
    (-1680827997823 / 500000000000),
    (647483597903 / 250000000000),
    (-1955353499999 / 1000000000000),
    (1303569 / 4000000),
    0,
    0,
    (19601990803 / 50000000000),
    0,
    0,
    0]
  delta := ![
    (1066838741849 / 1000000000000),
    (61535698731 / 62500000000),
    (61535698731 / 62500000000),
    (214892743827 / 500000000000),
    (19601990803 / 50000000000),
    (19601990803 / 50000000000),
    (19601990803 / 50000000000),
    0,
    0,
    0,
    0,
    0,
    0]

def cost : ℚ := (38871474868971043517 / 37877109196200000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : hedge.verify firstStrip lastStrip payout firstGrid.cell lastGrid.cell cost = true := by
  decide +kernel

def certified : TwoFixingHedge.Instance 12 13 (Fin 11) (Fin 11) :=
  ⟨firstGrid, lastGrid, firstStrip, lastStrip, payout, hedge, cost, accepted⟩

theorem witness_gap :
    0 ≤ cost - (September1030.Fixings03Memory.highLaw.price September1030.Fixings03Memory.contract) ∧ cost - (September1030.Fixings03Memory.highLaw.price September1030.Fixings03Memory.contract) ≤ (1 / 100000 : ℚ) := by
  rw [September1030.Fixings03Memory.high_price]
  decide +kernel

end Upper

namespace Lower

def payout : ThresholdPayoff := contract.scale (-1)

def hedge : TwoFixingHedge (Fin 13) (Fin 11) (Fin 11) where
  cash := (-170291153930893786373749 / 126257030654000000000000)
  forward := (29649757801 / 100000000000)
  first := ![
    (-138284018971 / 1000000000000),
    0,
    0,
    (-377202462059 / 500000000000),
    (892688943089 / 1000000000000),
    (158213559039 / 1000000000000),
    0,
    0,
    0,
    0,
    0]
  last := ![
    (6165369463 / 1000000000000),
    (-2777690708871 / 1000000000000),
    (1948680815553 / 500000000000),
    (-49318304549 / 50000000000),
    (68986851297 / 100000000000),
    0,
    0,
    0,
    0,
    (123604343 / 781250000),
    (13828401897 / 100000000000)]
  delta := ![
    (138284018971 / 1000000000000),
    0,
    0,
    0,
    0,
    (13828401897 / 100000000000),
    (13828401897 / 100000000000),
    (29649757801 / 100000000000),
    (29649757801 / 100000000000),
    (29649757801 / 100000000000),
    (29649757801 / 100000000000),
    0,
    0]

def cost : ℚ := (-124992770343292525842489 / 126257030654000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : hedge.verify firstStrip lastStrip payout firstGrid.cell lastGrid.cell cost = true := by
  decide +kernel

def certified : TwoFixingHedge.Instance 12 13 (Fin 11) (Fin 11) :=
  ⟨firstGrid, lastGrid, firstStrip, lastStrip, payout, hedge, cost, accepted⟩

theorem witness_gap :
    0 ≤ cost - (-(September1030.Fixings03Memory.lowLaw.price September1030.Fixings03Memory.contract)) ∧ cost - (-(September1030.Fixings03Memory.lowLaw.price September1030.Fixings03Memory.contract)) ≤ (1 / 100000 : ℚ) := by
  rw [September1030.Fixings03Memory.low_price]
  decide +kernel

end Lower

end Case059

namespace Case060

private def firstFixing : Fixing := { September1030.fixing1 with forward := (87057600 / 19823), discount := (19823 / 20000) }

private def lastFixing : Fixing := { September1030.fixing2 with forward := (43480200 / 9869), discount := (9869 / 10000) }

def contract : ThresholdPayoff := thresholdContract .autocall firstFixing lastFixing

def firstStrip : FixingPutStrip (Fin 11) where
  strike := ![
    (257699 / 290192),
    (99115 / 108822),
    (812743 / 870576),
    (19823 / 20728),
    (852389 / 870576),
    (218053 / 217644),
    (297345 / 290192),
    (455929 / 435288),
    (931681 / 870576),
    (19823 / 18137),
    (138761 / 124368)]
  quote := ![
    ⟨some (115 / 36274), some (235 / 72548)⟩,
    ⟨some (985 / 217644), some (335 / 72548)⟩,
    ⟨some (725 / 108822), some (35 / 5182)⟩,
    ⟨some (545 / 54411), some (1105 / 108822)⟩,
    ⟨some (275 / 18137), some (1675 / 108822)⟩,
    ⟨some (715 / 31092), some (1265 / 54411)⟩,
    ⟨some (7555 / 217644), some (2545 / 72548)⟩,
    ⟨some (3705 / 72548), some (2810 / 54411)⟩,
    ⟨some (15475 / 217644), some (5205 / 72548)⟩,
    ⟨some (3375 / 36274), some (20395 / 217644)⟩,
    ⟨some (2095 / 18137), some (25285 / 217644)⟩]

def lastStrip : FixingPutStrip (Fin 11) where
  strike := ![
    (128297 / 144934),
    (197380 / 217401),
    (404629 / 434802),
    (69083 / 72467),
    (424367 / 434802),
    (217118 / 217401),
    (148035 / 144934),
    (226987 / 217401),
    (463843 / 434802),
    (78952 / 72467),
    (483581 / 434802)]
  quote := ![
    ⟨some (1205 / 217401), some (1220 / 217401)⟩,
    ⟨some (1615 / 217401), some (545 / 72467)⟩,
    ⟨some (2195 / 217401), some (2225 / 217401)⟩,
    ⟨some (1010 / 72467), some (3070 / 217401)⟩,
    ⟨some (1400 / 72467), some (1415 / 72467)⟩,
    ⟨some (1950 / 72467), some (1965 / 72467)⟩,
    ⟨some (2715 / 72467), some (8215 / 217401)⟩,
    ⟨some (3765 / 72467), some (11365 / 217401)⟩,
    ⟨some (15205 / 217401), some (15350 / 217401)⟩,
    ⟨some (19675 / 217401), some (19825 / 217401)⟩,
    ⟨some (8145 / 72467), some (8195 / 72467)⟩]

def firstGrid : RationalCutGrid 11 where
  cut := ![
    0,
    (257699 / 290192),
    (99115 / 108822),
    (812743 / 870576),
    (19823 / 20728),
    (852389 / 870576),
    (218053 / 217644),
    (297345 / 290192),
    (455929 / 435288),
    (931681 / 870576),
    (19823 / 18137),
    (138761 / 124368)]
  zero := by decide +kernel
  increasing := by unfold StrictMono; decide +kernel

def lastGrid : RationalCutGrid 12 where
  cut := ![
    0,
    (128297 / 144934),
    (325677 / 362335),
    (197380 / 217401),
    (404629 / 434802),
    (69083 / 72467),
    (424367 / 434802),
    (217118 / 217401),
    (148035 / 144934),
    (226987 / 217401),
    (463843 / 434802),
    (78952 / 72467),
    (483581 / 434802)]
  zero := by decide +kernel
  increasing := by unfold StrictMono; decide +kernel

namespace Upper

def payout : ThresholdPayoff := contract

def hedge : TwoFixingHedge (Fin 12) (Fin 11) (Fin 11) where
  cash := (257699 / 250000)
  forward := 0
  first := ![
    0,
    0,
    0,
    0,
    0,
    (-1740055969241 / 1000000000000),
    (168415666439 / 500000000000),
    0,
    0,
    0,
    0]
  last := ![
    (652203 / 50000),
    (-19645144909091 / 1000000000000),
    (1122579709091 / 200000000000),
    0,
    0,
    0,
    (350806159091 / 250000000000),
    0,
    0,
    0,
    0]
  delta := ![
    (350806159091 / 250000000000),
    (350806159091 / 250000000000),
    (350806159091 / 250000000000),
    (350806159091 / 250000000000),
    (350806159091 / 250000000000),
    (350806159091 / 250000000000),
    0,
    0,
    0,
    0,
    0,
    0]

def cost : ℚ := (1093872429413453997529 / 1051467183200000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : hedge.verify firstStrip lastStrip payout firstGrid.cell lastGrid.cell cost = true := by
  decide +kernel

def certified : TwoFixingHedge.Instance 11 12 (Fin 11) (Fin 11) :=
  ⟨firstGrid, lastGrid, firstStrip, lastStrip, payout, hedge, cost, accepted⟩

theorem witness_gap :
    0 ≤ cost - (September1030.Fixings12Autocall.highLaw.price September1030.Fixings12Autocall.contract) ∧ cost - (September1030.Fixings12Autocall.highLaw.price September1030.Fixings12Autocall.contract) ≤ (1 / 100000 : ℚ) := by
  rw [September1030.Fixings12Autocall.high_price]
  decide +kernel

end Upper

namespace Lower

def payout : ThresholdPayoff := contract.scale (-1)

def hedge : TwoFixingHedge (Fin 12) (Fin 11) (Fin 11) where
  cash := (-16257722498602181590603 / 15772007748000000000000)
  forward := 0
  first := ![
    0,
    0,
    0,
    0,
    (384892703627 / 250000000000),
    (-384892703627 / 250000000000),
    0,
    0,
    0,
    0,
    0]
  last := ![
    0,
    (-6442975090909 / 1000000000000),
    (1486232290909 / 200000000000),
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0]
  delta := ![
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0]

def cost : ℚ := (-5332575364418048323621 / 5257335916000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : hedge.verify firstStrip lastStrip payout firstGrid.cell lastGrid.cell cost = true := by
  decide +kernel

def certified : TwoFixingHedge.Instance 11 12 (Fin 11) (Fin 11) :=
  ⟨firstGrid, lastGrid, firstStrip, lastStrip, payout, hedge, cost, accepted⟩

theorem witness_gap :
    0 ≤ cost - (-(September1030.Fixings12Autocall.lowLaw.price September1030.Fixings12Autocall.contract)) ∧ cost - (-(September1030.Fixings12Autocall.lowLaw.price September1030.Fixings12Autocall.contract)) ≤ (1 / 100000 : ℚ) := by
  rw [September1030.Fixings12Autocall.low_price]
  decide +kernel

end Lower

end Case060

namespace Case061

private def firstFixing : Fixing := { September1030.fixing1 with forward := (87057600 / 19823), discount := (19823 / 20000) }

private def lastFixing : Fixing := { September1030.fixing2 with forward := (43480200 / 9869), discount := (9869 / 10000) }

def contract : ThresholdPayoff := thresholdContract .memory firstFixing lastFixing

def firstStrip : FixingPutStrip (Fin 11) where
  strike := ![
    (257699 / 290192),
    (99115 / 108822),
    (812743 / 870576),
    (19823 / 20728),
    (852389 / 870576),
    (218053 / 217644),
    (297345 / 290192),
    (455929 / 435288),
    (931681 / 870576),
    (19823 / 18137),
    (138761 / 124368)]
  quote := ![
    ⟨some (115 / 36274), some (235 / 72548)⟩,
    ⟨some (985 / 217644), some (335 / 72548)⟩,
    ⟨some (725 / 108822), some (35 / 5182)⟩,
    ⟨some (545 / 54411), some (1105 / 108822)⟩,
    ⟨some (275 / 18137), some (1675 / 108822)⟩,
    ⟨some (715 / 31092), some (1265 / 54411)⟩,
    ⟨some (7555 / 217644), some (2545 / 72548)⟩,
    ⟨some (3705 / 72548), some (2810 / 54411)⟩,
    ⟨some (15475 / 217644), some (5205 / 72548)⟩,
    ⟨some (3375 / 36274), some (20395 / 217644)⟩,
    ⟨some (2095 / 18137), some (25285 / 217644)⟩]

def lastStrip : FixingPutStrip (Fin 11) where
  strike := ![
    (128297 / 144934),
    (197380 / 217401),
    (404629 / 434802),
    (69083 / 72467),
    (424367 / 434802),
    (217118 / 217401),
    (148035 / 144934),
    (226987 / 217401),
    (463843 / 434802),
    (78952 / 72467),
    (483581 / 434802)]
  quote := ![
    ⟨some (1205 / 217401), some (1220 / 217401)⟩,
    ⟨some (1615 / 217401), some (545 / 72467)⟩,
    ⟨some (2195 / 217401), some (2225 / 217401)⟩,
    ⟨some (1010 / 72467), some (3070 / 217401)⟩,
    ⟨some (1400 / 72467), some (1415 / 72467)⟩,
    ⟨some (1950 / 72467), some (1965 / 72467)⟩,
    ⟨some (2715 / 72467), some (8215 / 217401)⟩,
    ⟨some (3765 / 72467), some (11365 / 217401)⟩,
    ⟨some (15205 / 217401), some (15350 / 217401)⟩,
    ⟨some (19675 / 217401), some (19825 / 217401)⟩,
    ⟨some (8145 / 72467), some (8195 / 72467)⟩]

def firstGrid : RationalCutGrid 12 where
  cut := ![
    0,
    (257699 / 290192),
    (99115 / 108822),
    (812743 / 870576),
    (4143007 / 4352880),
    (19823 / 20728),
    (852389 / 870576),
    (218053 / 217644),
    (297345 / 290192),
    (455929 / 435288),
    (931681 / 870576),
    (19823 / 18137),
    (138761 / 124368)]
  zero := by decide +kernel
  increasing := by unfold StrictMono; decide +kernel

def lastGrid : RationalCutGrid 13 where
  cut := ![
    0,
    (128297 / 144934),
    (325677 / 362335),
    (197380 / 217401),
    (404629 / 434802),
    (2062621 / 2174010),
    (69083 / 72467),
    (424367 / 434802),
    (217118 / 217401),
    (148035 / 144934),
    (226987 / 217401),
    (463843 / 434802),
    (78952 / 72467),
    (483581 / 434802)]
  zero := by decide +kernel
  increasing := by unfold StrictMono; decide +kernel

namespace Upper

def payout : ThresholdPayoff := contract

def hedge : TwoFixingHedge (Fin 13) (Fin 11) (Fin 11) where
  cash := (12881118595050499210093 / 12617606198400000000000)
  forward := 0
  first := ![
    (1 / 1000000000000),
    (-1 / 500000000000),
    (1 / 500000000000),
    (-21055714749 / 31250000000),
    (112297145329 / 1000000000000),
    (-313577439911 / 250000000000),
    (33696086993 / 125000000000),
    0,
    0,
    0,
    0]
  last := ![
    (72467 / 10000),
    (-2685690222949 / 250000000000),
    (4786289506541 / 1000000000000),
    (-532363125871 / 250000000000),
    (412523251743 / 1000000000000),
    0,
    (984741063699 / 1000000000000),
    0,
    (1 / 1000000000000),
    0,
    0]
  delta := ![
    (1546226790339 / 1000000000000),
    (1546226790339 / 1000000000000),
    (1546226790339 / 1000000000000),
    (1546226790339 / 1000000000000),
    (984741063699 / 1000000000000),
    (9847410637 / 10000000000),
    (9847410637 / 10000000000),
    0,
    0,
    0,
    0,
    0,
    0]

def cost : ℚ := (368401903089761735203 / 360503034240000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : hedge.verify firstStrip lastStrip payout firstGrid.cell lastGrid.cell cost = true := by
  decide +kernel

def certified : TwoFixingHedge.Instance 12 13 (Fin 11) (Fin 11) :=
  ⟨firstGrid, lastGrid, firstStrip, lastStrip, payout, hedge, cost, accepted⟩

theorem witness_gap :
    0 ≤ cost - (September1030.Fixings12Memory.highLaw.price September1030.Fixings12Memory.contract) ∧ cost - (September1030.Fixings12Memory.highLaw.price September1030.Fixings12Memory.contract) ≤ (1 / 100000 : ℚ) := by
  rw [September1030.Fixings12Memory.high_price]
  decide +kernel

end Upper

namespace Lower

def payout : ThresholdPayoff := contract.scale (-1)

def hedge : TwoFixingHedge (Fin 13) (Fin 11) (Fin 11) where
  cash := (-46711342647 / 40000000000)
  forward := (26416260263 / 200000000000)
  first := ![
    (-26416260263 / 200000000000),
    0,
    0,
    (-38876939737 / 50000000000),
    (404647074571 / 200000000000),
    (-174002387 / 156250000),
    0,
    0,
    0,
    0,
    0]
  last := ![
    (523681397 / 5000000000),
    (-731569015057 / 250000000000),
    (197090372289 / 50000000000),
    (-1816324192111 / 1000000000000),
    (421060722699 / 250000000000),
    0,
    0,
    0,
    0,
    0,
    (26416260263 / 200000000000)]
  delta := ![
    (26416260263 / 200000000000),
    0,
    0,
    0,
    0,
    (26416260263 / 200000000000),
    (26416260263 / 200000000000),
    (26416260263 / 200000000000),
    (26416260263 / 200000000000),
    (26416260263 / 200000000000),
    (26416260263 / 200000000000),
    (26416260263 / 200000000000),
    0]

def cost : ℚ := (-7017668550842501413 / 7041074887500000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : hedge.verify firstStrip lastStrip payout firstGrid.cell lastGrid.cell cost = true := by
  decide +kernel

def certified : TwoFixingHedge.Instance 12 13 (Fin 11) (Fin 11) :=
  ⟨firstGrid, lastGrid, firstStrip, lastStrip, payout, hedge, cost, accepted⟩

theorem witness_gap :
    0 ≤ cost - (-(September1030.Fixings12Memory.lowLaw.price September1030.Fixings12Memory.contract)) ∧ cost - (-(September1030.Fixings12Memory.lowLaw.price September1030.Fixings12Memory.contract)) ≤ (1 / 100000 : ℚ) := by
  rw [September1030.Fixings12Memory.low_price]
  decide +kernel

end Lower

end Case061

namespace Case062

private def firstFixing : Fixing := { September1030.fixing1 with forward := (87057600 / 19823), discount := (19823 / 20000) }

private def lastFixing : Fixing := { September1030.fixing3 with forward := (86904600 / 19561), discount := (19561 / 20000) }

def contract : ThresholdPayoff := thresholdContract .autocall firstFixing lastFixing

def firstStrip : FixingPutStrip (Fin 11) where
  strike := ![
    (257699 / 290192),
    (99115 / 108822),
    (812743 / 870576),
    (19823 / 20728),
    (852389 / 870576),
    (218053 / 217644),
    (297345 / 290192),
    (455929 / 435288),
    (931681 / 870576),
    (19823 / 18137),
    (138761 / 124368)]
  quote := ![
    ⟨some (115 / 36274), some (235 / 72548)⟩,
    ⟨some (985 / 217644), some (335 / 72548)⟩,
    ⟨some (725 / 108822), some (35 / 5182)⟩,
    ⟨some (545 / 54411), some (1105 / 108822)⟩,
    ⟨some (275 / 18137), some (1675 / 108822)⟩,
    ⟨some (715 / 31092), some (1265 / 54411)⟩,
    ⟨some (7555 / 217644), some (2545 / 72548)⟩,
    ⟨some (3705 / 72548), some (2810 / 54411)⟩,
    ⟨some (15475 / 217644), some (5205 / 72548)⟩,
    ⟨some (3375 / 36274), some (20395 / 217644)⟩,
    ⟨some (2095 / 18137), some (25285 / 217644)⟩]

def lastStrip : FixingPutStrip (Fin 11) where
  strike := ![
    (254293 / 289682),
    (391220 / 434523),
    (802001 / 869046),
    (136927 / 144841),
    (841123 / 869046),
    (430342 / 434523),
    (293415 / 289682),
    (449903 / 434523),
    (919367 / 869046),
    (156488 / 144841),
    (958489 / 869046)]
  quote := ![
    ⟨some (1530 / 144841), some (1550 / 144841)⟩,
    ⟨some (5720 / 434523), some (1930 / 144841)⟩,
    ⟨some (7160 / 434523), some (7250 / 434523)⟩,
    ⟨some (3010 / 144841), some (3040 / 144841)⟩,
    ⟨some (3810 / 144841), some (3840 / 144841)⟩,
    ⟨some (14530 / 434523), some (14630 / 434523)⟩,
    ⟨some (18470 / 434523), some (18650 / 434523)⟩,
    ⟨some (23530 / 434523), some (23800 / 434523)⟩,
    ⟨some (29830 / 434523), some (10040 / 144841)⟩,
    ⟨some (37370 / 434523), some (12560 / 144841)⟩,
    ⟨some (15280 / 144841), some (15390 / 144841)⟩]

def firstGrid : RationalCutGrid 11 where
  cut := ![
    0,
    (257699 / 290192),
    (99115 / 108822),
    (812743 / 870576),
    (19823 / 20728),
    (852389 / 870576),
    (218053 / 217644),
    (297345 / 290192),
    (455929 / 435288),
    (931681 / 870576),
    (19823 / 18137),
    (138761 / 124368)]
  zero := by decide +kernel
  increasing := by unfold StrictMono; decide +kernel

def lastGrid : RationalCutGrid 12 where
  cut := ![
    0,
    (254293 / 289682),
    (645513 / 724205),
    (391220 / 434523),
    (802001 / 869046),
    (136927 / 144841),
    (841123 / 869046),
    (430342 / 434523),
    (293415 / 289682),
    (449903 / 434523),
    (919367 / 869046),
    (156488 / 144841),
    (958489 / 869046)]
  zero := by decide +kernel
  increasing := by unfold StrictMono; decide +kernel

namespace Upper

def payout : ThresholdPayoff := contract

def hedge : TwoFixingHedge (Fin 12) (Fin 11) (Fin 11) where
  cash := (32494580766721268582857 / 31523774604000000000000)
  forward := 0
  first := ![
    0,
    0,
    0,
    0,
    0,
    (-205772509091 / 200000000000),
    0,
    0,
    0,
    0,
    0]
  last := ![
    (2577303 / 250000),
    (-3968326090909 / 250000000000),
    (2267614909091 / 500000000000),
    0,
    0,
    0,
    (399193090909 / 1000000000000),
    (125933890909 / 200000000000),
    0,
    0,
    0]
  delta := ![
    (205772509091 / 200000000000),
    (205772509091 / 200000000000),
    (205772509091 / 200000000000),
    (205772509091 / 200000000000),
    (205772509091 / 200000000000),
    (205772509091 / 200000000000),
    0,
    0,
    0,
    0,
    0,
    0]

def cost : ℚ := (16326121802111997062611 / 15761887302000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : hedge.verify firstStrip lastStrip payout firstGrid.cell lastGrid.cell cost = true := by
  decide +kernel

def certified : TwoFixingHedge.Instance 11 12 (Fin 11) (Fin 11) :=
  ⟨firstGrid, lastGrid, firstStrip, lastStrip, payout, hedge, cost, accepted⟩

theorem witness_gap :
    0 ≤ cost - (September1030.Fixings13Autocall.highLaw.price September1030.Fixings13Autocall.contract) ∧ cost - (September1030.Fixings13Autocall.highLaw.price September1030.Fixings13Autocall.contract) ≤ (1 / 100000 : ℚ) := by
  rw [September1030.Fixings13Autocall.high_price]
  decide +kernel

end Upper

namespace Lower

def payout : ThresholdPayoff := contract.scale (-1)

def hedge : TwoFixingHedge (Fin 12) (Fin 11) (Fin 11) where
  cash := (-9284165933342019604613 / 9006792744000000000000)
  forward := 0
  first := ![
    0,
    0,
    0,
    0,
    (559903820007 / 500000000000),
    (-559903820007 / 500000000000),
    0,
    0,
    0,
    0,
    0]
  last := ![
    0,
    (-3219420409091 / 500000000000),
    (7426393090909 / 1000000000000),
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0]
  delta := ![
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0]

def cost : ℚ := (-9008252804445266507153 / 9006792744000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : hedge.verify firstStrip lastStrip payout firstGrid.cell lastGrid.cell cost = true := by
  decide +kernel

def certified : TwoFixingHedge.Instance 11 12 (Fin 11) (Fin 11) :=
  ⟨firstGrid, lastGrid, firstStrip, lastStrip, payout, hedge, cost, accepted⟩

theorem witness_gap :
    0 ≤ cost - (-(September1030.Fixings13Autocall.lowLaw.price September1030.Fixings13Autocall.contract)) ∧ cost - (-(September1030.Fixings13Autocall.lowLaw.price September1030.Fixings13Autocall.contract)) ≤ (1 / 100000 : ℚ) := by
  rw [September1030.Fixings13Autocall.low_price]
  decide +kernel

end Lower

end Case062

namespace Case063

private def firstFixing : Fixing := { September1030.fixing1 with forward := (87057600 / 19823), discount := (19823 / 20000) }

private def lastFixing : Fixing := { September1030.fixing3 with forward := (86904600 / 19561), discount := (19561 / 20000) }

def contract : ThresholdPayoff := thresholdContract .memory firstFixing lastFixing

def firstStrip : FixingPutStrip (Fin 11) where
  strike := ![
    (257699 / 290192),
    (99115 / 108822),
    (812743 / 870576),
    (19823 / 20728),
    (852389 / 870576),
    (218053 / 217644),
    (297345 / 290192),
    (455929 / 435288),
    (931681 / 870576),
    (19823 / 18137),
    (138761 / 124368)]
  quote := ![
    ⟨some (115 / 36274), some (235 / 72548)⟩,
    ⟨some (985 / 217644), some (335 / 72548)⟩,
    ⟨some (725 / 108822), some (35 / 5182)⟩,
    ⟨some (545 / 54411), some (1105 / 108822)⟩,
    ⟨some (275 / 18137), some (1675 / 108822)⟩,
    ⟨some (715 / 31092), some (1265 / 54411)⟩,
    ⟨some (7555 / 217644), some (2545 / 72548)⟩,
    ⟨some (3705 / 72548), some (2810 / 54411)⟩,
    ⟨some (15475 / 217644), some (5205 / 72548)⟩,
    ⟨some (3375 / 36274), some (20395 / 217644)⟩,
    ⟨some (2095 / 18137), some (25285 / 217644)⟩]

def lastStrip : FixingPutStrip (Fin 11) where
  strike := ![
    (254293 / 289682),
    (391220 / 434523),
    (802001 / 869046),
    (136927 / 144841),
    (841123 / 869046),
    (430342 / 434523),
    (293415 / 289682),
    (449903 / 434523),
    (919367 / 869046),
    (156488 / 144841),
    (958489 / 869046)]
  quote := ![
    ⟨some (1530 / 144841), some (1550 / 144841)⟩,
    ⟨some (5720 / 434523), some (1930 / 144841)⟩,
    ⟨some (7160 / 434523), some (7250 / 434523)⟩,
    ⟨some (3010 / 144841), some (3040 / 144841)⟩,
    ⟨some (3810 / 144841), some (3840 / 144841)⟩,
    ⟨some (14530 / 434523), some (14630 / 434523)⟩,
    ⟨some (18470 / 434523), some (18650 / 434523)⟩,
    ⟨some (23530 / 434523), some (23800 / 434523)⟩,
    ⟨some (29830 / 434523), some (10040 / 144841)⟩,
    ⟨some (37370 / 434523), some (12560 / 144841)⟩,
    ⟨some (15280 / 144841), some (15390 / 144841)⟩]

def firstGrid : RationalCutGrid 12 where
  cut := ![
    0,
    (257699 / 290192),
    (99115 / 108822),
    (812743 / 870576),
    (4143007 / 4352880),
    (19823 / 20728),
    (852389 / 870576),
    (218053 / 217644),
    (297345 / 290192),
    (455929 / 435288),
    (931681 / 870576),
    (19823 / 18137),
    (138761 / 124368)]
  zero := by decide +kernel
  increasing := by unfold StrictMono; decide +kernel

def lastGrid : RationalCutGrid 13 where
  cut := ![
    0,
    (254293 / 289682),
    (645513 / 724205),
    (391220 / 434523),
    (802001 / 869046),
    (4088249 / 4345230),
    (136927 / 144841),
    (841123 / 869046),
    (430342 / 434523),
    (293415 / 289682),
    (449903 / 434523),
    (919367 / 869046),
    (156488 / 144841),
    (958489 / 869046)]
  zero := by decide +kernel
  increasing := by unfold StrictMono; decide +kernel

namespace Upper

def payout : ThresholdPayoff := contract

def hedge : TwoFixingHedge (Fin 13) (Fin 11) (Fin 11) where
  cash := (128728531499057098715671 / 126095098416000000000000)
  forward := 0
  first := ![
    0,
    (-1 / 1000000000000),
    0,
    (-590310920009 / 1000000000000),
    (19677030667 / 200000000000),
    (-551640158023 / 1000000000000),
    0,
    0,
    0,
    0,
    0]
  last := ![
    (141805958799 / 40000000000),
    (-2867752389599 / 500000000000),
    (708968458569 / 200000000000),
    (-627171070823 / 250000000000),
    (301278820823 / 500000000000),
    0,
    (99838629363 / 1000000000000),
    (22590076433 / 50000000000),
    0,
    0,
    0]
  delta := ![
    (1043565924697 / 1000000000000),
    (1043565924697 / 1000000000000),
    (1043565924697 / 1000000000000),
    (1043565924697 / 1000000000000),
    (551640158023 / 1000000000000),
    (551640158023 / 1000000000000),
    (551640158023 / 1000000000000),
    0,
    0,
    0,
    0,
    0,
    0]

def cost : ℚ := (42798990878606784549397 / 42031699472000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : hedge.verify firstStrip lastStrip payout firstGrid.cell lastGrid.cell cost = true := by
  decide +kernel

def certified : TwoFixingHedge.Instance 12 13 (Fin 11) (Fin 11) :=
  ⟨firstGrid, lastGrid, firstStrip, lastStrip, payout, hedge, cost, accepted⟩

theorem witness_gap :
    0 ≤ cost - (September1030.Fixings13Memory.highLaw.price September1030.Fixings13Memory.contract) ∧ cost - (September1030.Fixings13Memory.highLaw.price September1030.Fixings13Memory.contract) ≤ (1 / 100000 : ℚ) := by
  rw [September1030.Fixings13Memory.high_price]
  decide +kernel

end Upper

namespace Lower

def payout : ThresholdPayoff := contract.scale (-1)

def hedge : TwoFixingHedge (Fin 13) (Fin 11) (Fin 11) where
  cash := (-23708733514490232258631 / 18013585488000000000000)
  forward := (66930001753 / 250000000000)
  first := ![
    (-136540935481 / 1000000000000),
    (3 / 500000000000),
    (-1 / 200000000000),
    (-379850129041 / 500000000000),
    (1027420265093 / 1000000000000),
    0,
    0,
    0,
    (3 / 1000000000000),
    (-1 / 1000000000000),
    0]
  last := ![
    (33473677487 / 1000000000000),
    (-88073833031 / 31250000000),
    (3908982187713 / 1000000000000),
    (-1000817957933 / 1000000000000),
    (733097950921 / 1000000000000),
    0,
    (1 / 1000000000000),
    0,
    0,
    (-1 / 500000000000),
    (267720007013 / 1000000000000)]
  delta := ![
    (136540935481 / 1000000000000),
    0,
    (1 / 1000000000000),
    0,
    0,
    (136540935479 / 1000000000000),
    (136540935479 / 1000000000000),
    (267720007011 / 1000000000000),
    (267720007011 / 1000000000000),
    (66930001753 / 250000000000),
    (66930001753 / 250000000000),
    (267720007013 / 1000000000000),
    0]

def cost : ℚ := (-24843355180175178491041 / 25219019683200000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : hedge.verify firstStrip lastStrip payout firstGrid.cell lastGrid.cell cost = true := by
  decide +kernel

def certified : TwoFixingHedge.Instance 12 13 (Fin 11) (Fin 11) :=
  ⟨firstGrid, lastGrid, firstStrip, lastStrip, payout, hedge, cost, accepted⟩

theorem witness_gap :
    0 ≤ cost - (-(September1030.Fixings13Memory.lowLaw.price September1030.Fixings13Memory.contract)) ∧ cost - (-(September1030.Fixings13Memory.lowLaw.price September1030.Fixings13Memory.contract)) ≤ (1 / 100000 : ℚ) := by
  rw [September1030.Fixings13Memory.low_price]
  decide +kernel

end Lower

end Case063

namespace Case064

private def firstFixing : Fixing := { September1030.fixing2 with forward := (43480200 / 9869), discount := (9869 / 10000) }

private def lastFixing : Fixing := { September1030.fixing3 with forward := (86904600 / 19561), discount := (19561 / 20000) }

def contract : ThresholdPayoff := thresholdContract .autocall firstFixing lastFixing

def firstStrip : FixingPutStrip (Fin 11) where
  strike := ![
    (128297 / 144934),
    (197380 / 217401),
    (404629 / 434802),
    (69083 / 72467),
    (424367 / 434802),
    (217118 / 217401),
    (148035 / 144934),
    (226987 / 217401),
    (463843 / 434802),
    (78952 / 72467),
    (483581 / 434802)]
  quote := ![
    ⟨some (1205 / 217401), some (1220 / 217401)⟩,
    ⟨some (1615 / 217401), some (545 / 72467)⟩,
    ⟨some (2195 / 217401), some (2225 / 217401)⟩,
    ⟨some (1010 / 72467), some (3070 / 217401)⟩,
    ⟨some (1400 / 72467), some (1415 / 72467)⟩,
    ⟨some (1950 / 72467), some (1965 / 72467)⟩,
    ⟨some (2715 / 72467), some (8215 / 217401)⟩,
    ⟨some (3765 / 72467), some (11365 / 217401)⟩,
    ⟨some (15205 / 217401), some (15350 / 217401)⟩,
    ⟨some (19675 / 217401), some (19825 / 217401)⟩,
    ⟨some (8145 / 72467), some (8195 / 72467)⟩]

def lastStrip : FixingPutStrip (Fin 11) where
  strike := ![
    (254293 / 289682),
    (391220 / 434523),
    (802001 / 869046),
    (136927 / 144841),
    (841123 / 869046),
    (430342 / 434523),
    (293415 / 289682),
    (449903 / 434523),
    (919367 / 869046),
    (156488 / 144841),
    (958489 / 869046)]
  quote := ![
    ⟨some (1530 / 144841), some (1550 / 144841)⟩,
    ⟨some (5720 / 434523), some (1930 / 144841)⟩,
    ⟨some (7160 / 434523), some (7250 / 434523)⟩,
    ⟨some (3010 / 144841), some (3040 / 144841)⟩,
    ⟨some (3810 / 144841), some (3840 / 144841)⟩,
    ⟨some (14530 / 434523), some (14630 / 434523)⟩,
    ⟨some (18470 / 434523), some (18650 / 434523)⟩,
    ⟨some (23530 / 434523), some (23800 / 434523)⟩,
    ⟨some (29830 / 434523), some (10040 / 144841)⟩,
    ⟨some (37370 / 434523), some (12560 / 144841)⟩,
    ⟨some (15280 / 144841), some (15390 / 144841)⟩]

def firstGrid : RationalCutGrid 11 where
  cut := ![
    0,
    (128297 / 144934),
    (197380 / 217401),
    (404629 / 434802),
    (69083 / 72467),
    (424367 / 434802),
    (217118 / 217401),
    (148035 / 144934),
    (226987 / 217401),
    (463843 / 434802),
    (78952 / 72467),
    (483581 / 434802)]
  zero := by decide +kernel
  increasing := by unfold StrictMono; decide +kernel

def lastGrid : RationalCutGrid 12 where
  cut := ![
    0,
    (254293 / 289682),
    (645513 / 724205),
    (391220 / 434523),
    (802001 / 869046),
    (136927 / 144841),
    (841123 / 869046),
    (430342 / 434523),
    (293415 / 289682),
    (449903 / 434523),
    (919367 / 869046),
    (156488 / 144841),
    (958489 / 869046)]
  zero := by decide +kernel
  increasing := by unfold StrictMono; decide +kernel

namespace Upper

def payout : ThresholdPayoff := contract

def hedge : TwoFixingHedge (Fin 12) (Fin 11) (Fin 11) where
  cash := (12927648392275849991929 / 12595431296400000000000)
  forward := 0
  first := ![
    0,
    0,
    0,
    0,
    0,
    (-513856909091 / 500000000000),
    0,
    0,
    0,
    0,
    0]
  last := ![
    (2596257 / 250000),
    (-3195567709091 / 200000000000),
    (4565096727273 / 1000000000000),
    0,
    0,
    0,
    (86587909091 / 250000000000),
    (340681090909 / 500000000000),
    0,
    0,
    0]
  delta := ![
    (513856909091 / 500000000000),
    (513856909091 / 500000000000),
    (513856909091 / 500000000000),
    (513856909091 / 500000000000),
    (513856909091 / 500000000000),
    (513856909091 / 500000000000),
    0,
    0,
    0,
    0,
    0,
    0]

def cost : ℚ := (4315529812178144004223 / 4198477098800000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : hedge.verify firstStrip lastStrip payout firstGrid.cell lastGrid.cell cost = true := by
  decide +kernel

def certified : TwoFixingHedge.Instance 11 12 (Fin 11) (Fin 11) :=
  ⟨firstGrid, lastGrid, firstStrip, lastStrip, payout, hedge, cost, accepted⟩

theorem witness_gap :
    0 ≤ cost - (September1030.Fixings23Autocall.highLaw.price September1030.Fixings23Autocall.contract) ∧ cost - (September1030.Fixings23Autocall.highLaw.price September1030.Fixings23Autocall.contract) ≤ (1 / 100000 : ℚ) := by
  rw [September1030.Fixings23Autocall.high_price]
  decide +kernel

end Upper

namespace Lower

def payout : ThresholdPayoff := contract.scale (-1)

def hedge : TwoFixingHedge (Fin 12) (Fin 11) (Fin 11) where
  cash := (-16159560490338388255687 / 15744289120500000000000)
  forward := 0
  first := ![
    0,
    0,
    0,
    0,
    (263621567251 / 200000000000),
    (-263621567251 / 200000000000),
    0,
    0,
    0,
    0,
    0]
  last := ![
    0,
    (-3219420409091 / 500000000000),
    (7426393090909 / 1000000000000),
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0]
  delta := ![
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0]

def cost : ℚ := (-31392792040185140510579 / 31488578241000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : hedge.verify firstStrip lastStrip payout firstGrid.cell lastGrid.cell cost = true := by
  decide +kernel

def certified : TwoFixingHedge.Instance 11 12 (Fin 11) (Fin 11) :=
  ⟨firstGrid, lastGrid, firstStrip, lastStrip, payout, hedge, cost, accepted⟩

theorem witness_gap :
    0 ≤ cost - (-(September1030.Fixings23Autocall.lowLaw.price September1030.Fixings23Autocall.contract)) ∧ cost - (-(September1030.Fixings23Autocall.lowLaw.price September1030.Fixings23Autocall.contract)) ≤ (1 / 100000 : ℚ) := by
  rw [September1030.Fixings23Autocall.low_price]
  decide +kernel

end Lower

end Case064

namespace Case065

private def firstFixing : Fixing := { September1030.fixing2 with forward := (43480200 / 9869), discount := (9869 / 10000) }

private def lastFixing : Fixing := { September1030.fixing3 with forward := (86904600 / 19561), discount := (19561 / 20000) }

def contract : ThresholdPayoff := thresholdContract .memory firstFixing lastFixing

def firstStrip : FixingPutStrip (Fin 11) where
  strike := ![
    (128297 / 144934),
    (197380 / 217401),
    (404629 / 434802),
    (69083 / 72467),
    (424367 / 434802),
    (217118 / 217401),
    (148035 / 144934),
    (226987 / 217401),
    (463843 / 434802),
    (78952 / 72467),
    (483581 / 434802)]
  quote := ![
    ⟨some (1205 / 217401), some (1220 / 217401)⟩,
    ⟨some (1615 / 217401), some (545 / 72467)⟩,
    ⟨some (2195 / 217401), some (2225 / 217401)⟩,
    ⟨some (1010 / 72467), some (3070 / 217401)⟩,
    ⟨some (1400 / 72467), some (1415 / 72467)⟩,
    ⟨some (1950 / 72467), some (1965 / 72467)⟩,
    ⟨some (2715 / 72467), some (8215 / 217401)⟩,
    ⟨some (3765 / 72467), some (11365 / 217401)⟩,
    ⟨some (15205 / 217401), some (15350 / 217401)⟩,
    ⟨some (19675 / 217401), some (19825 / 217401)⟩,
    ⟨some (8145 / 72467), some (8195 / 72467)⟩]

def lastStrip : FixingPutStrip (Fin 11) where
  strike := ![
    (254293 / 289682),
    (391220 / 434523),
    (802001 / 869046),
    (136927 / 144841),
    (841123 / 869046),
    (430342 / 434523),
    (293415 / 289682),
    (449903 / 434523),
    (919367 / 869046),
    (156488 / 144841),
    (958489 / 869046)]
  quote := ![
    ⟨some (1530 / 144841), some (1550 / 144841)⟩,
    ⟨some (5720 / 434523), some (1930 / 144841)⟩,
    ⟨some (7160 / 434523), some (7250 / 434523)⟩,
    ⟨some (3010 / 144841), some (3040 / 144841)⟩,
    ⟨some (3810 / 144841), some (3840 / 144841)⟩,
    ⟨some (14530 / 434523), some (14630 / 434523)⟩,
    ⟨some (18470 / 434523), some (18650 / 434523)⟩,
    ⟨some (23530 / 434523), some (23800 / 434523)⟩,
    ⟨some (29830 / 434523), some (10040 / 144841)⟩,
    ⟨some (37370 / 434523), some (12560 / 144841)⟩,
    ⟨some (15280 / 144841), some (15390 / 144841)⟩]

def firstGrid : RationalCutGrid 12 where
  cut := ![
    0,
    (128297 / 144934),
    (197380 / 217401),
    (404629 / 434802),
    (2062621 / 2174010),
    (69083 / 72467),
    (424367 / 434802),
    (217118 / 217401),
    (148035 / 144934),
    (226987 / 217401),
    (463843 / 434802),
    (78952 / 72467),
    (483581 / 434802)]
  zero := by decide +kernel
  increasing := by unfold StrictMono; decide +kernel

def lastGrid : RationalCutGrid 13 where
  cut := ![
    0,
    (254293 / 289682),
    (645513 / 724205),
    (391220 / 434523),
    (802001 / 869046),
    (4088249 / 4345230),
    (136927 / 144841),
    (841123 / 869046),
    (430342 / 434523),
    (293415 / 289682),
    (449903 / 434523),
    (919367 / 869046),
    (156488 / 144841),
    (958489 / 869046)]
  zero := by decide +kernel
  increasing := by unfold StrictMono; decide +kernel

namespace Upper

def payout : ThresholdPayoff := contract

def hedge : TwoFixingHedge (Fin 13) (Fin 11) (Fin 11) where
  cash := (26673633501713230343907 / 26240481867500000000000)
  forward := 0
  first := ![
    0,
    0,
    (52254761943 / 125000000000),
    (-240432222781 / 250000000000),
    (160288148521 / 1000000000000),
    (-322999373597 / 500000000000),
    0,
    0,
    0,
    0,
    0]
  last := ![
    (4480007979359 / 1000000000000),
    (-7176409417173 / 1000000000000),
    (4254967911209 / 1000000000000),
    (-388195180147 / 125000000000),
    (225249055147 / 250000000000),
    0,
    (71409097211 / 500000000000),
    (503180552771 / 1000000000000),
    0,
    0,
    0]
  delta := ![
    (257350348563 / 250000000000),
    (257350348563 / 250000000000),
    (257350348563 / 250000000000),
    (257350348563 / 250000000000),
    (645998747193 / 1000000000000),
    (645998747193 / 1000000000000),
    (645998747193 / 1000000000000),
    0,
    0,
    0,
    0,
    0,
    0]

def cost : ℚ := (159117260462635394243267 / 157442891205000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : hedge.verify firstStrip lastStrip payout firstGrid.cell lastGrid.cell cost = true := by
  decide +kernel

def certified : TwoFixingHedge.Instance 12 13 (Fin 11) (Fin 11) :=
  ⟨firstGrid, lastGrid, firstStrip, lastStrip, payout, hedge, cost, accepted⟩

theorem witness_gap :
    0 ≤ cost - (September1030.Fixings23Memory.highLaw.price September1030.Fixings23Memory.contract) ∧ cost - (September1030.Fixings23Memory.highLaw.price September1030.Fixings23Memory.contract) ≤ (1 / 100000 : ℚ) := by
  rw [September1030.Fixings23Memory.high_price]
  decide +kernel

end Upper

namespace Lower

def payout : ThresholdPayoff := contract.scale (-1)

def hedge : TwoFixingHedge (Fin 13) (Fin 11) (Fin 11) where
  cash := (-64016720404032924016369 / 62977156482000000000000)
  forward := 0
  first := ![
    0,
    0,
    0,
    (-652203 / 500000),
    (1103603607103 / 500000000000),
    (-451400607103 / 500000000000),
    0,
    0,
    0,
    0,
    0]
  last := ![
    0,
    (-1481328409091 / 500000000000),
    (3950209090909 / 1000000000000),
    (-1303569 / 1000000),
    (1303569 / 1000000),
    0,
    0,
    0,
    0,
    0,
    0]
  delta := ![
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0]

def cost : ℚ := (-61812267589829132553889 / 62977156482000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : hedge.verify firstStrip lastStrip payout firstGrid.cell lastGrid.cell cost = true := by
  decide +kernel

def certified : TwoFixingHedge.Instance 12 13 (Fin 11) (Fin 11) :=
  ⟨firstGrid, lastGrid, firstStrip, lastStrip, payout, hedge, cost, accepted⟩

theorem witness_gap :
    0 ≤ cost - (-(September1030.Fixings23Memory.lowLaw.price September1030.Fixings23Memory.contract)) ∧ cost - (-(September1030.Fixings23Memory.lowLaw.price September1030.Fixings23Memory.contract)) ≤ (1 / 100000 : ℚ) := by
  rw [September1030.Fixings23Memory.low_price]
  decide +kernel

end Lower

end Case065

namespace Case066

private def firstFixing : Fixing := { September1030.fixing0 with forward := (87169400 / 19909), discount := (19909 / 20000) }

private def lastFixing : Fixing := { September1030.fixing2 with forward := (43480200 / 9869), discount := (9869 / 10000) }

def contract : ThresholdPayoff := thresholdContract .autocall firstFixing lastFixing

def firstStrip : FixingPutStrip (Fin 21) where
  strike := ![
    (776451 / 871694),
    (1572811 / 1743388),
    (398180 / 435847),
    (1612629 / 1743388),
    (816269 / 871694),
    (1652447 / 1743388),
    (418089 / 435847),
    (1692265 / 1743388),
    (856087 / 871694),
    (1732083 / 1743388),
    (437998 / 435847),
    (1771901 / 1743388),
    (895905 / 871694),
    (1811719 / 1743388),
    (457907 / 435847),
    (1851537 / 1743388),
    (935723 / 871694),
    (1891355 / 1743388),
    (477816 / 435847),
    (1931173 / 1743388),
    (975541 / 871694)]
  quote := ![
    ⟨some (500 / 435847), some (520 / 435847)⟩,
    ⟨some (610 / 435847), some (630 / 435847)⟩,
    ⟨some (760 / 435847), some (790 / 435847)⟩,
    ⟨some (980 / 435847), some (1000 / 435847)⟩,
    ⟨some (1270 / 435847), some (1300 / 435847)⟩,
    ⟨some (1690 / 435847), some (1720 / 435847)⟩,
    ⟨some (2290 / 435847), some (2330 / 435847)⟩,
    ⟨some (3110 / 435847), some (3160 / 435847)⟩,
    ⟨some (4240 / 435847), some (4300 / 435847)⟩,
    ⟨some (5760 / 435847), some (5830 / 435847)⟩,
    ⟨some (7790 / 435847), some (7890 / 435847)⟩,
    ⟨some (10460 / 435847), some (10570 / 435847)⟩,
    ⟨some (13780 / 435847), some (14020 / 435847)⟩,
    ⟨some (17770 / 435847), some (18050 / 435847)⟩,
    ⟨some (22260 / 435847), some (22550 / 435847)⟩,
    ⟨some (27030 / 435847), some (27330 / 435847)⟩,
    ⟨some (31920 / 435847), some (32220 / 435847)⟩,
    ⟨some (36870 / 435847), some (37170 / 435847)⟩,
    ⟨some (41820 / 435847), some (42120 / 435847)⟩,
    ⟨some (46790 / 435847), some (47090 / 435847)⟩,
    ⟨some (51750 / 435847), some (52050 / 435847)⟩]

def lastStrip : FixingPutStrip (Fin 21) where
  strike := ![
    (128297 / 144934),
    (779651 / 869604),
    (197380 / 217401),
    (266463 / 289868),
    (404629 / 434802),
    (819127 / 869604),
    (69083 / 72467),
    (838865 / 869604),
    (424367 / 434802),
    (286201 / 289868),
    (217118 / 217401),
    (878341 / 869604),
    (148035 / 144934),
    (898079 / 869604),
    (226987 / 217401),
    (305939 / 289868),
    (463843 / 434802),
    (937555 / 869604),
    (78952 / 72467),
    (957293 / 869604),
    (483581 / 434802)]
  quote := ![
    ⟨some (1205 / 217401), some (1220 / 217401)⟩,
    ⟨some (1390 / 217401), some (470 / 72467)⟩,
    ⟨some (1615 / 217401), some (545 / 72467)⟩,
    ⟨some (1880 / 217401), some (635 / 72467)⟩,
    ⟨some (2195 / 217401), some (2225 / 217401)⟩,
    ⟨some (860 / 72467), some (870 / 72467)⟩,
    ⟨some (1010 / 72467), some (3070 / 217401)⟩,
    ⟨some (3565 / 217401), some (3610 / 217401)⟩,
    ⟨some (1400 / 72467), some (1415 / 72467)⟩,
    ⟨some (4955 / 217401), some (5000 / 217401)⟩,
    ⟨some (1950 / 72467), some (1965 / 72467)⟩,
    ⟨some (2300 / 72467), some (6955 / 217401)⟩,
    ⟨some (2715 / 72467), some (8215 / 217401)⟩,
    ⟨some (9610 / 217401), some (9680 / 217401)⟩,
    ⟨some (3765 / 72467), some (11365 / 217401)⟩,
    ⟨some (13145 / 217401), some (4425 / 72467)⟩,
    ⟨some (15205 / 217401), some (15350 / 217401)⟩,
    ⟨some (17390 / 217401), some (5845 / 72467)⟩,
    ⟨some (19675 / 217401), some (19825 / 217401)⟩,
    ⟨some (7345 / 72467), some (7395 / 72467)⟩,
    ⟨some (8145 / 72467), some (8195 / 72467)⟩]

def firstGrid : RationalCutGrid 21 where
  cut := ![
    0,
    (776451 / 871694),
    (1572811 / 1743388),
    (398180 / 435847),
    (1612629 / 1743388),
    (816269 / 871694),
    (1652447 / 1743388),
    (418089 / 435847),
    (1692265 / 1743388),
    (856087 / 871694),
    (1732083 / 1743388),
    (437998 / 435847),
    (1771901 / 1743388),
    (895905 / 871694),
    (1811719 / 1743388),
    (457907 / 435847),
    (1851537 / 1743388),
    (935723 / 871694),
    (1891355 / 1743388),
    (477816 / 435847),
    (1931173 / 1743388),
    (975541 / 871694)]
  zero := by decide +kernel
  increasing := by unfold StrictMono; decide +kernel

def lastGrid : RationalCutGrid 22 where
  cut := ![
    0,
    (128297 / 144934),
    (779651 / 869604),
    (325677 / 362335),
    (197380 / 217401),
    (266463 / 289868),
    (404629 / 434802),
    (819127 / 869604),
    (69083 / 72467),
    (838865 / 869604),
    (424367 / 434802),
    (286201 / 289868),
    (217118 / 217401),
    (878341 / 869604),
    (148035 / 144934),
    (898079 / 869604),
    (226987 / 217401),
    (305939 / 289868),
    (463843 / 434802),
    (937555 / 869604),
    (78952 / 72467),
    (957293 / 869604),
    (483581 / 434802)]
  zero := by decide +kernel
  increasing := by unfold StrictMono; decide +kernel

namespace Upper

def payout : ThresholdPayoff := contract

def hedge : TwoFixingHedge (Fin 22) (Fin 21) (Fin 21) where
  cash := (65396895121720795117781 / 63169049098000000000000)
  forward := 0
  first := ![
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    (1 / 500000000000),
    (-1 / 500000000000),
    (-1 / 1000000000000),
    (-299235252747 / 250000000000),
    (32976703297 / 200000000000),
    (-1 / 500000000000),
    (-1 / 1000000000000),
    0,
    0,
    0,
    0,
    0,
    0,
    0]
  last := ![
    (3096172483517 / 250000000000),
    (-419273357143 / 31250000000),
    0,
    (1 / 125000000000),
    (-7 / 1000000000000),
    (1 / 1000000000000),
    (-3 / 1000000000000),
    (7 / 1000000000000),
    (-3 / 500000000000),
    (1 / 250000000000),
    (-1 / 1000000000000),
    (1 / 1000000000000),
    (-1 / 500000000000),
    (129007186813 / 125000000000),
    (1 / 200000000000),
    (-3 / 1000000000000),
    0,
    (1 / 500000000000),
    0,
    0,
    (-1 / 1000000000000)]
  delta := ![
    (206411498901 / 200000000000),
    (206411498901 / 200000000000),
    (129007186813 / 125000000000),
    (206411498901 / 200000000000),
    (206411498901 / 200000000000),
    (206411498901 / 200000000000),
    (516028747253 / 500000000000),
    (206411498901 / 200000000000),
    (516028747253 / 500000000000),
    (206411498901 / 200000000000),
    (206411498901 / 200000000000),
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0]

def cost : ℚ := (198517038015618489643133 / 189507147294000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : hedge.verify firstStrip lastStrip payout firstGrid.cell lastGrid.cell cost = true := by
  decide +kernel

def certified : TwoFixingHedge.Instance 21 22 (Fin 21) (Fin 21) :=
  ⟨firstGrid, lastGrid, firstStrip, lastStrip, payout, hedge, cost, accepted⟩

theorem reported_gap :
    0 ≤ cost - (10386940756589 / 9915519250000) ∧ cost - (10386940756589 / 9915519250000) ≤ (1 / 100000 : ℚ) := by
  decide +kernel

end Upper

namespace Lower

def payout : ThresholdPayoff := contract.scale (-1)

def hedge : TwoFixingHedge (Fin 22) (Fin 21) (Fin 21) where
  cash := (-130793790243131862134113 / 126338098196000000000000)
  forward := 0
  first := ![
    (-3 / 1000000000000),
    0,
    (3 / 1000000000000),
    0,
    0,
    0,
    0,
    0,
    0,
    (2678174624139 / 1000000000000),
    (-2678174624139 / 1000000000000),
    (-1 / 1000000000000),
    (1 / 1000000000000),
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0]
  last := ![
    (3715580727273 / 1000000000000),
    (-4458696872727 / 200000000000),
    (19566089999999 / 1000000000000),
    0,
    0,
    (-1 / 500000000000),
    0,
    (3 / 1000000000000),
    (-3 / 1000000000000),
    (1 / 1000000000000),
    (1 / 1000000000000),
    (-1 / 500000000000),
    (1 / 1000000000000),
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0]
  delta := ![
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0]

def cost : ℚ := (-129098459263633239636413 / 126338098196000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : hedge.verify firstStrip lastStrip payout firstGrid.cell lastGrid.cell cost = true := by
  decide +kernel

def certified : TwoFixingHedge.Instance 21 22 (Fin 21) (Fin 21) :=
  ⟨firstGrid, lastGrid, firstStrip, lastStrip, payout, hedge, cost, accepted⟩

theorem reported_gap :
    0 ≤ cost - (-44756894410146791 / 43799909499500000) ∧ cost - (-44756894410146791 / 43799909499500000) ≤ (1 / 100000 : ℚ) := by
  decide +kernel

end Lower

end Case066

namespace Case067

private def firstFixing : Fixing := { September1030.fixing0 with forward := (87169400 / 19909), discount := (19909 / 20000) }

private def lastFixing : Fixing := { September1030.fixing2 with forward := (43480200 / 9869), discount := (9869 / 10000) }

def contract : ThresholdPayoff := thresholdContract .autocall firstFixing lastFixing

def firstStrip : FixingPutStrip (Fin 6) where
  strike := ![
    (776451 / 871694),
    (816269 / 871694),
    (856087 / 871694),
    (895905 / 871694),
    (935723 / 871694),
    (975541 / 871694)]
  quote := ![
    ⟨some (500 / 435847), some (520 / 435847)⟩,
    ⟨some (1270 / 435847), some (1300 / 435847)⟩,
    ⟨some (4240 / 435847), some (4300 / 435847)⟩,
    ⟨some (13780 / 435847), some (14020 / 435847)⟩,
    ⟨some (31920 / 435847), some (32220 / 435847)⟩,
    ⟨some (51750 / 435847), some (52050 / 435847)⟩]

def lastStrip : FixingPutStrip (Fin 6) where
  strike := ![
    (128297 / 144934),
    (404629 / 434802),
    (424367 / 434802),
    (148035 / 144934),
    (463843 / 434802),
    (483581 / 434802)]
  quote := ![
    ⟨some (1205 / 217401), some (1220 / 217401)⟩,
    ⟨some (2195 / 217401), some (2225 / 217401)⟩,
    ⟨some (1400 / 72467), some (1415 / 72467)⟩,
    ⟨some (2715 / 72467), some (8215 / 217401)⟩,
    ⟨some (15205 / 217401), some (15350 / 217401)⟩,
    ⟨some (8145 / 72467), some (8195 / 72467)⟩]

def firstGrid : RationalCutGrid 7 where
  cut := ![
    0,
    (776451 / 871694),
    (816269 / 871694),
    (856087 / 871694),
    (437998 / 435847),
    (895905 / 871694),
    (935723 / 871694),
    (975541 / 871694)]
  zero := by decide +kernel
  increasing := by unfold StrictMono; decide +kernel

def lastGrid : RationalCutGrid 7 where
  cut := ![
    0,
    (128297 / 144934),
    (325677 / 362335),
    (404629 / 434802),
    (424367 / 434802),
    (148035 / 144934),
    (463843 / 434802),
    (483581 / 434802)]
  zero := by decide +kernel
  increasing := by unfold StrictMono; decide +kernel

namespace Upper

def payout : ThresholdPayoff := contract

def hedge : TwoFixingHedge (Fin 8) (Fin 6) (Fin 6) where
  cash := (258817 / 250000)
  forward := 0
  first := ![
    (-1196594238771 / 1000000000000),
    (133908731207 / 200000000000),
    (-401726193621 / 200000000000),
    (133908731207 / 100000000000),
    0,
    0]
  last := ![
    0,
    0,
    0,
    0,
    0,
    0]
  delta := ![
    (296455909091 / 250000000000),
    0,
    0,
    0,
    0,
    0,
    0,
    0]

def cost : ℚ := (2308739852199581 / 2179235000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : hedge.verify firstStrip lastStrip payout firstGrid.cell lastGrid.cell cost = true := by
  decide +kernel

def certified : TwoFixingHedge.Instance 7 7 (Fin 6) (Fin 6) :=
  ⟨firstGrid, lastGrid, firstStrip, lastStrip, payout, hedge, cost, accepted⟩

theorem reported_gap :
    0 ≤ cost - (6855008514548609 / 6470489704250000) ∧ cost - (6855008514548609 / 6470489704250000) ≤ (1 / 100000 : ℚ) := by
  decide +kernel

end Upper

namespace Lower

def payout : ThresholdPayoff := contract.scale (-1)

def hedge : TwoFixingHedge (Fin 8) (Fin 6) (Fin 6) where
  cash := (-1130360384805596257 / 871694000000000000)
  forward := (235097123911 / 1000000000000)
  first := ![
    0,
    0,
    (235097123911 / 1000000000000),
    0,
    0,
    0]
  last := ![
    (-3308846973353 / 1000000000000),
    (1002950542007 / 250000000000),
    0,
    0,
    0,
    (235097123911 / 1000000000000)]
  delta := ![
    0,
    0,
    0,
    0,
    (235097123911 / 1000000000000),
    (235097123911 / 1000000000000),
    (235097123911 / 1000000000000),
    0]

def cost : ℚ := (-63801896282256304770281 / 63169049098000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : hedge.verify firstStrip lastStrip payout firstGrid.cell lastGrid.cell cost = true := by
  decide +kernel

def certified : TwoFixingHedge.Instance 7 7 (Fin 6) (Fin 6) :=
  ⟨firstGrid, lastGrid, firstStrip, lastStrip, payout, hedge, cost, accepted⟩

theorem reported_gap :
    0 ≤ cost - (-8420658685793341983223 / 8337134169009717500000) ∧ cost - (-8420658685793341983223 / 8337134169009717500000) ≤ (1 / 100000 : ℚ) := by
  decide +kernel

end Lower

end Case067

namespace Case068

private def firstFixing : Fixing := { September1030.fixing0 with forward := (87169400 / 19909), discount := (19909 / 20000) }

private def lastFixing : Fixing := { September1030.fixing2 with forward := (434584599 / 98690), discount := (9869 / 10000) }

def contract : ThresholdPayoff := thresholdContract .autocall firstFixing lastFixing

def firstStrip : FixingPutStrip (Fin 11) where
  strike := ![
    (776451 / 871694),
    (398180 / 435847),
    (816269 / 871694),
    (418089 / 435847),
    (856087 / 871694),
    (437998 / 435847),
    (895905 / 871694),
    (457907 / 435847),
    (935723 / 871694),
    (477816 / 435847),
    (975541 / 871694)]
  quote := ![
    ⟨some (500 / 435847), some (520 / 435847)⟩,
    ⟨some (760 / 435847), some (790 / 435847)⟩,
    ⟨some (1270 / 435847), some (1300 / 435847)⟩,
    ⟨some (2290 / 435847), some (2330 / 435847)⟩,
    ⟨some (4240 / 435847), some (4300 / 435847)⟩,
    ⟨some (7790 / 435847), some (7890 / 435847)⟩,
    ⟨some (13780 / 435847), some (14020 / 435847)⟩,
    ⟨some (22260 / 435847), some (22550 / 435847)⟩,
    ⟨some (31920 / 435847), some (32220 / 435847)⟩,
    ⟨some (41820 / 435847), some (42120 / 435847)⟩,
    ⟨some (51750 / 435847), some (52050 / 435847)⟩]

def lastStrip : FixingPutStrip (Fin 11) where
  strike := ![
    (128297000 / 144861533),
    (394760000 / 434584599),
    (404629000 / 434584599),
    (138166000 / 144861533),
    (424367000 / 434584599),
    (434236000 / 434584599),
    (148035000 / 144861533),
    (453974000 / 434584599),
    (463843000 / 434584599),
    (157904000 / 144861533),
    (483581000 / 434584599)]
  quote := ![
    ⟨some (2410000 / 434584599), some (2440000 / 434584599)⟩,
    ⟨some (3230000 / 434584599), some (1090000 / 144861533)⟩,
    ⟨some (4390000 / 434584599), some (4450000 / 434584599)⟩,
    ⟨some (2020000 / 144861533), some (6140000 / 434584599)⟩,
    ⟨some (2800000 / 144861533), some (2830000 / 144861533)⟩,
    ⟨some (3900000 / 144861533), some (3930000 / 144861533)⟩,
    ⟨some (5430000 / 144861533), some (16430000 / 434584599)⟩,
    ⟨some (7530000 / 144861533), some (22730000 / 434584599)⟩,
    ⟨some (30410000 / 434584599), some (30700000 / 434584599)⟩,
    ⟨some (39350000 / 434584599), some (39650000 / 434584599)⟩,
    ⟨some (16290000 / 144861533), some (16390000 / 144861533)⟩]

def firstGrid : RationalCutGrid 11 where
  cut := ![
    0,
    (776451 / 871694),
    (398180 / 435847),
    (816269 / 871694),
    (418089 / 435847),
    (856087 / 871694),
    (437998 / 435847),
    (895905 / 871694),
    (457907 / 435847),
    (935723 / 871694),
    (477816 / 435847),
    (975541 / 871694)]
  zero := by decide +kernel
  increasing := by unfold StrictMono; decide +kernel

def lastGrid : RationalCutGrid 12 where
  cut := ![
    0,
    (128297000 / 144861533),
    (130270800 / 144861533),
    (394760000 / 434584599),
    (404629000 / 434584599),
    (138166000 / 144861533),
    (424367000 / 434584599),
    (434236000 / 434584599),
    (148035000 / 144861533),
    (453974000 / 434584599),
    (463843000 / 434584599),
    (157904000 / 144861533),
    (483581000 / 434584599)]
  zero := by decide +kernel
  increasing := by unfold StrictMono; decide +kernel

namespace Upper

def payout : ThresholdPayoff := contract

def hedge : TwoFixingHedge (Fin 12) (Fin 11) (Fin 11) where
  cash := (49023147505528179202270741 / 47353098430088250000000000)
  forward := 0
  first := ![
    0,
    0,
    0,
    0,
    0,
    (-515091909091 / 500000000000),
    0,
    0,
    0,
    0,
    0]
  last := ![
    (511654791 / 50000000),
    (-3153718298691 / 200000000000),
    (4505311855273 / 1000000000000),
    0,
    0,
    0,
    (113329736091 / 250000000000),
    (288432436909 / 500000000000),
    0,
    0,
    0]
  delta := ![
    (515091909091 / 500000000000),
    (515091909091 / 500000000000),
    (515091909091 / 500000000000),
    (515091909091 / 500000000000),
    (515091909091 / 500000000000),
    (515091909091 / 500000000000),
    0,
    0,
    0,
    0,
    0,
    0]

def cost : ℚ := (8291165620482288714623031 / 7892183071681375000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : hedge.verify firstStrip lastStrip payout firstGrid.cell lastGrid.cell cost = true := by
  decide +kernel

def certified : TwoFixingHedge.Instance 11 12 (Fin 11) (Fin 11) :=
  ⟨firstGrid, lastGrid, firstStrip, lastStrip, payout, hedge, cost, accepted⟩

theorem reported_gap :
    0 ≤ cost - (627762644863619 / 597553823625000) ∧ cost - (627762644863619 / 597553823625000) ≤ (1 / 100000 : ℚ) := by
  decide +kernel

end Upper

namespace Lower

def payout : ThresholdPayoff := contract.scale (-1)

def hedge : TwoFixingHedge (Fin 12) (Fin 11) (Fin 11) where
  cash := (-39218518004397485037721163 / 37882478744070600000000000)
  forward := 0
  first := ![
    0,
    0,
    0,
    0,
    (133908731207 / 100000000000),
    (-133908731207 / 100000000000),
    0,
    0,
    0,
    0,
    0]
  last := ![
    0,
    (-1609938400841 / 250000000000),
    (3713722936909 / 500000000000),
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0]
  delta := ![
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0]

def cost : ℚ := (-12852246954567497972360101 / 12627492914690200000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : hedge.verify firstStrip lastStrip payout firstGrid.cell lastGrid.cell cost = true := by
  decide +kernel

def certified : TwoFixingHedge.Instance 11 12 (Fin 11) (Fin 11) :=
  ⟨firstGrid, lastGrid, firstStrip, lastStrip, payout, hedge, cost, accepted⟩

theorem reported_gap :
    0 ≤ cost - (-111448458131 / 109499500000) ∧ cost - (-111448458131 / 109499500000) ≤ (1 / 100000 : ℚ) := by
  decide +kernel

end Lower

end Case068

namespace Case069

private def firstFixing : Fixing := { September1030.fixing0 with forward := (87169400 / 19909), discount := (19909 / 20000) }

private def lastFixing : Fixing := { September1030.fixing2 with forward := (435019401 / 98690), discount := (9869 / 10000) }

def contract : ThresholdPayoff := thresholdContract .autocall firstFixing lastFixing

def firstStrip : FixingPutStrip (Fin 11) where
  strike := ![
    (776451 / 871694),
    (398180 / 435847),
    (816269 / 871694),
    (418089 / 435847),
    (856087 / 871694),
    (437998 / 435847),
    (895905 / 871694),
    (457907 / 435847),
    (935723 / 871694),
    (477816 / 435847),
    (975541 / 871694)]
  quote := ![
    ⟨some (500 / 435847), some (520 / 435847)⟩,
    ⟨some (760 / 435847), some (790 / 435847)⟩,
    ⟨some (1270 / 435847), some (1300 / 435847)⟩,
    ⟨some (2290 / 435847), some (2330 / 435847)⟩,
    ⟨some (4240 / 435847), some (4300 / 435847)⟩,
    ⟨some (7790 / 435847), some (7890 / 435847)⟩,
    ⟨some (13780 / 435847), some (14020 / 435847)⟩,
    ⟨some (22260 / 435847), some (22550 / 435847)⟩,
    ⟨some (31920 / 435847), some (32220 / 435847)⟩,
    ⟨some (41820 / 435847), some (42120 / 435847)⟩,
    ⟨some (51750 / 435847), some (52050 / 435847)⟩]

def lastStrip : FixingPutStrip (Fin 11) where
  strike := ![
    (128297000 / 145006467),
    (394760000 / 435019401),
    (404629000 / 435019401),
    (138166000 / 145006467),
    (424367000 / 435019401),
    (434236000 / 435019401),
    (49345000 / 48335489),
    (19738000 / 18913887),
    (463843000 / 435019401),
    (157904000 / 145006467),
    (483581000 / 435019401)]
  quote := ![
    ⟨some (2410000 / 435019401), some (2440000 / 435019401)⟩,
    ⟨some (3230000 / 435019401), some (1090000 / 145006467)⟩,
    ⟨some (4390000 / 435019401), some (4450000 / 435019401)⟩,
    ⟨some (2020000 / 145006467), some (6140000 / 435019401)⟩,
    ⟨some (2800000 / 145006467), some (2830000 / 145006467)⟩,
    ⟨some (1300000 / 48335489), some (1310000 / 48335489)⟩,
    ⟨some (1810000 / 48335489), some (16430000 / 435019401)⟩,
    ⟨some (2510000 / 48335489), some (22730000 / 435019401)⟩,
    ⟨some (30410000 / 435019401), some (30700000 / 435019401)⟩,
    ⟨some (39350000 / 435019401), some (39650000 / 435019401)⟩,
    ⟨some (5430000 / 48335489), some (16390000 / 145006467)⟩]

def firstGrid : RationalCutGrid 11 where
  cut := ![
    0,
    (776451 / 871694),
    (398180 / 435847),
    (816269 / 871694),
    (418089 / 435847),
    (856087 / 871694),
    (437998 / 435847),
    (895905 / 871694),
    (457907 / 435847),
    (935723 / 871694),
    (477816 / 435847),
    (975541 / 871694)]
  zero := by decide +kernel
  increasing := by unfold StrictMono; decide +kernel

def lastGrid : RationalCutGrid 12 where
  cut := ![
    0,
    (128297000 / 145006467),
    (43423600 / 48335489),
    (394760000 / 435019401),
    (404629000 / 435019401),
    (138166000 / 145006467),
    (424367000 / 435019401),
    (434236000 / 435019401),
    (49345000 / 48335489),
    (19738000 / 18913887),
    (463843000 / 435019401),
    (157904000 / 145006467),
    (483581000 / 435019401)]
  zero := by decide +kernel
  increasing := by unfold StrictMono; decide +kernel

namespace Upper

def payout : ThresholdPayoff := contract

def hedge : TwoFixingHedge (Fin 12) (Fin 11) (Fin 11) where
  cash := (49072195176861851652168509 / 47400475216911750000000000)
  forward := 0
  first := ![
    0,
    0,
    0,
    0,
    0,
    (-515091909091 / 500000000000),
    0,
    0,
    0,
    0,
    0]
  last := ![
    (515568009 / 50000000),
    (-7939080798727 / 500000000000),
    (4536617599273 / 1000000000000),
    0,
    0,
    0,
    (101590082091 / 250000000000),
    (311911744909 / 500000000000),
    0,
    0,
    0]
  delta := ![
    (515091909091 / 500000000000),
    (515091909091 / 500000000000),
    (515091909091 / 500000000000),
    (515091909091 / 500000000000),
    (515091909091 / 500000000000),
    (515091909091 / 500000000000),
    0,
    0,
    0,
    0,
    0,
    0]

def cost : ℚ := (4152069068499658435465297 / 3950039601409312500000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : hedge.verify firstStrip lastStrip payout firstGrid.cell lastGrid.cell cost = true := by
  decide +kernel

def certified : TwoFixingHedge.Instance 11 12 (Fin 11) (Fin 11) :=
  ⟨firstGrid, lastGrid, firstStrip, lastStrip, payout, hedge, cost, accepted⟩

theorem reported_gap :
    0 ≤ cost - (628744854320381 / 598151676375000) ∧ cost - (628744854320381 / 598151676375000) ≤ (1 / 100000 : ℚ) := by
  decide +kernel

end Upper

namespace Lower

def payout : ThresholdPayoff := contract.scale (-1)

def hedge : TwoFixingHedge (Fin 12) (Fin 11) (Fin 11) where
  cash := (-39257756141483342047377437 / 37920380173529400000000000)
  forward := 0
  first := ![
    0,
    0,
    0,
    0,
    (133908731207 / 100000000000),
    (-133908731207 / 100000000000),
    0,
    0,
    0,
    0,
    0]
  last := ![
    0,
    (-1289239315691 / 200000000000),
    (7434877035273 / 1000000000000),
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0]
  delta := ![
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0]

def cost : ℚ := (-12865105630864469214202099 / 12640126724509800000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : hedge.verify firstStrip lastStrip payout firstGrid.cell lastGrid.cell cost = true := by
  decide +kernel

def certified : TwoFixingHedge.Instance 11 12 (Fin 11) (Fin 11) :=
  ⟨firstGrid, lastGrid, firstStrip, lastStrip, payout, hedge, cost, accepted⟩

theorem reported_gap :
    0 ≤ cost - (-111448458131 / 109499500000) ∧ cost - (-111448458131 / 109499500000) ≤ (1 / 100000 : ℚ) := by
  decide +kernel

end Lower

end Case069

namespace Case070

private def firstFixing : Fixing := { September1030.fixing0 with forward := (87169400 / 19909), discount := (19909 / 20000) }

private def lastFixing : Fixing := { September1030.fixing2 with forward := (43480200 / 9869), discount := (9859131 / 10000000) }

def contract : ThresholdPayoff := thresholdContract .autocall firstFixing lastFixing

def firstStrip : FixingPutStrip (Fin 11) where
  strike := ![
    (776451 / 871694),
    (398180 / 435847),
    (816269 / 871694),
    (418089 / 435847),
    (856087 / 871694),
    (437998 / 435847),
    (895905 / 871694),
    (457907 / 435847),
    (935723 / 871694),
    (477816 / 435847),
    (975541 / 871694)]
  quote := ![
    ⟨some (500 / 435847), some (520 / 435847)⟩,
    ⟨some (760 / 435847), some (790 / 435847)⟩,
    ⟨some (1270 / 435847), some (1300 / 435847)⟩,
    ⟨some (2290 / 435847), some (2330 / 435847)⟩,
    ⟨some (4240 / 435847), some (4300 / 435847)⟩,
    ⟨some (7790 / 435847), some (7890 / 435847)⟩,
    ⟨some (13780 / 435847), some (14020 / 435847)⟩,
    ⟨some (22260 / 435847), some (22550 / 435847)⟩,
    ⟨some (31920 / 435847), some (32220 / 435847)⟩,
    ⟨some (41820 / 435847), some (42120 / 435847)⟩,
    ⟨some (51750 / 435847), some (52050 / 435847)⟩]

def lastStrip : FixingPutStrip (Fin 11) where
  strike := ![
    (128297 / 144934),
    (197380 / 217401),
    (404629 / 434802),
    (69083 / 72467),
    (424367 / 434802),
    (217118 / 217401),
    (148035 / 144934),
    (226987 / 217401),
    (463843 / 434802),
    (78952 / 72467),
    (483581 / 434802)]
  quote := ![
    ⟨some (1205000 / 217183599), some (1220000 / 217183599)⟩,
    ⟨some (1615000 / 217183599), some (545000 / 72394533)⟩,
    ⟨some (2195000 / 217183599), some (2225000 / 217183599)⟩,
    ⟨some (1010000 / 72394533), some (3070000 / 217183599)⟩,
    ⟨some (1400000 / 72394533), some (1415000 / 72394533)⟩,
    ⟨some (650000 / 24131511), some (655000 / 24131511)⟩,
    ⟨some (905000 / 24131511), some (8215000 / 217183599)⟩,
    ⟨some (1255000 / 24131511), some (11365000 / 217183599)⟩,
    ⟨some (15205000 / 217183599), some (15350000 / 217183599)⟩,
    ⟨some (19675000 / 217183599), some (19825000 / 217183599)⟩,
    ⟨some (905000 / 8043837), some (8195000 / 72394533)⟩]

def firstGrid : RationalCutGrid 11 where
  cut := ![
    0,
    (776451 / 871694),
    (398180 / 435847),
    (816269 / 871694),
    (418089 / 435847),
    (856087 / 871694),
    (437998 / 435847),
    (895905 / 871694),
    (457907 / 435847),
    (935723 / 871694),
    (477816 / 435847),
    (975541 / 871694)]
  zero := by decide +kernel
  increasing := by unfold StrictMono; decide +kernel

def lastGrid : RationalCutGrid 12 where
  cut := ![
    0,
    (128297 / 144934),
    (325677 / 362335),
    (197380 / 217401),
    (404629 / 434802),
    (69083 / 72467),
    (424367 / 434802),
    (217118 / 217401),
    (148035 / 144934),
    (226987 / 217401),
    (463843 / 434802),
    (78952 / 72467),
    (483581 / 434802)]
  zero := by decide +kernel
  increasing := by unfold StrictMono; decide +kernel

namespace Upper

def payout : ThresholdPayoff := contract

def hedge : TwoFixingHedge (Fin 12) (Fin 11) (Fin 11) where
  cash := (196190685364795116518029 / 189507147294000000000000)
  forward := 0
  first := ![
    0,
    0,
    0,
    0,
    0,
    (-515091909091 / 500000000000),
    0,
    0,
    0,
    0,
    0]
  last := ![
    (254849091 / 25000000),
    (-3142761288291 / 200000000000),
    (4489658983273 / 1000000000000),
    0,
    0,
    0,
    (119199563091 / 250000000000),
    (276692782909 / 500000000000),
    0,
    0,
    0]
  delta := ![
    (515091909091 / 500000000000),
    (515091909091 / 500000000000),
    (515091909091 / 500000000000),
    (515091909091 / 500000000000),
    (515091909091 / 500000000000),
    (515091909091 / 500000000000),
    0,
    0,
    0,
    0,
    0,
    0]

def cost : ℚ := (198832304693356244660390531 / 189317640146706000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : hedge.verify firstStrip lastStrip payout firstGrid.cell lastGrid.cell cost = true := by
  decide +kernel

def certified : TwoFixingHedge.Instance 11 12 (Fin 11) (Fin 11) :=
  ⟨firstGrid, lastGrid, firstStrip, lastStrip, payout, hedge, cost, accepted⟩

theorem reported_gap :
    0 ≤ cost - (313635770067619 / 298627448625000) ∧ cost - (313635770067619 / 298627448625000) ≤ (1 / 100000 : ℚ) := by
  decide +kernel

end Upper

namespace Lower

def payout : ThresholdPayoff := contract.scale (-1)

def hedge : TwoFixingHedge (Fin 12) (Fin 11) (Fin 11) where
  cash := (-451218451995998489 / 435847000000000000)
  forward := 0
  first := ![
    0,
    0,
    0,
    0,
    (646210068379 / 500000000000),
    (-646210068379 / 500000000000),
    0,
    0,
    0,
    0,
    0]
  last := ![
    0,
    (-3218266057909 / 500000000000),
    (7423730293091 / 1000000000000),
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0]
  delta := ![
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0]

def cost : ℚ := (-96308259768842959780373491 / 94658820073353000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : hedge.verify firstStrip lastStrip payout firstGrid.cell lastGrid.cell cost = true := by
  decide +kernel

def certified : TwoFixingHedge.Instance 11 12 (Fin 11) (Fin 11) :=
  ⟨firstGrid, lastGrid, firstStrip, lastStrip, payout, hedge, cost, accepted⟩

theorem reported_gap :
    0 ≤ cost - (-1392594250909 / 1368743750000) ∧ cost - (-1392594250909 / 1368743750000) ≤ (1 / 100000 : ℚ) := by
  decide +kernel

end Lower

end Case070

namespace Case071

private def firstFixing : Fixing := { September1030.fixing0 with forward := (87169400 / 19909), discount := (19909 / 20000) }

private def lastFixing : Fixing := { September1030.fixing2 with forward := (43480200 / 9869), discount := (9878869 / 10000000) }

def contract : ThresholdPayoff := thresholdContract .autocall firstFixing lastFixing

def firstStrip : FixingPutStrip (Fin 11) where
  strike := ![
    (776451 / 871694),
    (398180 / 435847),
    (816269 / 871694),
    (418089 / 435847),
    (856087 / 871694),
    (437998 / 435847),
    (895905 / 871694),
    (457907 / 435847),
    (935723 / 871694),
    (477816 / 435847),
    (975541 / 871694)]
  quote := ![
    ⟨some (500 / 435847), some (520 / 435847)⟩,
    ⟨some (760 / 435847), some (790 / 435847)⟩,
    ⟨some (1270 / 435847), some (1300 / 435847)⟩,
    ⟨some (2290 / 435847), some (2330 / 435847)⟩,
    ⟨some (4240 / 435847), some (4300 / 435847)⟩,
    ⟨some (7790 / 435847), some (7890 / 435847)⟩,
    ⟨some (13780 / 435847), some (14020 / 435847)⟩,
    ⟨some (22260 / 435847), some (22550 / 435847)⟩,
    ⟨some (31920 / 435847), some (32220 / 435847)⟩,
    ⟨some (41820 / 435847), some (42120 / 435847)⟩,
    ⟨some (51750 / 435847), some (52050 / 435847)⟩]

def lastStrip : FixingPutStrip (Fin 11) where
  strike := ![
    (128297 / 144934),
    (197380 / 217401),
    (404629 / 434802),
    (69083 / 72467),
    (424367 / 434802),
    (217118 / 217401),
    (148035 / 144934),
    (226987 / 217401),
    (463843 / 434802),
    (78952 / 72467),
    (483581 / 434802)]
  quote := ![
    ⟨some (1205000 / 217618401), some (1220000 / 217618401)⟩,
    ⟨some (1615000 / 217618401), some (545000 / 72539467)⟩,
    ⟨some (2195000 / 217618401), some (2225000 / 217618401)⟩,
    ⟨some (1010000 / 72539467), some (3070000 / 217618401)⟩,
    ⟨some (200000 / 10362781), some (1415000 / 72539467)⟩,
    ⟨some (150000 / 5579959), some (1965000 / 72539467)⟩,
    ⟨some (2715000 / 72539467), some (8215000 / 217618401)⟩,
    ⟨some (3765000 / 72539467), some (11365000 / 217618401)⟩,
    ⟨some (15205000 / 217618401), some (15350000 / 217618401)⟩,
    ⟨some (19675000 / 217618401), some (1525000 / 16739877)⟩,
    ⟨some (8145000 / 72539467), some (745000 / 6594497)⟩]

def firstGrid : RationalCutGrid 11 where
  cut := ![
    0,
    (776451 / 871694),
    (398180 / 435847),
    (816269 / 871694),
    (418089 / 435847),
    (856087 / 871694),
    (437998 / 435847),
    (895905 / 871694),
    (457907 / 435847),
    (935723 / 871694),
    (477816 / 435847),
    (975541 / 871694)]
  zero := by decide +kernel
  increasing := by unfold StrictMono; decide +kernel

def lastGrid : RationalCutGrid 12 where
  cut := ![
    0,
    (128297 / 144934),
    (325677 / 362335),
    (197380 / 217401),
    (404629 / 434802),
    (69083 / 72467),
    (424367 / 434802),
    (217118 / 217401),
    (148035 / 144934),
    (226987 / 217401),
    (463843 / 434802),
    (78952 / 72467),
    (483581 / 434802)]
  zero := by decide +kernel
  increasing := by unfold StrictMono; decide +kernel

namespace Upper

def payout : ThresholdPayoff := contract

def hedge : TwoFixingHedge (Fin 12) (Fin 11) (Fin 11) where
  cash := (196190685364795116518029 / 189507147294000000000000)
  forward := 0
  first := ![
    0,
    0,
    0,
    0,
    0,
    (-515091909091 / 500000000000),
    0,
    0,
    0,
    0,
    0]
  last := ![
    (258762309 / 25000000),
    (-3186589329891 / 200000000000),
    (4552270471273 / 1000000000000),
    0,
    0,
    0,
    (95720255091 / 250000000000),
    (323651398909 / 500000000000),
    0,
    0,
    0]
  delta := ![
    (515091909091 / 500000000000),
    (515091909091 / 500000000000),
    (515091909091 / 500000000000),
    (515091909091 / 500000000000),
    (515091909091 / 500000000000),
    (515091909091 / 500000000000),
    0,
    0,
    0,
    0,
    0,
    0]

def cost : ℚ := (28493569355175855889341067 / 27099522063042000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : hedge.verify firstStrip lastStrip payout firstGrid.cell lastGrid.cell cost = true := by
  decide +kernel

def certified : TwoFixingHedge.Instance 11 12 (Fin 11) (Fin 11) :=
  ⟨firstGrid, lastGrid, firstStrip, lastStrip, payout, hedge, cost, accepted⟩

theorem reported_gap :
    0 ≤ cost - (24201383040337 / 23017330875000) ∧ cost - (24201383040337 / 23017330875000) ≤ (1 / 100000 : ℚ) := by
  decide +kernel

end Upper

namespace Lower

def payout : ThresholdPayoff := contract.scale (-1)

def hedge : TwoFixingHedge (Fin 12) (Fin 11) (Fin 11) where
  cash := (-451218451995999881 / 435847000000000000)
  forward := 0
  first := ![
    0,
    0,
    0,
    0,
    (692877243691 / 500000000000),
    (-692877243691 / 500000000000),
    0,
    0,
    0,
    0,
    0]
  last := ![
    0,
    (-3224709033 / 500000000),
    (929824077 / 125000000),
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0]
  delta := ![
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0]

def cost : ℚ := (-4881441573556593671 / 4794317000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : hedge.verify firstStrip lastStrip payout firstGrid.cell lastGrid.cell cost = true := by
  decide +kernel

def certified : TwoFixingHedge.Instance 11 12 (Fin 11) (Fin 11) :=
  ⟨firstGrid, lastGrid, firstStrip, lastStrip, payout, hedge, cost, accepted⟩

theorem reported_gap :
    0 ≤ cost - (-696808601183 / 684371875000) ∧ cost - (-696808601183 / 684371875000) ≤ (1 / 100000 : ℚ) := by
  decide +kernel

end Lower

end Case071

namespace Case072

private def firstFixing : Fixing := { September1030.fixing0 with forward := (87169400 / 19909), discount := (19909 / 20000) }

private def lastFixing : Fixing := { September1030.fixing2 with forward := (43480200 / 9869), discount := (9869 / 10000) }

def contract : ThresholdPayoff := thresholdContract .autocall firstFixing lastFixing

def firstStrip : FixingPutStrip (Fin 11) where
  strike := ![
    (776451 / 871694),
    (398180 / 435847),
    (816269 / 871694),
    (418089 / 435847),
    (856087 / 871694),
    (437998 / 435847),
    (895905 / 871694),
    (457907 / 435847),
    (935723 / 871694),
    (477816 / 435847),
    (975541 / 871694)]
  quote := ![
    ⟨some (1005 / 871694), some (1035 / 871694)⟩,
    ⟨some (3055 / 1743388), some (3145 / 1743388)⟩,
    ⟨some (5095 / 1743388), some (5185 / 1743388)⟩,
    ⟨some (2295 / 435847), some (2325 / 435847)⟩,
    ⟨some (8495 / 871694), some (8585 / 871694)⟩,
    ⟨some (15605 / 871694), some (15755 / 871694)⟩,
    ⟨some (13810 / 435847), some (13990 / 435847)⟩,
    ⟨some (89185 / 1743388), some (90055 / 1743388)⟩,
    ⟨some (63915 / 871694), some (64365 / 871694)⟩,
    ⟨some (83715 / 871694), some (84165 / 871694)⟩,
    ⟨some (103575 / 871694), some (104025 / 871694)⟩]

def lastStrip : FixingPutStrip (Fin 11) where
  strike := ![
    (128297 / 144934),
    (197380 / 217401),
    (404629 / 434802),
    (69083 / 72467),
    (424367 / 434802),
    (217118 / 217401),
    (148035 / 144934),
    (226987 / 217401),
    (463843 / 434802),
    (78952 / 72467),
    (483581 / 434802)]
  quote := ![
    ⟨some (9655 / 1739208), some (9745 / 1739208)⟩,
    ⟨some (3235 / 434802), some (3265 / 434802)⟩,
    ⟨some (8795 / 869604), some (8885 / 869604)⟩,
    ⟨some (3035 / 217401), some (3065 / 217401)⟩,
    ⟨some (11215 / 579736), some (11305 / 579736)⟩,
    ⟨some (15615 / 579736), some (15705 / 579736)⟩,
    ⟨some (32615 / 869604), some (32825 / 869604)⟩,
    ⟨some (45215 / 869604), some (45425 / 869604)⟩,
    ⟨some (40595 / 579736), some (40885 / 579736)⟩,
    ⟨some (78775 / 869604), some (79225 / 869604)⟩,
    ⟨some (32605 / 289868), some (32755 / 289868)⟩]

def firstGrid : RationalCutGrid 11 where
  cut := ![
    0,
    (776451 / 871694),
    (398180 / 435847),
    (816269 / 871694),
    (418089 / 435847),
    (856087 / 871694),
    (437998 / 435847),
    (895905 / 871694),
    (457907 / 435847),
    (935723 / 871694),
    (477816 / 435847),
    (975541 / 871694)]
  zero := by decide +kernel
  increasing := by unfold StrictMono; decide +kernel

def lastGrid : RationalCutGrid 12 where
  cut := ![
    0,
    (128297 / 144934),
    (325677 / 362335),
    (197380 / 217401),
    (404629 / 434802),
    (69083 / 72467),
    (424367 / 434802),
    (217118 / 217401),
    (148035 / 144934),
    (226987 / 217401),
    (463843 / 434802),
    (78952 / 72467),
    (483581 / 434802)]
  zero := by decide +kernel
  increasing := by unfold StrictMono; decide +kernel

namespace Upper

def payout : ThresholdPayoff := contract

def hedge : TwoFixingHedge (Fin 12) (Fin 11) (Fin 11) where
  cash := (196190685364795116518029 / 189507147294000000000000)
  forward := 0
  first := ![
    0,
    0,
    0,
    0,
    0,
    (-515091909091 / 500000000000),
    0,
    0,
    0,
    0,
    0]
  last := ![
    (2568057 / 250000),
    (-3164675309091 / 200000000000),
    (4520964727273 / 1000000000000),
    0,
    0,
    0,
    (107459909091 / 250000000000),
    (300172090909 / 500000000000),
    0,
    0,
    0]
  delta := ![
    (515091909091 / 500000000000),
    (515091909091 / 500000000000),
    (515091909091 / 500000000000),
    (515091909091 / 500000000000),
    (515091909091 / 500000000000),
    (515091909091 / 500000000000),
    0,
    0,
    0,
    0,
    0,
    0]

def cost : ℚ := (398128276097690540098973 / 379014294588000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : hedge.verify firstStrip lastStrip payout firstGrid.cell lastGrid.cell cost = true := by
  decide +kernel

def certified : TwoFixingHedge.Instance 11 12 (Fin 11) (Fin 11) :=
  ⟨firstGrid, lastGrid, firstStrip, lastStrip, payout, hedge, cost, accepted⟩

theorem reported_gap :
    0 ≤ cost - (418668615083 / 398568500000) ∧ cost - (418668615083 / 398568500000) ≤ (1 / 100000 : ℚ) := by
  decide +kernel

end Upper

namespace Lower

def payout : ThresholdPayoff := contract.scale (-1)

def hedge : TwoFixingHedge (Fin 12) (Fin 11) (Fin 11) where
  cash := (-2615875804862665560343 / 2526761963920000000000)
  forward := 0
  first := ![
    0,
    0,
    0,
    0,
    (133908731207 / 100000000000),
    (-133908731207 / 100000000000),
    0,
    0,
    0,
    0,
    0]
  last := ![
    0,
    (-6442975090909 / 1000000000000),
    (1486232290909 / 200000000000),
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0]
  delta := ![
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0]

def cost : ℚ := (-77172048510035180966357 / 75802858917600000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : hedge.verify firstStrip lastStrip payout firstGrid.cell lastGrid.cell cost = true := by
  decide +kernel

def certified : TwoFixingHedge.Instance 11 12 (Fin 11) (Fin 11) :=
  ⟨firstGrid, lastGrid, firstStrip, lastStrip, payout, hedge, cost, accepted⟩

theorem reported_gap :
    0 ≤ cost - (-222954670747 / 218999000000) ∧ cost - (-222954670747 / 218999000000) ≤ (1 / 100000 : ℚ) := by
  decide +kernel

end Lower

end Case072

namespace Case073

private def firstFixing : Fixing := { September1030.fixing0 with forward := (87169400 / 19909), discount := (19909 / 20000) }

private def lastFixing : Fixing := { September1030.fixing2 with forward := (43480200 / 9869), discount := (9869 / 10000) }

def contract : ThresholdPayoff := thresholdContract .autocall firstFixing lastFixing

def firstStrip : FixingPutStrip (Fin 11) where
  strike := ![
    (776451 / 871694),
    (398180 / 435847),
    (816269 / 871694),
    (418089 / 435847),
    (856087 / 871694),
    (437998 / 435847),
    (895905 / 871694),
    (457907 / 435847),
    (935723 / 871694),
    (477816 / 435847),
    (975541 / 871694)]
  quote := ![
    ⟨some (495 / 435847), some (525 / 435847)⟩,
    ⟨some (1505 / 871694), some (1595 / 871694)⟩,
    ⟨some (2525 / 871694), some (2615 / 871694)⟩,
    ⟨some (2280 / 435847), some (2340 / 435847)⟩,
    ⟨some (4225 / 435847), some (4315 / 435847)⟩,
    ⟨some (7765 / 435847), some (7915 / 435847)⟩,
    ⟨some (13720 / 435847), some (14080 / 435847)⟩,
    ⟨some (44375 / 871694), some (45245 / 871694)⟩,
    ⟨some (31845 / 435847), some (32295 / 435847)⟩,
    ⟨some (41745 / 435847), some (42195 / 435847)⟩,
    ⟨some (51675 / 435847), some (52125 / 435847)⟩]

def lastStrip : FixingPutStrip (Fin 11) where
  strike := ![
    (128297 / 144934),
    (197380 / 217401),
    (404629 / 434802),
    (69083 / 72467),
    (424367 / 434802),
    (217118 / 217401),
    (148035 / 144934),
    (226987 / 217401),
    (463843 / 434802),
    (78952 / 72467),
    (483581 / 434802)]
  quote := ![
    ⟨some (4805 / 869604), some (4895 / 869604)⟩,
    ⟨some (1610 / 217401), some (1640 / 217401)⟩,
    ⟨some (4375 / 434802), some (4465 / 434802)⟩,
    ⟨some (3020 / 217401), some (3080 / 217401)⟩,
    ⟨some (5585 / 289868), some (5675 / 289868)⟩,
    ⟨some (7785 / 289868), some (7875 / 289868)⟩,
    ⟨some (16255 / 434802), some (16465 / 434802)⟩,
    ⟨some (22555 / 434802), some (22765 / 434802)⟩,
    ⟨some (20225 / 289868), some (20515 / 289868)⟩,
    ⟨some (39275 / 434802), some (39725 / 434802)⟩,
    ⟨some (16265 / 144934), some (16415 / 144934)⟩]

def firstGrid : RationalCutGrid 11 where
  cut := ![
    0,
    (776451 / 871694),
    (398180 / 435847),
    (816269 / 871694),
    (418089 / 435847),
    (856087 / 871694),
    (437998 / 435847),
    (895905 / 871694),
    (457907 / 435847),
    (935723 / 871694),
    (477816 / 435847),
    (975541 / 871694)]
  zero := by decide +kernel
  increasing := by unfold StrictMono; decide +kernel

def lastGrid : RationalCutGrid 12 where
  cut := ![
    0,
    (128297 / 144934),
    (325677 / 362335),
    (197380 / 217401),
    (404629 / 434802),
    (69083 / 72467),
    (424367 / 434802),
    (217118 / 217401),
    (148035 / 144934),
    (226987 / 217401),
    (463843 / 434802),
    (78952 / 72467),
    (483581 / 434802)]
  zero := by decide +kernel
  increasing := by unfold StrictMono; decide +kernel

namespace Upper

def payout : ThresholdPayoff := contract

def hedge : TwoFixingHedge (Fin 12) (Fin 11) (Fin 11) where
  cash := (12261917835297812931233 / 11844196705875000000000)
  forward := 0
  first := ![
    0,
    0,
    0,
    0,
    0,
    (-515091909091 / 500000000000),
    0,
    0,
    0,
    0,
    0]
  last := ![
    (2568057 / 250000),
    (-7911688272727 / 500000000000),
    (4520964727273 / 1000000000000),
    0,
    0,
    0,
    (107459909091 / 250000000000),
    (300172090909 / 500000000000),
    0,
    0,
    0]
  delta := ![
    (515091909091 / 500000000000),
    (515091909091 / 500000000000),
    (515091909091 / 500000000000),
    (515091909091 / 500000000000),
    (515091909091 / 500000000000),
    (515091909091 / 500000000000),
    0,
    0,
    0,
    0,
    0,
    0]

def cost : ℚ := (66434219723887202512911 / 63169049098000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : hedge.verify firstStrip lastStrip payout firstGrid.cell lastGrid.cell cost = true := by
  decide +kernel

def certified : TwoFixingHedge.Instance 11 12 (Fin 11) (Fin 11) :=
  ⟨firstGrid, lastGrid, firstStrip, lastStrip, payout, hedge, cost, accepted⟩

theorem reported_gap :
    0 ≤ cost - (209585134509 / 199284250000) ∧ cost - (209585134509 / 199284250000) ≤ (1 / 100000 : ℚ) := by
  decide +kernel

end Upper

namespace Lower

def payout : ThresholdPayoff := contract.scale (-1)

def hedge : TwoFixingHedge (Fin 12) (Fin 11) (Fin 11) where
  cash := (-2615875804862665560343 / 2526761963920000000000)
  forward := 0
  first := ![
    0,
    0,
    0,
    0,
    (133908731207 / 100000000000),
    (-133908731207 / 100000000000),
    0,
    0,
    0,
    0,
    0]
  last := ![
    0,
    (-6442975090909 / 1000000000000),
    (1486232290909 / 200000000000),
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0]
  delta := ![
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0]

def cost : ℚ := (-19278019062203770240481 / 18950714729400000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : hedge.verify firstStrip lastStrip payout firstGrid.cell lastGrid.cell cost = true := by
  decide +kernel

def certified : TwoFixingHedge.Instance 11 12 (Fin 11) (Fin 11) :=
  ⟨firstGrid, lastGrid, firstStrip, lastStrip, payout, hedge, cost, accepted⟩

theorem reported_gap :
    0 ≤ cost - (-55695351823 / 54749750000) ∧ cost - (-55695351823 / 54749750000) ≤ (1 / 100000 : ℚ) := by
  decide +kernel

end Lower

end Case073

end DufetelleMath.Examples.ArchivedSPXPrimal.SemiStatic.September1030
