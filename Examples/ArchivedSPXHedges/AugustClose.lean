import Examples.ArchivedSPXDual.Common
import Examples.ArchivedSPXPrimal.AugustClose
import DufetelleMath.MathematicalFinance.TwoFixingHedgeCertificate
import Mathlib.Data.Fin.VecNotation

/-! Generated from the exact V13 portfolio data at the AugustClose snapshot. -/

namespace DufetelleMath.Examples.ArchivedSPXPrimal.SemiStatic.AugustClose

open MathematicalFinance DufetelleMath.MeasureTheory DufetelleMath.Optimization
open scoped BigOperators

namespace Case040

private def firstFixing : Fixing := { AugustClose.fixing0 with forward := (29325600 / 6611), discount := (19833 / 20000) }

private def lastFixing : Fixing := { AugustClose.fixing1 with forward := (6278900 / 1411), discount := (9877 / 10000) }

def contract : ThresholdPayoff := thresholdContract .autocall firstFixing lastFixing

def firstStrip : FixingPutStrip (Fin 11) where
  strike := ![
    (85943 / 97752),
    (33055 / 36657),
    (271051 / 293256),
    (46277 / 48876),
    (284273 / 293256),
    (72721 / 73314),
    (33055 / 32584),
    (152053 / 146628),
    (310717 / 293256),
    (13222 / 12219),
    (323939 / 293256)]
  quote := ![
    ⟨some (565 / 219942), some (290 / 109971)⟩,
    ⟨some (805 / 219942), some (275 / 73314)⟩,
    ⟨some (590 / 109971), some (1205 / 219942)⟩,
    ⟨some (1765 / 219942), some (1795 / 219942)⟩,
    ⟨some (440 / 36657), some (1340 / 109971)⟩,
    ⟨some (2000 / 109971), some (75 / 4073)⟩,
    ⟨some (3050 / 109971), some (3100 / 109971)⟩,
    ⟨some (4580 / 109971), some (1585 / 36657)⟩,
    ⟨some (6635 / 109971), some (2285 / 36657)⟩,
    ⟨some (17975 / 219942), some (18365 / 219942)⟩,
    ⟨some (22835 / 219942), some (3880 / 36657)⟩]

def lastStrip : FixingPutStrip (Fin 11) where
  strike := ![
    (55029 / 62789),
    (56440 / 62789),
    (57851 / 62789),
    (59262 / 62789),
    (60673 / 62789),
    (62084 / 62789),
    (63495 / 62789),
    (64906 / 62789),
    (66317 / 62789),
    (67728 / 62789),
    (69139 / 62789)]
  quote := ![
    ⟨some (60 / 11879), some (2250 / 439523)⟩,
    ⟨some (2910 / 439523), some (2970 / 439523)⟩,
    ⟨some (3890 / 439523), some (3980 / 439523)⟩,
    ⟨some (5290 / 439523), some (5360 / 439523)⟩,
    ⟨some (7230 / 439523), some (7320 / 439523)⟩,
    ⟨some (9980 / 439523), some (10110 / 439523)⟩,
    ⟨some (13840 / 439523), some (2010 / 62789)⟩,
    ⟨some (19380 / 439523), some (19650 / 439523)⟩,
    ⟨some (26120 / 439523), some (3920 / 62789)⟩,
    ⟨some (930 / 11879), some (36700 / 439523)⟩,
    ⟨some (44370 / 439523), some (1220 / 11879)⟩]

def firstGrid : RationalCutGrid 11 where
  cut := ![
    0,
    (85943 / 97752),
    (33055 / 36657),
    (271051 / 293256),
    (46277 / 48876),
    (284273 / 293256),
    (72721 / 73314),
    (33055 / 32584),
    (152053 / 146628),
    (310717 / 293256),
    (13222 / 12219),
    (323939 / 293256)]
  zero := by decide +kernel
  increasing := by unfold StrictMono; decide +kernel

def lastGrid : RationalCutGrid 12 where
  cut := ![
    0,
    (55029 / 62789),
    (279378 / 313945),
    (56440 / 62789),
    (57851 / 62789),
    (59262 / 62789),
    (60673 / 62789),
    (62084 / 62789),
    (63495 / 62789),
    (64906 / 62789),
    (66317 / 62789),
    (67728 / 62789),
    (69139 / 62789)]
  zero := by decide +kernel
  increasing := by unfold StrictMono; decide +kernel

namespace Upper

def payout : ThresholdPayoff := contract

def hedge : TwoFixingHedge (Fin 12) (Fin 11) (Fin 11) where
  cash := (257829 / 250000)
  forward := 0
  first := ![
    0,
    0,
    0,
    0,
    0,
    (-430137 / 250000),
    (208029 / 312500),
    0,
    0,
    0,
    0]
  last := ![
    (11867121 / 1250000),
    (-9229983 / 625000),
    (1318569 / 312500),
    0,
    0,
    0,
    (1318569 / 1250000),
    0,
    0,
    0,
    0]
  delta := ![
    (1318569 / 1250000),
    (1318569 / 1250000),
    (1318569 / 1250000),
    (1318569 / 1250000),
    (1318569 / 1250000),
    (1318569 / 1250000),
    0,
    0,
    0,
    0,
    0,
    0]

def cost : ℚ := (9545395193 / 9164250000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : hedge.verify firstStrip lastStrip payout firstGrid.cell lastGrid.cell cost = true := by
  decide +kernel

def certified : TwoFixingHedge.Instance 11 12 (Fin 11) (Fin 11) :=
  ⟨firstGrid, lastGrid, firstStrip, lastStrip, payout, hedge, cost, accepted⟩

theorem witness_gap :
    0 ≤ cost - (AugustClose.Fixings01Autocall.highLaw.price AugustClose.Fixings01Autocall.contract) ∧ cost - (AugustClose.Fixings01Autocall.highLaw.price AugustClose.Fixings01Autocall.contract) ≤ (1 / 100000 : ℚ) := by
  rw [AugustClose.Fixings01Autocall.high_price]
  decide +kernel

end Upper

namespace Lower

def payout : ThresholdPayoff := contract.scale (-1)

def hedge : TwoFixingHedge (Fin 12) (Fin 11) (Fin 11) where
  cash := (-151219802447999083 / 146628000000000000)
  forward := 0
  first := ![
    0,
    0,
    0,
    0,
    (785150688247 / 500000000000),
    (-785150688247 / 500000000000),
    0,
    0,
    0,
    0,
    0]
  last := ![
    0,
    (-6512931727273 / 1000000000000),
    (1877961909091 / 250000000000),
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

def cost : ℚ := (-7274129929305790835761 / 7160708716000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : hedge.verify firstStrip lastStrip payout firstGrid.cell lastGrid.cell cost = true := by
  decide +kernel

def certified : TwoFixingHedge.Instance 11 12 (Fin 11) (Fin 11) :=
  ⟨firstGrid, lastGrid, firstStrip, lastStrip, payout, hedge, cost, accepted⟩

theorem witness_gap :
    0 ≤ cost - (-(AugustClose.Fixings01Autocall.lowLaw.price AugustClose.Fixings01Autocall.contract)) ∧ cost - (-(AugustClose.Fixings01Autocall.lowLaw.price AugustClose.Fixings01Autocall.contract)) ≤ (1 / 100000 : ℚ) := by
  rw [AugustClose.Fixings01Autocall.low_price]
  decide +kernel

end Lower

end Case040

namespace Case041

private def firstFixing : Fixing := { AugustClose.fixing0 with forward := (29325600 / 6611), discount := (19833 / 20000) }

private def lastFixing : Fixing := { AugustClose.fixing1 with forward := (6278900 / 1411), discount := (9877 / 10000) }

def contract : ThresholdPayoff := thresholdContract .memory firstFixing lastFixing

def firstStrip : FixingPutStrip (Fin 11) where
  strike := ![
    (85943 / 97752),
    (33055 / 36657),
    (271051 / 293256),
    (46277 / 48876),
    (284273 / 293256),
    (72721 / 73314),
    (33055 / 32584),
    (152053 / 146628),
    (310717 / 293256),
    (13222 / 12219),
    (323939 / 293256)]
  quote := ![
    ⟨some (565 / 219942), some (290 / 109971)⟩,
    ⟨some (805 / 219942), some (275 / 73314)⟩,
    ⟨some (590 / 109971), some (1205 / 219942)⟩,
    ⟨some (1765 / 219942), some (1795 / 219942)⟩,
    ⟨some (440 / 36657), some (1340 / 109971)⟩,
    ⟨some (2000 / 109971), some (75 / 4073)⟩,
    ⟨some (3050 / 109971), some (3100 / 109971)⟩,
    ⟨some (4580 / 109971), some (1585 / 36657)⟩,
    ⟨some (6635 / 109971), some (2285 / 36657)⟩,
    ⟨some (17975 / 219942), some (18365 / 219942)⟩,
    ⟨some (22835 / 219942), some (3880 / 36657)⟩]

def lastStrip : FixingPutStrip (Fin 11) where
  strike := ![
    (55029 / 62789),
    (56440 / 62789),
    (57851 / 62789),
    (59262 / 62789),
    (60673 / 62789),
    (62084 / 62789),
    (63495 / 62789),
    (64906 / 62789),
    (66317 / 62789),
    (67728 / 62789),
    (69139 / 62789)]
  quote := ![
    ⟨some (60 / 11879), some (2250 / 439523)⟩,
    ⟨some (2910 / 439523), some (2970 / 439523)⟩,
    ⟨some (3890 / 439523), some (3980 / 439523)⟩,
    ⟨some (5290 / 439523), some (5360 / 439523)⟩,
    ⟨some (7230 / 439523), some (7320 / 439523)⟩,
    ⟨some (9980 / 439523), some (10110 / 439523)⟩,
    ⟨some (13840 / 439523), some (2010 / 62789)⟩,
    ⟨some (19380 / 439523), some (19650 / 439523)⟩,
    ⟨some (26120 / 439523), some (3920 / 62789)⟩,
    ⟨some (930 / 11879), some (36700 / 439523)⟩,
    ⟨some (44370 / 439523), some (1220 / 11879)⟩]

def firstGrid : RationalCutGrid 12 where
  cut := ![
    0,
    (85943 / 97752),
    (33055 / 36657),
    (271051 / 293256),
    (1381699 / 1466280),
    (46277 / 48876),
    (284273 / 293256),
    (72721 / 73314),
    (33055 / 32584),
    (152053 / 146628),
    (310717 / 293256),
    (13222 / 12219),
    (323939 / 293256)]
  zero := by decide +kernel
  increasing := by unfold StrictMono; decide +kernel

def lastGrid : RationalCutGrid 13 where
  cut := ![
    0,
    (55029 / 62789),
    (279378 / 313945),
    (56440 / 62789),
    (57851 / 62789),
    (294899 / 313945),
    (59262 / 62789),
    (60673 / 62789),
    (62084 / 62789),
    (63495 / 62789),
    (64906 / 62789),
    (66317 / 62789),
    (67728 / 62789),
    (69139 / 62789)]
  zero := by decide +kernel
  increasing := by unfold StrictMono; decide +kernel

namespace Upper

def payout : ThresholdPayoff := contract

def hedge : TwoFixingHedge (Fin 13) (Fin 11) (Fin 11) where
  cash := (9403642674230139743563 / 9206625492000000000000)
  forward := 0
  first := ![
    0,
    0,
    (-1 / 1000000000000),
    (-85126338829 / 125000000000),
    (22700357021 / 200000000000),
    (-1211336636159 / 1000000000000),
    (88090647439 / 125000000000),
    0,
    0,
    0,
    0]
  last := ![
    (94475524393 / 40000000000),
    (-2007949696531 / 500000000000),
    (288317278139 / 100000000000),
    (-2152976909601 / 1000000000000),
    (1043009887 / 2500000000),
    0,
    (506611456647 / 1000000000000),
    0,
    0,
    0,
    0]
  delta := ![
    (537060191087 / 500000000000),
    (537060191087 / 500000000000),
    (537060191087 / 500000000000),
    (537060191087 / 500000000000),
    (506611456647 / 1000000000000),
    (506611456647 / 1000000000000),
    (506611456647 / 1000000000000),
    0,
    0,
    0,
    0,
    0,
    0]

def cost : ℚ := (65994160923924707849261 / 64446378444000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : hedge.verify firstStrip lastStrip payout firstGrid.cell lastGrid.cell cost = true := by
  decide +kernel

def certified : TwoFixingHedge.Instance 12 13 (Fin 11) (Fin 11) :=
  ⟨firstGrid, lastGrid, firstStrip, lastStrip, payout, hedge, cost, accepted⟩

theorem witness_gap :
    0 ≤ cost - (AugustClose.Fixings01Memory.highLaw.price AugustClose.Fixings01Memory.contract) ∧ cost - (AugustClose.Fixings01Memory.highLaw.price AugustClose.Fixings01Memory.contract) ≤ (1 / 100000 : ℚ) := by
  rw [AugustClose.Fixings01Memory.high_price]
  decide +kernel

end Upper

namespace Lower

def payout : ThresholdPayoff := contract.scale (-1)

def hedge : TwoFixingHedge (Fin 13) (Fin 11) (Fin 11) where
  cash := (-2042799 / 2000000)
  forward := 0
  first := ![
    0,
    0,
    0,
    (-329913 / 250000),
    (2458830238693 / 1000000000000),
    (-1139178238693 / 1000000000000),
    0,
    0,
    0,
    0,
    0]
  last := ![
    0,
    (-2996747727273 / 1000000000000),
    (998915909091 / 250000000000),
    (-1318569 / 1000000),
    (1318569 / 1000000),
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

def cost : ℚ := (-322333544391517453561 / 322231892220000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : hedge.verify firstStrip lastStrip payout firstGrid.cell lastGrid.cell cost = true := by
  decide +kernel

def certified : TwoFixingHedge.Instance 12 13 (Fin 11) (Fin 11) :=
  ⟨firstGrid, lastGrid, firstStrip, lastStrip, payout, hedge, cost, accepted⟩

theorem witness_gap :
    0 ≤ cost - (-(AugustClose.Fixings01Memory.lowLaw.price AugustClose.Fixings01Memory.contract)) ∧ cost - (-(AugustClose.Fixings01Memory.lowLaw.price AugustClose.Fixings01Memory.contract)) ≤ (1 / 100000 : ℚ) := by
  rw [AugustClose.Fixings01Memory.low_price]
  decide +kernel

end Lower

end Case041

namespace Case042

private def firstFixing : Fixing := { AugustClose.fixing0 with forward := (29325600 / 6611), discount := (19833 / 20000) }

private def lastFixing : Fixing := { AugustClose.fixing2 with forward := (12541200 / 2809), discount := (19663 / 20000) }

def contract : ThresholdPayoff := thresholdContract .autocall firstFixing lastFixing

def firstStrip : FixingPutStrip (Fin 11) where
  strike := ![
    (85943 / 97752),
    (33055 / 36657),
    (271051 / 293256),
    (46277 / 48876),
    (284273 / 293256),
    (72721 / 73314),
    (33055 / 32584),
    (152053 / 146628),
    (310717 / 293256),
    (13222 / 12219),
    (323939 / 293256)]
  quote := ![
    ⟨some (565 / 219942), some (290 / 109971)⟩,
    ⟨some (805 / 219942), some (275 / 73314)⟩,
    ⟨some (590 / 109971), some (1205 / 219942)⟩,
    ⟨some (1765 / 219942), some (1795 / 219942)⟩,
    ⟨some (440 / 36657), some (1340 / 109971)⟩,
    ⟨some (2000 / 109971), some (75 / 4073)⟩,
    ⟨some (3050 / 109971), some (3100 / 109971)⟩,
    ⟨some (4580 / 109971), some (1585 / 36657)⟩,
    ⟨some (6635 / 109971), some (2285 / 36657)⟩,
    ⟨some (17975 / 219942), some (18365 / 219942)⟩,
    ⟨some (22835 / 219942), some (3880 / 36657)⟩]

def lastStrip : FixingPutStrip (Fin 11) where
  strike := ![
    (36517 / 41804),
    (28090 / 31353),
    (115169 / 125412),
    (2809 / 2986),
    (120787 / 125412),
    (30899 / 31353),
    (42135 / 41804),
    (64607 / 62706),
    (132023 / 125412),
    (11236 / 10451),
    (19663 / 17916)]
  quote := ![
    ⟨some (235 / 31353), some (1675 / 219471)⟩,
    ⟨some (695 / 73157), some (705 / 73157)⟩,
    ⟨some (380 / 31353), some (2690 / 219471)⟩,
    ⟨some (3425 / 219471), some (3460 / 219471)⟩,
    ⟨some (635 / 31353), some (640 / 31353)⟩,
    ⟨some (830 / 31353), some (835 / 31353)⟩,
    ⟨some (7640 / 219471), some (1100 / 31353)⟩,
    ⟨some (3375 / 73157), some (3410 / 73157)⟩,
    ⟨some (13375 / 219471), some (13505 / 219471)⟩,
    ⟨some (5770 / 73157), some (5815 / 73157)⟩,
    ⟨some (7200 / 73157), some (21995 / 219471)⟩]

def firstGrid : RationalCutGrid 11 where
  cut := ![
    0,
    (85943 / 97752),
    (33055 / 36657),
    (271051 / 293256),
    (46277 / 48876),
    (284273 / 293256),
    (72721 / 73314),
    (33055 / 32584),
    (152053 / 146628),
    (310717 / 293256),
    (13222 / 12219),
    (323939 / 293256)]
  zero := by decide +kernel
  increasing := by unfold StrictMono; decide +kernel

def lastGrid : RationalCutGrid 12 where
  cut := ![
    0,
    (36517 / 41804),
    (92697 / 104510),
    (28090 / 31353),
    (115169 / 125412),
    (2809 / 2986),
    (120787 / 125412),
    (30899 / 31353),
    (42135 / 41804),
    (64607 / 62706),
    (132023 / 125412),
    (11236 / 10451),
    (19663 / 17916)]
  zero := by decide +kernel
  increasing := by unfold StrictMono; decide +kernel

namespace Upper

def payout : ThresholdPayoff := contract

def hedge : TwoFixingHedge (Fin 12) (Fin 11) (Fin 11) where
  cash := (257829 / 250000)
  forward := 0
  first := ![
    0,
    0,
    0,
    0,
    0,
    (-8289 / 5000),
    (47214 / 78125),
    0,
    0,
    0,
    0]
  last := ![
    (5925717 / 625000),
    (-4608891 / 312500),
    (658413 / 156250),
    0,
    0,
    0,
    (658413 / 625000),
    0,
    0,
    0,
    0]
  delta := ![
    (658413 / 625000),
    (658413 / 625000),
    (658413 / 625000),
    (658413 / 625000),
    (658413 / 625000),
    (658413 / 625000),
    0,
    0,
    0,
    0,
    0,
    0]

def cost : ℚ := (3174062737 / 3054750000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : hedge.verify firstStrip lastStrip payout firstGrid.cell lastGrid.cell cost = true := by
  decide +kernel

def certified : TwoFixingHedge.Instance 11 12 (Fin 11) (Fin 11) :=
  ⟨firstGrid, lastGrid, firstStrip, lastStrip, payout, hedge, cost, accepted⟩

theorem witness_gap :
    0 ≤ cost - (AugustClose.Fixings02Autocall.highLaw.price AugustClose.Fixings02Autocall.contract) ∧ cost - (AugustClose.Fixings02Autocall.highLaw.price AugustClose.Fixings02Autocall.contract) ≤ (1 / 100000 : ℚ) := by
  rw [AugustClose.Fixings02Autocall.high_price]
  decide +kernel

end Upper

namespace Lower

def payout : ThresholdPayoff := contract.scale (-1)

def hedge : TwoFixingHedge (Fin 12) (Fin 11) (Fin 11) where
  cash := (-257829 / 250000)
  forward := 0
  first := ![
    0,
    0,
    0,
    0,
    (676161126607 / 500000000000),
    (-676161126607 / 500000000000),
    0,
    0,
    0,
    0,
    0]
  last := ![
    0,
    (-1626080590909 / 250000000000),
    (3750958909091 / 500000000000),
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

def cost : ℚ := (-690456257968568129 / 684111262500000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : hedge.verify firstStrip lastStrip payout firstGrid.cell lastGrid.cell cost = true := by
  decide +kernel

def certified : TwoFixingHedge.Instance 11 12 (Fin 11) (Fin 11) :=
  ⟨firstGrid, lastGrid, firstStrip, lastStrip, payout, hedge, cost, accepted⟩

theorem witness_gap :
    0 ≤ cost - (-(AugustClose.Fixings02Autocall.lowLaw.price AugustClose.Fixings02Autocall.contract)) ∧ cost - (-(AugustClose.Fixings02Autocall.lowLaw.price AugustClose.Fixings02Autocall.contract)) ≤ (1 / 100000 : ℚ) := by
  rw [AugustClose.Fixings02Autocall.low_price]
  decide +kernel

end Lower

end Case042

namespace Case043

private def firstFixing : Fixing := { AugustClose.fixing0 with forward := (29325600 / 6611), discount := (19833 / 20000) }

private def lastFixing : Fixing := { AugustClose.fixing2 with forward := (12541200 / 2809), discount := (19663 / 20000) }

def contract : ThresholdPayoff := thresholdContract .memory firstFixing lastFixing

def firstStrip : FixingPutStrip (Fin 11) where
  strike := ![
    (85943 / 97752),
    (33055 / 36657),
    (271051 / 293256),
    (46277 / 48876),
    (284273 / 293256),
    (72721 / 73314),
    (33055 / 32584),
    (152053 / 146628),
    (310717 / 293256),
    (13222 / 12219),
    (323939 / 293256)]
  quote := ![
    ⟨some (565 / 219942), some (290 / 109971)⟩,
    ⟨some (805 / 219942), some (275 / 73314)⟩,
    ⟨some (590 / 109971), some (1205 / 219942)⟩,
    ⟨some (1765 / 219942), some (1795 / 219942)⟩,
    ⟨some (440 / 36657), some (1340 / 109971)⟩,
    ⟨some (2000 / 109971), some (75 / 4073)⟩,
    ⟨some (3050 / 109971), some (3100 / 109971)⟩,
    ⟨some (4580 / 109971), some (1585 / 36657)⟩,
    ⟨some (6635 / 109971), some (2285 / 36657)⟩,
    ⟨some (17975 / 219942), some (18365 / 219942)⟩,
    ⟨some (22835 / 219942), some (3880 / 36657)⟩]

def lastStrip : FixingPutStrip (Fin 11) where
  strike := ![
    (36517 / 41804),
    (28090 / 31353),
    (115169 / 125412),
    (2809 / 2986),
    (120787 / 125412),
    (30899 / 31353),
    (42135 / 41804),
    (64607 / 62706),
    (132023 / 125412),
    (11236 / 10451),
    (19663 / 17916)]
  quote := ![
    ⟨some (235 / 31353), some (1675 / 219471)⟩,
    ⟨some (695 / 73157), some (705 / 73157)⟩,
    ⟨some (380 / 31353), some (2690 / 219471)⟩,
    ⟨some (3425 / 219471), some (3460 / 219471)⟩,
    ⟨some (635 / 31353), some (640 / 31353)⟩,
    ⟨some (830 / 31353), some (835 / 31353)⟩,
    ⟨some (7640 / 219471), some (1100 / 31353)⟩,
    ⟨some (3375 / 73157), some (3410 / 73157)⟩,
    ⟨some (13375 / 219471), some (13505 / 219471)⟩,
    ⟨some (5770 / 73157), some (5815 / 73157)⟩,
    ⟨some (7200 / 73157), some (21995 / 219471)⟩]

def firstGrid : RationalCutGrid 12 where
  cut := ![
    0,
    (85943 / 97752),
    (33055 / 36657),
    (271051 / 293256),
    (1381699 / 1466280),
    (46277 / 48876),
    (284273 / 293256),
    (72721 / 73314),
    (33055 / 32584),
    (152053 / 146628),
    (310717 / 293256),
    (13222 / 12219),
    (323939 / 293256)]
  zero := by decide +kernel
  increasing := by unfold StrictMono; decide +kernel

def lastGrid : RationalCutGrid 13 where
  cut := ![
    0,
    (36517 / 41804),
    (92697 / 104510),
    (28090 / 31353),
    (115169 / 125412),
    (587081 / 627060),
    (2809 / 2986),
    (120787 / 125412),
    (30899 / 31353),
    (42135 / 41804),
    (64607 / 62706),
    (132023 / 125412),
    (11236 / 10451),
    (19663 / 17916)]
  zero := by decide +kernel
  increasing := by unfold StrictMono; decide +kernel

namespace Upper

def payout : ThresholdPayoff := contract

def hedge : TwoFixingHedge (Fin 13) (Fin 11) (Fin 11) where
  cash := (23291696715425713427 / 22803708750000000000)
  forward := 0
  first := ![
    0,
    0,
    0,
    (-644996882849 / 1000000000000),
    (4299979219 / 40000000000),
    (-1085468285223 / 1000000000000),
    (276888266323 / 500000000000),
    0,
    0,
    0,
    0]
  last := ![
    (647628943299 / 250000000000),
    (-4371090536083 / 1000000000000),
    (153141507689 / 50000000000),
    (-1155534143471 / 500000000000),
    (497121143471 / 1000000000000),
    0,
    (531691752577 / 1000000000000),
    0,
    0,
    0,
    0]
  delta := ![
    (133648644369 / 125000000000),
    (133648644369 / 125000000000),
    (133648644369 / 125000000000),
    (133648644369 / 125000000000),
    (531691752577 / 1000000000000),
    (531691752577 / 1000000000000),
    (531691752577 / 1000000000000),
    0,
    0,
    0,
    0,
    0,
    0]

def cost : ℚ := (9135033561150736621609 / 8939053830000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : hedge.verify firstStrip lastStrip payout firstGrid.cell lastGrid.cell cost = true := by
  decide +kernel

def certified : TwoFixingHedge.Instance 12 13 (Fin 11) (Fin 11) :=
  ⟨firstGrid, lastGrid, firstStrip, lastStrip, payout, hedge, cost, accepted⟩

theorem witness_gap :
    0 ≤ cost - (AugustClose.Fixings02Memory.highLaw.price AugustClose.Fixings02Memory.contract) ∧ cost - (AugustClose.Fixings02Memory.highLaw.price AugustClose.Fixings02Memory.contract) ≤ (1 / 100000 : ℚ) := by
  rw [AugustClose.Fixings02Memory.high_price]
  decide +kernel

end Upper

namespace Lower

def payout : ThresholdPayoff := contract.scale (-1)

def hedge : TwoFixingHedge (Fin 13) (Fin 11) (Fin 11) where
  cash := (-30030310757 / 25000000000)
  forward := (32767415541 / 200000000000)
  first := ![
    0,
    0,
    0,
    (-1319651999999 / 1000000000000),
    (1483489077703 / 1000000000000),
    0,
    (-1 / 1000000000000),
    (1 / 500000000000),
    0,
    0,
    0]
  last := ![
    0,
    (-2992786363637 / 1000000000000),
    (1995190909091 / 500000000000),
    (-20862720861 / 62500000000),
    (21245807009 / 125000000000),
    0,
    0,
    0,
    (1 / 500000000000),
    (-3 / 500000000000),
    (40959269427 / 250000000000)]
  delta := ![
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    (20479634713 / 125000000000),
    (20479634713 / 125000000000),
    (20479634713 / 125000000000),
    (1638370777 / 10000000000),
    (32767415541 / 200000000000),
    0]

def cost : ℚ := (-3201106696147194811091 / 3218059378800000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : hedge.verify firstStrip lastStrip payout firstGrid.cell lastGrid.cell cost = true := by
  decide +kernel

def certified : TwoFixingHedge.Instance 12 13 (Fin 11) (Fin 11) :=
  ⟨firstGrid, lastGrid, firstStrip, lastStrip, payout, hedge, cost, accepted⟩

theorem witness_gap :
    0 ≤ cost - (-(AugustClose.Fixings02Memory.lowLaw.price AugustClose.Fixings02Memory.contract)) ∧ cost - (-(AugustClose.Fixings02Memory.lowLaw.price AugustClose.Fixings02Memory.contract)) ≤ (1 / 100000 : ℚ) := by
  rw [AugustClose.Fixings02Memory.low_price]
  decide +kernel

end Lower

end Case043

namespace Case044

private def firstFixing : Fixing := { AugustClose.fixing0 with forward := (29325600 / 6611), discount := (19833 / 20000) }

private def lastFixing : Fixing := { AugustClose.fixing3 with forward := (1752040 / 389), discount := (389 / 400) }

def contract : ThresholdPayoff := thresholdContract .autocall firstFixing lastFixing

def firstStrip : FixingPutStrip (Fin 11) where
  strike := ![
    (85943 / 97752),
    (33055 / 36657),
    (271051 / 293256),
    (46277 / 48876),
    (284273 / 293256),
    (72721 / 73314),
    (33055 / 32584),
    (152053 / 146628),
    (310717 / 293256),
    (13222 / 12219),
    (323939 / 293256)]
  quote := ![
    ⟨some (565 / 219942), some (290 / 109971)⟩,
    ⟨some (805 / 219942), some (275 / 73314)⟩,
    ⟨some (590 / 109971), some (1205 / 219942)⟩,
    ⟨some (1765 / 219942), some (1795 / 219942)⟩,
    ⟨some (440 / 36657), some (1340 / 109971)⟩,
    ⟨some (2000 / 109971), some (75 / 4073)⟩,
    ⟨some (3050 / 109971), some (3100 / 109971)⟩,
    ⟨some (4580 / 109971), some (1585 / 36657)⟩,
    ⟨some (6635 / 109971), some (2285 / 36657)⟩,
    ⟨some (17975 / 219942), some (18365 / 219942)⟩,
    ⟨some (22835 / 219942), some (3880 / 36657)⟩]

def lastStrip : FixingPutStrip (Fin 11) where
  strike := ![
    (75855 / 87602),
    (38900 / 43801),
    (79745 / 87602),
    (40845 / 43801),
    (83635 / 87602),
    (42790 / 43801),
    (87525 / 87602),
    (44735 / 43801),
    (91415 / 87602),
    (46680 / 43801),
    (95305 / 87602)]
  quote := ![
    ⟨some (537 / 43801), some (543 / 43801)⟩,
    ⟨some (649 / 43801), some (655 / 43801)⟩,
    ⟨some (787 / 43801), some (794 / 43801)⟩,
    ⟨some (958 / 43801), some (966 / 43801)⟩,
    ⟨some (1172 / 43801), some (1180 / 43801)⟩,
    ⟨some (1440 / 43801), some (1447 / 43801)⟩,
    ⟨some (1774 / 43801), some (1783 / 43801)⟩,
    ⟨some (2194 / 43801), some (2207 / 43801)⟩,
    ⟨some (2712 / 43801), some (2749 / 43801)⟩,
    ⟨some (3345 / 43801), some (3413 / 43801)⟩,
    ⟨some (4097 / 43801), some (4175 / 43801)⟩]

def firstGrid : RationalCutGrid 11 where
  cut := ![
    0,
    (85943 / 97752),
    (33055 / 36657),
    (271051 / 293256),
    (46277 / 48876),
    (284273 / 293256),
    (72721 / 73314),
    (33055 / 32584),
    (152053 / 146628),
    (310717 / 293256),
    (13222 / 12219),
    (323939 / 293256)]
  zero := by decide +kernel
  increasing := by unfold StrictMono; decide +kernel

def lastGrid : RationalCutGrid 12 where
  cut := ![
    0,
    (75855 / 87602),
    (38511 / 43801),
    (38900 / 43801),
    (79745 / 87602),
    (40845 / 43801),
    (83635 / 87602),
    (42790 / 43801),
    (87525 / 87602),
    (44735 / 43801),
    (91415 / 87602),
    (46680 / 43801),
    (95305 / 87602)]
  zero := by decide +kernel
  increasing := by unfold StrictMono; decide +kernel

namespace Upper

def payout : ThresholdPayoff := contract

def hedge : TwoFixingHedge (Fin 12) (Fin 11) (Fin 11) where
  cash := (3311789283512931838957 / 3211226514000000000000)
  forward := 0
  first := ![
    0,
    0,
    0,
    0,
    0,
    (-519862909091 / 500000000000),
    0,
    0,
    0,
    0,
    0]
  last := ![
    (1277487 / 125000),
    (-3152694109091 / 200000000000),
    (4503848727273 / 1000000000000),
    0,
    0,
    0,
    (130576909091 / 250000000000),
    (258709090909 / 500000000000),
    0,
    0,
    0]
  delta := ![
    (519862909091 / 500000000000),
    (519862909091 / 500000000000),
    (519862909091 / 500000000000),
    (519862909091 / 500000000000),
    (519862909091 / 500000000000),
    (519862909091 / 500000000000),
    0,
    0,
    0,
    0,
    0,
    0]

def cost : ℚ := (9966147938448444388181 / 9633679542000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : hedge.verify firstStrip lastStrip payout firstGrid.cell lastGrid.cell cost = true := by
  decide +kernel

def certified : TwoFixingHedge.Instance 11 12 (Fin 11) (Fin 11) :=
  ⟨firstGrid, lastGrid, firstStrip, lastStrip, payout, hedge, cost, accepted⟩

theorem witness_gap :
    0 ≤ cost - (AugustClose.Fixings03Autocall.highLaw.price AugustClose.Fixings03Autocall.contract) ∧ cost - (AugustClose.Fixings03Autocall.highLaw.price AugustClose.Fixings03Autocall.contract) ≤ (1 / 100000 : ℚ) := by
  rw [AugustClose.Fixings03Autocall.high_price]
  decide +kernel

end Upper

namespace Lower

def payout : ThresholdPayoff := contract.scale (-1)

def hedge : TwoFixingHedge (Fin 12) (Fin 11) (Fin 11) where
  cash := (-6623578567023238668239 / 6422453028000000000000)
  forward := 0
  first := ![
    0,
    0,
    0,
    0,
    (421053691121 / 500000000000),
    (-421053691121 / 500000000000),
    0,
    0,
    0,
    0,
    0]
  last := ![
    0,
    (-3245255909091 / 500000000000),
    (7485989090909 / 1000000000000),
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

def cost : ℚ := (-142269916658549665307 / 142721178400000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : hedge.verify firstStrip lastStrip payout firstGrid.cell lastGrid.cell cost = true := by
  decide +kernel

def certified : TwoFixingHedge.Instance 11 12 (Fin 11) (Fin 11) :=
  ⟨firstGrid, lastGrid, firstStrip, lastStrip, payout, hedge, cost, accepted⟩

theorem witness_gap :
    0 ≤ cost - (-(AugustClose.Fixings03Autocall.lowLaw.price AugustClose.Fixings03Autocall.contract)) ∧ cost - (-(AugustClose.Fixings03Autocall.lowLaw.price AugustClose.Fixings03Autocall.contract)) ≤ (1 / 100000 : ℚ) := by
  rw [AugustClose.Fixings03Autocall.low_price]
  decide +kernel

end Lower

end Case044

namespace Case045

private def firstFixing : Fixing := { AugustClose.fixing0 with forward := (29325600 / 6611), discount := (19833 / 20000) }

private def lastFixing : Fixing := { AugustClose.fixing3 with forward := (1752040 / 389), discount := (389 / 400) }

def contract : ThresholdPayoff := thresholdContract .memory firstFixing lastFixing

def firstStrip : FixingPutStrip (Fin 11) where
  strike := ![
    (85943 / 97752),
    (33055 / 36657),
    (271051 / 293256),
    (46277 / 48876),
    (284273 / 293256),
    (72721 / 73314),
    (33055 / 32584),
    (152053 / 146628),
    (310717 / 293256),
    (13222 / 12219),
    (323939 / 293256)]
  quote := ![
    ⟨some (565 / 219942), some (290 / 109971)⟩,
    ⟨some (805 / 219942), some (275 / 73314)⟩,
    ⟨some (590 / 109971), some (1205 / 219942)⟩,
    ⟨some (1765 / 219942), some (1795 / 219942)⟩,
    ⟨some (440 / 36657), some (1340 / 109971)⟩,
    ⟨some (2000 / 109971), some (75 / 4073)⟩,
    ⟨some (3050 / 109971), some (3100 / 109971)⟩,
    ⟨some (4580 / 109971), some (1585 / 36657)⟩,
    ⟨some (6635 / 109971), some (2285 / 36657)⟩,
    ⟨some (17975 / 219942), some (18365 / 219942)⟩,
    ⟨some (22835 / 219942), some (3880 / 36657)⟩]

def lastStrip : FixingPutStrip (Fin 11) where
  strike := ![
    (75855 / 87602),
    (38900 / 43801),
    (79745 / 87602),
    (40845 / 43801),
    (83635 / 87602),
    (42790 / 43801),
    (87525 / 87602),
    (44735 / 43801),
    (91415 / 87602),
    (46680 / 43801),
    (95305 / 87602)]
  quote := ![
    ⟨some (537 / 43801), some (543 / 43801)⟩,
    ⟨some (649 / 43801), some (655 / 43801)⟩,
    ⟨some (787 / 43801), some (794 / 43801)⟩,
    ⟨some (958 / 43801), some (966 / 43801)⟩,
    ⟨some (1172 / 43801), some (1180 / 43801)⟩,
    ⟨some (1440 / 43801), some (1447 / 43801)⟩,
    ⟨some (1774 / 43801), some (1783 / 43801)⟩,
    ⟨some (2194 / 43801), some (2207 / 43801)⟩,
    ⟨some (2712 / 43801), some (2749 / 43801)⟩,
    ⟨some (3345 / 43801), some (3413 / 43801)⟩,
    ⟨some (4097 / 43801), some (4175 / 43801)⟩]

def firstGrid : RationalCutGrid 12 where
  cut := ![
    0,
    (85943 / 97752),
    (33055 / 36657),
    (271051 / 293256),
    (1381699 / 1466280),
    (46277 / 48876),
    (284273 / 293256),
    (72721 / 73314),
    (33055 / 32584),
    (152053 / 146628),
    (310717 / 293256),
    (13222 / 12219),
    (323939 / 293256)]
  zero := by decide +kernel
  increasing := by unfold StrictMono; decide +kernel

def lastGrid : RationalCutGrid 13 where
  cut := ![
    0,
    (75855 / 87602),
    (38511 / 43801),
    (38900 / 43801),
    (79745 / 87602),
    (81301 / 87602),
    (40845 / 43801),
    (83635 / 87602),
    (42790 / 43801),
    (87525 / 87602),
    (44735 / 43801),
    (91415 / 87602),
    (46680 / 43801),
    (95305 / 87602)]
  zero := by decide +kernel
  increasing := by unfold StrictMono; decide +kernel

namespace Upper

def payout : ThresholdPayoff := contract

def hedge : TwoFixingHedge (Fin 13) (Fin 11) (Fin 11) where
  cash := (327994515578635578431 / 321122651400000000000)
  forward := 0
  first := ![
    (1 / 500000000000),
    (93665455357 / 1000000000000),
    (-40663603791 / 62500000000),
    (-24200495003 / 500000000000),
    (2016707917 / 250000000000),
    (-18812162099 / 40000000000),
    0,
    0,
    0,
    0,
    0]
  last := ![
    (50813984067 / 20000000000),
    (-2107702279077 / 500000000000),
    (2846938802331 / 1000000000000),
    (-985522500001 / 500000000000),
    (328507500001 / 1000000000000),
    0,
    (171496413829 / 1000000000000),
    (149403819323 / 500000000000),
    0,
    0,
    0]
  delta := ![
    (1067590416111 / 1000000000000),
    (1067590416111 / 1000000000000),
    (106759041611 / 100000000000),
    (510638210813 / 1000000000000),
    (18812162099 / 40000000000),
    (18812162099 / 40000000000),
    (18812162099 / 40000000000),
    0,
    0,
    0,
    0,
    0,
    0]

def cost : ℚ := (1089503834064991893283 / 1070408838000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : hedge.verify firstStrip lastStrip payout firstGrid.cell lastGrid.cell cost = true := by
  decide +kernel

def certified : TwoFixingHedge.Instance 12 13 (Fin 11) (Fin 11) :=
  ⟨firstGrid, lastGrid, firstStrip, lastStrip, payout, hedge, cost, accepted⟩

theorem witness_gap :
    0 ≤ cost - (AugustClose.Fixings03Memory.highLaw.price AugustClose.Fixings03Memory.contract) ∧ cost - (AugustClose.Fixings03Memory.highLaw.price AugustClose.Fixings03Memory.contract) ≤ (1 / 100000 : ℚ) := by
  rw [AugustClose.Fixings03Memory.high_price]
  decide +kernel

end Upper

namespace Lower

def payout : ThresholdPayoff := contract.scale (-1)

def hedge : TwoFixingHedge (Fin 13) (Fin 11) (Fin 11) where
  cash := (-227793380306842354319 / 200701657125000000000)
  forward := (10440502947 / 100000000000)
  first := ![
    0,
    0,
    0,
    (-1319651999999 / 1000000000000),
    (659825999999 / 500000000000),
    (10440502947 / 100000000000),
    0,
    0,
    0,
    0,
    0]
  last := ![
    0,
    (-1493215909091 / 500000000000),
    (398190909091 / 100000000000),
    (-34379991159 / 50000000000),
    (583194793709 / 1000000000000),
    0,
    0,
    0,
    0,
    0,
    (10440502947 / 100000000000)]
  delta := ![
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    (10440502947 / 100000000000),
    (10440502947 / 100000000000),
    (10440502947 / 100000000000),
    (10440502947 / 100000000000),
    (10440502947 / 100000000000),
    0]

def cost : ℚ := (-9485433881600091287083 / 9633679542000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : hedge.verify firstStrip lastStrip payout firstGrid.cell lastGrid.cell cost = true := by
  decide +kernel

def certified : TwoFixingHedge.Instance 12 13 (Fin 11) (Fin 11) :=
  ⟨firstGrid, lastGrid, firstStrip, lastStrip, payout, hedge, cost, accepted⟩

theorem witness_gap :
    0 ≤ cost - (-(AugustClose.Fixings03Memory.lowLaw.price AugustClose.Fixings03Memory.contract)) ∧ cost - (-(AugustClose.Fixings03Memory.lowLaw.price AugustClose.Fixings03Memory.contract)) ≤ (1 / 100000 : ℚ) := by
  rw [AugustClose.Fixings03Memory.low_price]
  decide +kernel

end Lower

end Case045

namespace Case046

private def firstFixing : Fixing := { AugustClose.fixing1 with forward := (6278900 / 1411), discount := (9877 / 10000) }

private def lastFixing : Fixing := { AugustClose.fixing2 with forward := (12541200 / 2809), discount := (19663 / 20000) }

def contract : ThresholdPayoff := thresholdContract .autocall firstFixing lastFixing

def firstStrip : FixingPutStrip (Fin 11) where
  strike := ![
    (55029 / 62789),
    (56440 / 62789),
    (57851 / 62789),
    (59262 / 62789),
    (60673 / 62789),
    (62084 / 62789),
    (63495 / 62789),
    (64906 / 62789),
    (66317 / 62789),
    (67728 / 62789),
    (69139 / 62789)]
  quote := ![
    ⟨some (60 / 11879), some (2250 / 439523)⟩,
    ⟨some (2910 / 439523), some (2970 / 439523)⟩,
    ⟨some (3890 / 439523), some (3980 / 439523)⟩,
    ⟨some (5290 / 439523), some (5360 / 439523)⟩,
    ⟨some (7230 / 439523), some (7320 / 439523)⟩,
    ⟨some (9980 / 439523), some (10110 / 439523)⟩,
    ⟨some (13840 / 439523), some (2010 / 62789)⟩,
    ⟨some (19380 / 439523), some (19650 / 439523)⟩,
    ⟨some (26120 / 439523), some (3920 / 62789)⟩,
    ⟨some (930 / 11879), some (36700 / 439523)⟩,
    ⟨some (44370 / 439523), some (1220 / 11879)⟩]

def lastStrip : FixingPutStrip (Fin 11) where
  strike := ![
    (36517 / 41804),
    (28090 / 31353),
    (115169 / 125412),
    (2809 / 2986),
    (120787 / 125412),
    (30899 / 31353),
    (42135 / 41804),
    (64607 / 62706),
    (132023 / 125412),
    (11236 / 10451),
    (19663 / 17916)]
  quote := ![
    ⟨some (235 / 31353), some (1675 / 219471)⟩,
    ⟨some (695 / 73157), some (705 / 73157)⟩,
    ⟨some (380 / 31353), some (2690 / 219471)⟩,
    ⟨some (3425 / 219471), some (3460 / 219471)⟩,
    ⟨some (635 / 31353), some (640 / 31353)⟩,
    ⟨some (830 / 31353), some (835 / 31353)⟩,
    ⟨some (7640 / 219471), some (1100 / 31353)⟩,
    ⟨some (3375 / 73157), some (3410 / 73157)⟩,
    ⟨some (13375 / 219471), some (13505 / 219471)⟩,
    ⟨some (5770 / 73157), some (5815 / 73157)⟩,
    ⟨some (7200 / 73157), some (21995 / 219471)⟩]

def firstGrid : RationalCutGrid 11 where
  cut := ![
    0,
    (55029 / 62789),
    (56440 / 62789),
    (57851 / 62789),
    (59262 / 62789),
    (60673 / 62789),
    (62084 / 62789),
    (63495 / 62789),
    (64906 / 62789),
    (66317 / 62789),
    (67728 / 62789),
    (69139 / 62789)]
  zero := by decide +kernel
  increasing := by unfold StrictMono; decide +kernel

def lastGrid : RationalCutGrid 12 where
  cut := ![
    0,
    (36517 / 41804),
    (92697 / 104510),
    (28090 / 31353),
    (115169 / 125412),
    (2809 / 2986),
    (120787 / 125412),
    (30899 / 31353),
    (42135 / 41804),
    (64607 / 62706),
    (132023 / 125412),
    (11236 / 10451),
    (19663 / 17916)]
  zero := by decide +kernel
  increasing := by unfold StrictMono; decide +kernel

namespace Upper

def payout : ThresholdPayoff := contract

def hedge : TwoFixingHedge (Fin 12) (Fin 11) (Fin 11) where
  cash := (8088743302606016381711 / 7874494068000000000000)
  forward := 0
  first := ![
    0,
    0,
    0,
    0,
    0,
    (-1749090274773 / 1000000000000),
    (166252364659 / 500000000000),
    0,
    0,
    0,
    0]
  last := ![
    (658413 / 50000),
    (-4958049409091 / 250000000000),
    (2833171090909 / 500000000000),
    0,
    0,
    0,
    (283317109091 / 200000000000),
    0,
    0,
    0,
    0]
  delta := ![
    (283317109091 / 200000000000),
    (283317109091 / 200000000000),
    (283317109091 / 200000000000),
    (283317109091 / 200000000000),
    (283317109091 / 200000000000),
    (283317109091 / 200000000000),
    0,
    0,
    0,
    0,
    0,
    0]

def cost : ℚ := (8105840860639846239071 / 7874494068000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : hedge.verify firstStrip lastStrip payout firstGrid.cell lastGrid.cell cost = true := by
  decide +kernel

def certified : TwoFixingHedge.Instance 11 12 (Fin 11) (Fin 11) :=
  ⟨firstGrid, lastGrid, firstStrip, lastStrip, payout, hedge, cost, accepted⟩

theorem witness_gap :
    0 ≤ cost - (AugustClose.Fixings12Autocall.highLaw.price AugustClose.Fixings12Autocall.contract) ∧ cost - (AugustClose.Fixings12Autocall.highLaw.price AugustClose.Fixings12Autocall.contract) ≤ (1 / 100000 : ℚ) := by
  rw [AugustClose.Fixings12Autocall.high_price]
  decide +kernel

end Upper

namespace Lower

def payout : ThresholdPayoff := contract.scale (-1)

def hedge : TwoFixingHedge (Fin 12) (Fin 11) (Fin 11) where
  cash := (-128401 / 125000)
  forward := 0
  first := ![
    0,
    0,
    0,
    0,
    (769710370659 / 500000000000),
    (-769710370659 / 500000000000),
    0,
    0,
    0,
    0,
    0]
  last := ![
    0,
    (-1626080590909 / 250000000000),
    (3750958909091 / 500000000000),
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

def cost : ℚ := (-3537782827824998983 / 3515399137500000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : hedge.verify firstStrip lastStrip payout firstGrid.cell lastGrid.cell cost = true := by
  decide +kernel

def certified : TwoFixingHedge.Instance 11 12 (Fin 11) (Fin 11) :=
  ⟨firstGrid, lastGrid, firstStrip, lastStrip, payout, hedge, cost, accepted⟩

theorem witness_gap :
    0 ≤ cost - (-(AugustClose.Fixings12Autocall.lowLaw.price AugustClose.Fixings12Autocall.contract)) ∧ cost - (-(AugustClose.Fixings12Autocall.lowLaw.price AugustClose.Fixings12Autocall.contract)) ≤ (1 / 100000 : ℚ) := by
  rw [AugustClose.Fixings12Autocall.low_price]
  decide +kernel

end Lower

end Case046

namespace Case047

private def firstFixing : Fixing := { AugustClose.fixing1 with forward := (6278900 / 1411), discount := (9877 / 10000) }

private def lastFixing : Fixing := { AugustClose.fixing2 with forward := (12541200 / 2809), discount := (19663 / 20000) }

def contract : ThresholdPayoff := thresholdContract .memory firstFixing lastFixing

def firstStrip : FixingPutStrip (Fin 11) where
  strike := ![
    (55029 / 62789),
    (56440 / 62789),
    (57851 / 62789),
    (59262 / 62789),
    (60673 / 62789),
    (62084 / 62789),
    (63495 / 62789),
    (64906 / 62789),
    (66317 / 62789),
    (67728 / 62789),
    (69139 / 62789)]
  quote := ![
    ⟨some (60 / 11879), some (2250 / 439523)⟩,
    ⟨some (2910 / 439523), some (2970 / 439523)⟩,
    ⟨some (3890 / 439523), some (3980 / 439523)⟩,
    ⟨some (5290 / 439523), some (5360 / 439523)⟩,
    ⟨some (7230 / 439523), some (7320 / 439523)⟩,
    ⟨some (9980 / 439523), some (10110 / 439523)⟩,
    ⟨some (13840 / 439523), some (2010 / 62789)⟩,
    ⟨some (19380 / 439523), some (19650 / 439523)⟩,
    ⟨some (26120 / 439523), some (3920 / 62789)⟩,
    ⟨some (930 / 11879), some (36700 / 439523)⟩,
    ⟨some (44370 / 439523), some (1220 / 11879)⟩]

def lastStrip : FixingPutStrip (Fin 11) where
  strike := ![
    (36517 / 41804),
    (28090 / 31353),
    (115169 / 125412),
    (2809 / 2986),
    (120787 / 125412),
    (30899 / 31353),
    (42135 / 41804),
    (64607 / 62706),
    (132023 / 125412),
    (11236 / 10451),
    (19663 / 17916)]
  quote := ![
    ⟨some (235 / 31353), some (1675 / 219471)⟩,
    ⟨some (695 / 73157), some (705 / 73157)⟩,
    ⟨some (380 / 31353), some (2690 / 219471)⟩,
    ⟨some (3425 / 219471), some (3460 / 219471)⟩,
    ⟨some (635 / 31353), some (640 / 31353)⟩,
    ⟨some (830 / 31353), some (835 / 31353)⟩,
    ⟨some (7640 / 219471), some (1100 / 31353)⟩,
    ⟨some (3375 / 73157), some (3410 / 73157)⟩,
    ⟨some (13375 / 219471), some (13505 / 219471)⟩,
    ⟨some (5770 / 73157), some (5815 / 73157)⟩,
    ⟨some (7200 / 73157), some (21995 / 219471)⟩]

def firstGrid : RationalCutGrid 12 where
  cut := ![
    0,
    (55029 / 62789),
    (56440 / 62789),
    (57851 / 62789),
    (294899 / 313945),
    (59262 / 62789),
    (60673 / 62789),
    (62084 / 62789),
    (63495 / 62789),
    (64906 / 62789),
    (66317 / 62789),
    (67728 / 62789),
    (69139 / 62789)]
  zero := by decide +kernel
  increasing := by unfold StrictMono; decide +kernel

def lastGrid : RationalCutGrid 13 where
  cut := ![
    0,
    (36517 / 41804),
    (92697 / 104510),
    (28090 / 31353),
    (115169 / 125412),
    (587081 / 627060),
    (2809 / 2986),
    (120787 / 125412),
    (30899 / 31353),
    (42135 / 41804),
    (64607 / 62706),
    (132023 / 125412),
    (11236 / 10451),
    (19663 / 17916)]
  zero := by decide +kernel
  increasing := by unfold StrictMono; decide +kernel

namespace Upper

def payout : ThresholdPayoff := contract

def hedge : TwoFixingHedge (Fin 13) (Fin 11) (Fin 11) where
  cash := (190737307730774365083 / 187487954000000000000)
  forward := 0
  first := ![
    0,
    0,
    0,
    (-10609667127 / 15625000000),
    (3536555709 / 31250000000),
    (-1257175765777 / 1000000000000),
    (262960111667 / 1000000000000),
    0,
    0,
    0,
    0]
  last := ![
    (73157 / 10000),
    (-10846425157547 / 1000000000000),
    (4834959104481 / 1000000000000),
    (-1077567488039 / 500000000000),
    (419154488039 / 1000000000000),
    0,
    (994215654111 / 1000000000000),
    0,
    0,
    0,
    0]
  delta := ![
    (1560064567551 / 1000000000000),
    (1560064567551 / 1000000000000),
    (1560064567551 / 1000000000000),
    (1560064567551 / 1000000000000),
    (994215654111 / 1000000000000),
    (994215654111 / 1000000000000),
    (99421565411 / 100000000000),
    0,
    0,
    0,
    0,
    0,
    0]

def cost : ℚ := (27912738984166689621191 / 27560729238000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : hedge.verify firstStrip lastStrip payout firstGrid.cell lastGrid.cell cost = true := by
  decide +kernel

def certified : TwoFixingHedge.Instance 12 13 (Fin 11) (Fin 11) :=
  ⟨firstGrid, lastGrid, firstStrip, lastStrip, payout, hedge, cost, accepted⟩

theorem witness_gap :
    0 ≤ cost - (AugustClose.Fixings12Memory.highLaw.price AugustClose.Fixings12Memory.contract) ∧ cost - (AugustClose.Fixings12Memory.highLaw.price AugustClose.Fixings12Memory.contract) ≤ (1 / 100000 : ℚ) := by
  rw [AugustClose.Fixings12Memory.high_price]
  decide +kernel

end Upper

namespace Lower

def payout : ThresholdPayoff := contract.scale (-1)

def hedge : TwoFixingHedge (Fin 13) (Fin 11) (Fin 11) where
  cash := (-31938598079499739 / 31394500000000000)
  forward := 0
  first := ![
    0,
    0,
    0,
    (-1318569 / 1000000),
    (1214295205351 / 500000000000),
    (-555010705351 / 500000000000),
    0,
    0,
    0,
    0,
    0]
  last := ![
    0,
    (-748196590909 / 250000000000),
    (1995190909091 / 500000000000),
    (-658413 / 500000),
    (658413 / 500000),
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

def cost : ℚ := (-139371738351937768141 / 140615965500000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : hedge.verify firstStrip lastStrip payout firstGrid.cell lastGrid.cell cost = true := by
  decide +kernel

def certified : TwoFixingHedge.Instance 12 13 (Fin 11) (Fin 11) :=
  ⟨firstGrid, lastGrid, firstStrip, lastStrip, payout, hedge, cost, accepted⟩

theorem witness_gap :
    0 ≤ cost - (-(AugustClose.Fixings12Memory.lowLaw.price AugustClose.Fixings12Memory.contract)) ∧ cost - (-(AugustClose.Fixings12Memory.lowLaw.price AugustClose.Fixings12Memory.contract)) ≤ (1 / 100000 : ℚ) := by
  rw [AugustClose.Fixings12Memory.low_price]
  decide +kernel

end Lower

end Case047

namespace Case048

private def firstFixing : Fixing := { AugustClose.fixing1 with forward := (6278900 / 1411), discount := (9877 / 10000) }

private def lastFixing : Fixing := { AugustClose.fixing3 with forward := (1752040 / 389), discount := (389 / 400) }

def contract : ThresholdPayoff := thresholdContract .autocall firstFixing lastFixing

def firstStrip : FixingPutStrip (Fin 11) where
  strike := ![
    (55029 / 62789),
    (56440 / 62789),
    (57851 / 62789),
    (59262 / 62789),
    (60673 / 62789),
    (62084 / 62789),
    (63495 / 62789),
    (64906 / 62789),
    (66317 / 62789),
    (67728 / 62789),
    (69139 / 62789)]
  quote := ![
    ⟨some (60 / 11879), some (2250 / 439523)⟩,
    ⟨some (2910 / 439523), some (2970 / 439523)⟩,
    ⟨some (3890 / 439523), some (3980 / 439523)⟩,
    ⟨some (5290 / 439523), some (5360 / 439523)⟩,
    ⟨some (7230 / 439523), some (7320 / 439523)⟩,
    ⟨some (9980 / 439523), some (10110 / 439523)⟩,
    ⟨some (13840 / 439523), some (2010 / 62789)⟩,
    ⟨some (19380 / 439523), some (19650 / 439523)⟩,
    ⟨some (26120 / 439523), some (3920 / 62789)⟩,
    ⟨some (930 / 11879), some (36700 / 439523)⟩,
    ⟨some (44370 / 439523), some (1220 / 11879)⟩]

def lastStrip : FixingPutStrip (Fin 11) where
  strike := ![
    (75855 / 87602),
    (38900 / 43801),
    (79745 / 87602),
    (40845 / 43801),
    (83635 / 87602),
    (42790 / 43801),
    (87525 / 87602),
    (44735 / 43801),
    (91415 / 87602),
    (46680 / 43801),
    (95305 / 87602)]
  quote := ![
    ⟨some (537 / 43801), some (543 / 43801)⟩,
    ⟨some (649 / 43801), some (655 / 43801)⟩,
    ⟨some (787 / 43801), some (794 / 43801)⟩,
    ⟨some (958 / 43801), some (966 / 43801)⟩,
    ⟨some (1172 / 43801), some (1180 / 43801)⟩,
    ⟨some (1440 / 43801), some (1447 / 43801)⟩,
    ⟨some (1774 / 43801), some (1783 / 43801)⟩,
    ⟨some (2194 / 43801), some (2207 / 43801)⟩,
    ⟨some (2712 / 43801), some (2749 / 43801)⟩,
    ⟨some (3345 / 43801), some (3413 / 43801)⟩,
    ⟨some (4097 / 43801), some (4175 / 43801)⟩]

def firstGrid : RationalCutGrid 11 where
  cut := ![
    0,
    (55029 / 62789),
    (56440 / 62789),
    (57851 / 62789),
    (59262 / 62789),
    (60673 / 62789),
    (62084 / 62789),
    (63495 / 62789),
    (64906 / 62789),
    (66317 / 62789),
    (67728 / 62789),
    (69139 / 62789)]
  zero := by decide +kernel
  increasing := by unfold StrictMono; decide +kernel

def lastGrid : RationalCutGrid 12 where
  cut := ![
    0,
    (75855 / 87602),
    (38511 / 43801),
    (38900 / 43801),
    (79745 / 87602),
    (40845 / 43801),
    (83635 / 87602),
    (42790 / 43801),
    (87525 / 87602),
    (44735 / 43801),
    (91415 / 87602),
    (46680 / 43801),
    (95305 / 87602)]
  zero := by decide +kernel
  increasing := by unfold StrictMono; decide +kernel

namespace Upper

def payout : ThresholdPayoff := contract

def hedge : TwoFixingHedge (Fin 12) (Fin 11) (Fin 11) where
  cash := (1130019600668052500451 / 1100088395600000000000)
  forward := 0
  first := ![
    0,
    0,
    0,
    0,
    0,
    (-207774509091 / 200000000000),
    0,
    0,
    0,
    0,
    0]
  last := ![
    (2569053 / 250000),
    (-3960279590909 / 250000000000),
    (2263016909091 / 500000000000),
    0,
    0,
    0,
    (483057090909 / 1000000000000),
    (111163090909 / 200000000000),
    0,
    0,
    0]
  delta := ![
    (207774509091 / 200000000000),
    (207774509091 / 200000000000),
    (207774509091 / 200000000000),
    (207774509091 / 200000000000),
    (207774509091 / 200000000000),
    (207774509091 / 200000000000),
    0,
    0,
    0,
    0,
    0,
    0]

def cost : ℚ := (39504551825723230150061 / 38503093846000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : hedge.verify firstStrip lastStrip payout firstGrid.cell lastGrid.cell cost = true := by
  decide +kernel

def certified : TwoFixingHedge.Instance 11 12 (Fin 11) (Fin 11) :=
  ⟨firstGrid, lastGrid, firstStrip, lastStrip, payout, hedge, cost, accepted⟩

theorem witness_gap :
    0 ≤ cost - (AugustClose.Fixings13Autocall.highLaw.price AugustClose.Fixings13Autocall.contract) ∧ cost - (AugustClose.Fixings13Autocall.highLaw.price AugustClose.Fixings13Autocall.contract) ≤ (1 / 100000 : ℚ) := by
  rw [AugustClose.Fixings13Autocall.high_price]
  decide +kernel

end Upper

namespace Lower

def payout : ThresholdPayoff := contract.scale (-1)

def hedge : TwoFixingHedge (Fin 12) (Fin 11) (Fin 11) where
  cash := (-5650098003336075285623 / 5500441978000000000000)
  forward := 0
  first := ![
    0,
    0,
    0,
    0,
    (1027585817151 / 1000000000000),
    (-1027585817151 / 1000000000000),
    0,
    0,
    0,
    0,
    0]
  last := ![
    0,
    (-3245255909091 / 500000000000),
    (7485989090909 / 1000000000000),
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

def cost : ℚ := (-5466862588788706327399 / 5500441978000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : hedge.verify firstStrip lastStrip payout firstGrid.cell lastGrid.cell cost = true := by
  decide +kernel

def certified : TwoFixingHedge.Instance 11 12 (Fin 11) (Fin 11) :=
  ⟨firstGrid, lastGrid, firstStrip, lastStrip, payout, hedge, cost, accepted⟩

theorem witness_gap :
    0 ≤ cost - (-(AugustClose.Fixings13Autocall.lowLaw.price AugustClose.Fixings13Autocall.contract)) ∧ cost - (-(AugustClose.Fixings13Autocall.lowLaw.price AugustClose.Fixings13Autocall.contract)) ≤ (1 / 100000 : ℚ) := by
  rw [AugustClose.Fixings13Autocall.low_price]
  decide +kernel

end Lower

end Case048

namespace Case049

private def firstFixing : Fixing := { AugustClose.fixing1 with forward := (6278900 / 1411), discount := (9877 / 10000) }

private def lastFixing : Fixing := { AugustClose.fixing3 with forward := (1752040 / 389), discount := (389 / 400) }

def contract : ThresholdPayoff := thresholdContract .memory firstFixing lastFixing

def firstStrip : FixingPutStrip (Fin 11) where
  strike := ![
    (55029 / 62789),
    (56440 / 62789),
    (57851 / 62789),
    (59262 / 62789),
    (60673 / 62789),
    (62084 / 62789),
    (63495 / 62789),
    (64906 / 62789),
    (66317 / 62789),
    (67728 / 62789),
    (69139 / 62789)]
  quote := ![
    ⟨some (60 / 11879), some (2250 / 439523)⟩,
    ⟨some (2910 / 439523), some (2970 / 439523)⟩,
    ⟨some (3890 / 439523), some (3980 / 439523)⟩,
    ⟨some (5290 / 439523), some (5360 / 439523)⟩,
    ⟨some (7230 / 439523), some (7320 / 439523)⟩,
    ⟨some (9980 / 439523), some (10110 / 439523)⟩,
    ⟨some (13840 / 439523), some (2010 / 62789)⟩,
    ⟨some (19380 / 439523), some (19650 / 439523)⟩,
    ⟨some (26120 / 439523), some (3920 / 62789)⟩,
    ⟨some (930 / 11879), some (36700 / 439523)⟩,
    ⟨some (44370 / 439523), some (1220 / 11879)⟩]

def lastStrip : FixingPutStrip (Fin 11) where
  strike := ![
    (75855 / 87602),
    (38900 / 43801),
    (79745 / 87602),
    (40845 / 43801),
    (83635 / 87602),
    (42790 / 43801),
    (87525 / 87602),
    (44735 / 43801),
    (91415 / 87602),
    (46680 / 43801),
    (95305 / 87602)]
  quote := ![
    ⟨some (537 / 43801), some (543 / 43801)⟩,
    ⟨some (649 / 43801), some (655 / 43801)⟩,
    ⟨some (787 / 43801), some (794 / 43801)⟩,
    ⟨some (958 / 43801), some (966 / 43801)⟩,
    ⟨some (1172 / 43801), some (1180 / 43801)⟩,
    ⟨some (1440 / 43801), some (1447 / 43801)⟩,
    ⟨some (1774 / 43801), some (1783 / 43801)⟩,
    ⟨some (2194 / 43801), some (2207 / 43801)⟩,
    ⟨some (2712 / 43801), some (2749 / 43801)⟩,
    ⟨some (3345 / 43801), some (3413 / 43801)⟩,
    ⟨some (4097 / 43801), some (4175 / 43801)⟩]

def firstGrid : RationalCutGrid 12 where
  cut := ![
    0,
    (55029 / 62789),
    (56440 / 62789),
    (57851 / 62789),
    (294899 / 313945),
    (59262 / 62789),
    (60673 / 62789),
    (62084 / 62789),
    (63495 / 62789),
    (64906 / 62789),
    (66317 / 62789),
    (67728 / 62789),
    (69139 / 62789)]
  zero := by decide +kernel
  increasing := by unfold StrictMono; decide +kernel

def lastGrid : RationalCutGrid 13 where
  cut := ![
    0,
    (75855 / 87602),
    (38511 / 43801),
    (38900 / 43801),
    (79745 / 87602),
    (81301 / 87602),
    (40845 / 43801),
    (83635 / 87602),
    (42790 / 43801),
    (87525 / 87602),
    (44735 / 43801),
    (91415 / 87602),
    (46680 / 43801),
    (95305 / 87602)]
  zero := by decide +kernel
  increasing := by unfold StrictMono; decide +kernel

namespace Upper

def payout : ThresholdPayoff := contract

def hedge : TwoFixingHedge (Fin 13) (Fin 11) (Fin 11) where
  cash := (5595770137921334550293 / 5500441978000000000000)
  forward := 0
  first := ![
    0,
    0,
    (356050073113 / 1000000000000),
    (-891035381853 / 1000000000000),
    (5940235879 / 40000000000),
    (-327627153747 / 500000000000),
    0,
    0,
    0,
    0,
    0]
  last := ![
    (2123620597789 / 500000000000),
    (-6863493704301 / 1000000000000),
    (1045813704719 / 250000000000),
    (-1565241617647 / 500000000000),
    (908226617647 / 1000000000000),
    0,
    (41406606327 / 125000000000),
    (162000728439 / 500000000000),
    0,
    0,
    0]
  delta := ![
    (1041733719259 / 1000000000000),
    (1041733719259 / 1000000000000),
    (1041733719259 / 1000000000000),
    (1041733719259 / 1000000000000),
    (327627153747 / 500000000000),
    (327627153747 / 500000000000),
    (327627153747 / 500000000000),
    0,
    0,
    0,
    0,
    0,
    0]

def cost : ℚ := (38888984441883884116377 / 38503093846000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : hedge.verify firstStrip lastStrip payout firstGrid.cell lastGrid.cell cost = true := by
  decide +kernel

def certified : TwoFixingHedge.Instance 12 13 (Fin 11) (Fin 11) :=
  ⟨firstGrid, lastGrid, firstStrip, lastStrip, payout, hedge, cost, accepted⟩

theorem witness_gap :
    0 ≤ cost - (AugustClose.Fixings13Memory.highLaw.price AugustClose.Fixings13Memory.contract) ∧ cost - (AugustClose.Fixings13Memory.highLaw.price AugustClose.Fixings13Memory.contract) ≤ (1 / 100000 : ℚ) := by
  rw [AugustClose.Fixings13Memory.high_price]
  decide +kernel

end Upper

namespace Lower

def payout : ThresholdPayoff := contract.scale (-1)

def hedge : TwoFixingHedge (Fin 13) (Fin 11) (Fin 11) where
  cash := (-169819424800708666651 / 148660594000000000000)
  forward := (224405851 / 1953125000)
  first := ![
    0,
    0,
    0,
    (-1318569 / 1000000),
    (22397887433 / 15625000000),
    0,
    0,
    0,
    0,
    0,
    0]
  last := ![
    0,
    (-1493215909091 / 500000000000),
    (3981909090909 / 1000000000000),
    (-312327612863 / 500000000000),
    (254879715007 / 500000000000),
    0,
    0,
    0,
    0,
    0,
    (224405851 / 1953125000)]
  delta := ![
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    (224405851 / 1953125000),
    (224405851 / 1953125000),
    (224405851 / 1953125000),
    (224405851 / 1953125000),
    (224405851 / 1953125000),
    0]

def cost : ℚ := (-1020307410580436221501 / 1040624158000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : hedge.verify firstStrip lastStrip payout firstGrid.cell lastGrid.cell cost = true := by
  decide +kernel

def certified : TwoFixingHedge.Instance 12 13 (Fin 11) (Fin 11) :=
  ⟨firstGrid, lastGrid, firstStrip, lastStrip, payout, hedge, cost, accepted⟩

theorem witness_gap :
    0 ≤ cost - (-(AugustClose.Fixings13Memory.lowLaw.price AugustClose.Fixings13Memory.contract)) ∧ cost - (-(AugustClose.Fixings13Memory.lowLaw.price AugustClose.Fixings13Memory.contract)) ≤ (1 / 100000 : ℚ) := by
  rw [AugustClose.Fixings13Memory.low_price]
  decide +kernel

end Lower

end Case049

namespace Case050

private def firstFixing : Fixing := { AugustClose.fixing2 with forward := (12541200 / 2809), discount := (19663 / 20000) }

private def lastFixing : Fixing := { AugustClose.fixing3 with forward := (1752040 / 389), discount := (389 / 400) }

def contract : ThresholdPayoff := thresholdContract .autocall firstFixing lastFixing

def firstStrip : FixingPutStrip (Fin 11) where
  strike := ![
    (36517 / 41804),
    (28090 / 31353),
    (115169 / 125412),
    (2809 / 2986),
    (120787 / 125412),
    (30899 / 31353),
    (42135 / 41804),
    (64607 / 62706),
    (132023 / 125412),
    (11236 / 10451),
    (19663 / 17916)]
  quote := ![
    ⟨some (235 / 31353), some (1675 / 219471)⟩,
    ⟨some (695 / 73157), some (705 / 73157)⟩,
    ⟨some (380 / 31353), some (2690 / 219471)⟩,
    ⟨some (3425 / 219471), some (3460 / 219471)⟩,
    ⟨some (635 / 31353), some (640 / 31353)⟩,
    ⟨some (830 / 31353), some (835 / 31353)⟩,
    ⟨some (7640 / 219471), some (1100 / 31353)⟩,
    ⟨some (3375 / 73157), some (3410 / 73157)⟩,
    ⟨some (13375 / 219471), some (13505 / 219471)⟩,
    ⟨some (5770 / 73157), some (5815 / 73157)⟩,
    ⟨some (7200 / 73157), some (21995 / 219471)⟩]

def lastStrip : FixingPutStrip (Fin 11) where
  strike := ![
    (75855 / 87602),
    (38900 / 43801),
    (79745 / 87602),
    (40845 / 43801),
    (83635 / 87602),
    (42790 / 43801),
    (87525 / 87602),
    (44735 / 43801),
    (91415 / 87602),
    (46680 / 43801),
    (95305 / 87602)]
  quote := ![
    ⟨some (537 / 43801), some (543 / 43801)⟩,
    ⟨some (649 / 43801), some (655 / 43801)⟩,
    ⟨some (787 / 43801), some (794 / 43801)⟩,
    ⟨some (958 / 43801), some (966 / 43801)⟩,
    ⟨some (1172 / 43801), some (1180 / 43801)⟩,
    ⟨some (1440 / 43801), some (1447 / 43801)⟩,
    ⟨some (1774 / 43801), some (1783 / 43801)⟩,
    ⟨some (2194 / 43801), some (2207 / 43801)⟩,
    ⟨some (2712 / 43801), some (2749 / 43801)⟩,
    ⟨some (3345 / 43801), some (3413 / 43801)⟩,
    ⟨some (4097 / 43801), some (4175 / 43801)⟩]

def firstGrid : RationalCutGrid 11 where
  cut := ![
    0,
    (36517 / 41804),
    (28090 / 31353),
    (115169 / 125412),
    (2809 / 2986),
    (120787 / 125412),
    (30899 / 31353),
    (42135 / 41804),
    (64607 / 62706),
    (132023 / 125412),
    (11236 / 10451),
    (19663 / 17916)]
  zero := by decide +kernel
  increasing := by unfold StrictMono; decide +kernel

def lastGrid : RationalCutGrid 12 where
  cut := ![
    0,
    (75855 / 87602),
    (38511 / 43801),
    (38900 / 43801),
    (79745 / 87602),
    (40845 / 43801),
    (83635 / 87602),
    (42790 / 43801),
    (87525 / 87602),
    (44735 / 43801),
    (91415 / 87602),
    (46680 / 43801),
    (95305 / 87602)]
  zero := by decide +kernel
  increasing := by unfold StrictMono; decide +kernel

namespace Upper

def payout : ThresholdPayoff := contract

def hedge : TwoFixingHedge (Fin 12) (Fin 11) (Fin 11) where
  cash := (255619 / 250000)
  forward := 0
  first := ![
    0,
    0,
    0,
    0,
    0,
    (-1037499272727 / 1000000000000),
    0,
    0,
    0,
    0,
    0]
  last := ![
    (161982 / 15625),
    (-7983043090909 / 500000000000),
    (4561738909091 / 1000000000000),
    0,
    0,
    0,
    (83977309091 / 200000000000),
    (617612727273 / 1000000000000),
    0,
    0,
    0]
  delta := ![
    (1037499272727 / 1000000000000),
    (1037499272727 / 1000000000000),
    (1037499272727 / 1000000000000),
    (1037499272727 / 1000000000000),
    (1037499272727 / 1000000000000),
    (1037499272727 / 1000000000000),
    0,
    0,
    0,
    0,
    0,
    0]

def cost : ℚ := (232970635745673481139 / 228882125500000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : hedge.verify firstStrip lastStrip payout firstGrid.cell lastGrid.cell cost = true := by
  decide +kernel

def certified : TwoFixingHedge.Instance 11 12 (Fin 11) (Fin 11) :=
  ⟨firstGrid, lastGrid, firstStrip, lastStrip, payout, hedge, cost, accepted⟩

theorem witness_gap :
    0 ≤ cost - (AugustClose.Fixings23Autocall.highLaw.price AugustClose.Fixings23Autocall.contract) ∧ cost - (AugustClose.Fixings23Autocall.highLaw.price AugustClose.Fixings23Autocall.contract) ≤ (1 / 100000 : ℚ) := by
  rw [AugustClose.Fixings23Autocall.high_price]
  decide +kernel

end Upper

namespace Lower

def payout : ThresholdPayoff := contract.scale (-1)

def hedge : TwoFixingHedge (Fin 12) (Fin 11) (Fin 11) where
  cash := (-2808317761832177143181 / 2746585506000000000000)
  forward := 0
  first := ![
    0,
    0,
    0,
    0,
    (77640252047 / 62500000000),
    (-77640252047 / 62500000000),
    0,
    0,
    0,
    0,
    0]
  last := ![
    0,
    (-3245255909091 / 500000000000),
    (7485989090909 / 1000000000000),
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

def cost : ℚ := (-906805541574012237191 / 915528502000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : hedge.verify firstStrip lastStrip payout firstGrid.cell lastGrid.cell cost = true := by
  decide +kernel

def certified : TwoFixingHedge.Instance 11 12 (Fin 11) (Fin 11) :=
  ⟨firstGrid, lastGrid, firstStrip, lastStrip, payout, hedge, cost, accepted⟩

theorem witness_gap :
    0 ≤ cost - (-(AugustClose.Fixings23Autocall.lowLaw.price AugustClose.Fixings23Autocall.contract)) ∧ cost - (-(AugustClose.Fixings23Autocall.lowLaw.price AugustClose.Fixings23Autocall.contract)) ≤ (1 / 100000 : ℚ) := by
  rw [AugustClose.Fixings23Autocall.low_price]
  decide +kernel

end Lower

end Case050

namespace Case051

private def firstFixing : Fixing := { AugustClose.fixing2 with forward := (12541200 / 2809), discount := (19663 / 20000) }

private def lastFixing : Fixing := { AugustClose.fixing3 with forward := (1752040 / 389), discount := (389 / 400) }

def contract : ThresholdPayoff := thresholdContract .memory firstFixing lastFixing

def firstStrip : FixingPutStrip (Fin 11) where
  strike := ![
    (36517 / 41804),
    (28090 / 31353),
    (115169 / 125412),
    (2809 / 2986),
    (120787 / 125412),
    (30899 / 31353),
    (42135 / 41804),
    (64607 / 62706),
    (132023 / 125412),
    (11236 / 10451),
    (19663 / 17916)]
  quote := ![
    ⟨some (235 / 31353), some (1675 / 219471)⟩,
    ⟨some (695 / 73157), some (705 / 73157)⟩,
    ⟨some (380 / 31353), some (2690 / 219471)⟩,
    ⟨some (3425 / 219471), some (3460 / 219471)⟩,
    ⟨some (635 / 31353), some (640 / 31353)⟩,
    ⟨some (830 / 31353), some (835 / 31353)⟩,
    ⟨some (7640 / 219471), some (1100 / 31353)⟩,
    ⟨some (3375 / 73157), some (3410 / 73157)⟩,
    ⟨some (13375 / 219471), some (13505 / 219471)⟩,
    ⟨some (5770 / 73157), some (5815 / 73157)⟩,
    ⟨some (7200 / 73157), some (21995 / 219471)⟩]

def lastStrip : FixingPutStrip (Fin 11) where
  strike := ![
    (75855 / 87602),
    (38900 / 43801),
    (79745 / 87602),
    (40845 / 43801),
    (83635 / 87602),
    (42790 / 43801),
    (87525 / 87602),
    (44735 / 43801),
    (91415 / 87602),
    (46680 / 43801),
    (95305 / 87602)]
  quote := ![
    ⟨some (537 / 43801), some (543 / 43801)⟩,
    ⟨some (649 / 43801), some (655 / 43801)⟩,
    ⟨some (787 / 43801), some (794 / 43801)⟩,
    ⟨some (958 / 43801), some (966 / 43801)⟩,
    ⟨some (1172 / 43801), some (1180 / 43801)⟩,
    ⟨some (1440 / 43801), some (1447 / 43801)⟩,
    ⟨some (1774 / 43801), some (1783 / 43801)⟩,
    ⟨some (2194 / 43801), some (2207 / 43801)⟩,
    ⟨some (2712 / 43801), some (2749 / 43801)⟩,
    ⟨some (3345 / 43801), some (3413 / 43801)⟩,
    ⟨some (4097 / 43801), some (4175 / 43801)⟩]

def firstGrid : RationalCutGrid 12 where
  cut := ![
    0,
    (36517 / 41804),
    (28090 / 31353),
    (115169 / 125412),
    (587081 / 627060),
    (2809 / 2986),
    (120787 / 125412),
    (30899 / 31353),
    (42135 / 41804),
    (64607 / 62706),
    (132023 / 125412),
    (11236 / 10451),
    (19663 / 17916)]
  zero := by decide +kernel
  increasing := by unfold StrictMono; decide +kernel

def lastGrid : RationalCutGrid 13 where
  cut := ![
    0,
    (75855 / 87602),
    (38511 / 43801),
    (38900 / 43801),
    (79745 / 87602),
    (81301 / 87602),
    (40845 / 43801),
    (83635 / 87602),
    (42790 / 43801),
    (87525 / 87602),
    (44735 / 43801),
    (91415 / 87602),
    (46680 / 43801),
    (95305 / 87602)]
  zero := by decide +kernel
  increasing := by unfold StrictMono; decide +kernel

namespace Upper

def payout : ThresholdPayoff := contract

def hedge : TwoFixingHedge (Fin 13) (Fin 11) (Fin 11) where
  cash := (5562629412866047477097 / 5493171012000000000000)
  forward := 0
  first := ![
    0,
    0,
    (416245454421 / 1000000000000),
    (-15051091241 / 15625000000),
    (80272486619 / 500000000000),
    (-130559955567 / 200000000000),
    0,
    0,
    0,
    0,
    0]
  last := ![
    (4409240153151 / 1000000000000),
    (-3543427951689 / 500000000000),
    (4247072590041 / 1000000000000),
    (-1565241617647 / 500000000000),
    (908226617647 / 1000000000000),
    (-1 / 1000000000000),
    (174675589 / 800000000),
    (217227645793 / 500000000000),
    0,
    0,
    0]
  delta := ![
    (1039279189599 / 1000000000000),
    (1039279189599 / 1000000000000),
    (1039279189599 / 1000000000000),
    (1039279189599 / 1000000000000),
    (326399888917 / 500000000000),
    (326399888917 / 500000000000),
    (326399888917 / 500000000000),
    0,
    0,
    0,
    0,
    0,
    0]

def cost : ℚ := (38534144679831200051579 / 38452197084000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : hedge.verify firstStrip lastStrip payout firstGrid.cell lastGrid.cell cost = true := by
  decide +kernel

def certified : TwoFixingHedge.Instance 12 13 (Fin 11) (Fin 11) :=
  ⟨firstGrid, lastGrid, firstStrip, lastStrip, payout, hedge, cost, accepted⟩

theorem witness_gap :
    0 ≤ cost - (AugustClose.Fixings23Memory.highLaw.price AugustClose.Fixings23Memory.contract) ∧ cost - (AugustClose.Fixings23Memory.highLaw.price AugustClose.Fixings23Memory.contract) ≤ (1 / 100000 : ℚ) := by
  rw [AugustClose.Fixings23Memory.high_price]
  decide +kernel

end Upper

namespace Lower

def payout : ThresholdPayoff := contract.scale (-1)

def hedge : TwoFixingHedge (Fin 13) (Fin 11) (Fin 11) where
  cash := (-794661344693759262163 / 784738716000000000000)
  forward := 0
  first := ![
    0,
    0,
    (-1 / 1000000000000),
    (-658413 / 500000),
    (535975572623 / 250000000000),
    (-827076290491 / 1000000000000),
    0,
    0,
    0,
    (-1 / 1000000000000),
    0]
  last := ![
    0,
    (-1493215909091 / 500000000000),
    (3981909090909 / 1000000000000),
    (-262805999999 / 200000000000),
    (262805999999 / 200000000000),
    0,
    0,
    0,
    0,
    0,
    (1 / 1000000000000)]
  delta := ![
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    (1 / 1000000000000),
    (1 / 1000000000000),
    (1 / 1000000000000),
    (1 / 1000000000000),
    0,
    0]

def cost : ℚ := (-2503839898745494866297 / 2563479805600000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : hedge.verify firstStrip lastStrip payout firstGrid.cell lastGrid.cell cost = true := by
  decide +kernel

def certified : TwoFixingHedge.Instance 12 13 (Fin 11) (Fin 11) :=
  ⟨firstGrid, lastGrid, firstStrip, lastStrip, payout, hedge, cost, accepted⟩

theorem witness_gap :
    0 ≤ cost - (-(AugustClose.Fixings23Memory.lowLaw.price AugustClose.Fixings23Memory.contract)) ∧ cost - (-(AugustClose.Fixings23Memory.lowLaw.price AugustClose.Fixings23Memory.contract)) ≤ (1 / 100000 : ℚ) := by
  rw [AugustClose.Fixings23Memory.low_price]
  decide +kernel

end Lower

end Case051

namespace Case052

private def firstFixing : Fixing := { AugustClose.fixing0 with forward := (29325600 / 6611), discount := (19833 / 20000) }

private def lastFixing : Fixing := { AugustClose.fixing2 with forward := (12541200 / 2809), discount := (19663 / 20000) }

def contract : ThresholdPayoff := thresholdContract .autocall firstFixing lastFixing

def firstStrip : FixingPutStrip (Fin 21) where
  strike := ![
    (85943 / 97752),
    (522269 / 586512),
    (33055 / 36657),
    (59499 / 65168),
    (271051 / 293256),
    (548713 / 586512),
    (46277 / 48876),
    (561935 / 586512),
    (284273 / 293256),
    (191719 / 195504),
    (72721 / 73314),
    (588379 / 586512),
    (33055 / 32584),
    (601601 / 586512),
    (152053 / 146628),
    (204941 / 195504),
    (310717 / 293256),
    (628045 / 586512),
    (13222 / 12219),
    (641267 / 586512),
    (323939 / 293256)]
  quote := ![
    ⟨some (565 / 219942), some (290 / 109971)⟩,
    ⟨some (25 / 8146), some (115 / 36657)⟩,
    ⟨some (805 / 219942), some (275 / 73314)⟩,
    ⟨some (325 / 73314), some (995 / 219942)⟩,
    ⟨some (590 / 109971), some (1205 / 219942)⟩,
    ⟨some (80 / 12219), some (245 / 36657)⟩,
    ⟨some (1765 / 219942), some (1795 / 219942)⟩,
    ⟨some (1075 / 109971), some (365 / 36657)⟩,
    ⟨some (440 / 36657), some (1340 / 109971)⟩,
    ⟨some (3245 / 219942), some (1655 / 109971)⟩,
    ⟨some (2000 / 109971), some (75 / 4073)⟩,
    ⟨some (4925 / 219942), some (2510 / 109971)⟩,
    ⟨some (3050 / 109971), some (3100 / 109971)⟩,
    ⟨some (7555 / 219942), some (3830 / 109971)⟩,
    ⟨some (4580 / 109971), some (1585 / 36657)⟩,
    ⟨some (1855 / 36657), some (5750 / 109971)⟩,
    ⟨some (6635 / 109971), some (2285 / 36657)⟩,
    ⟨some (2600 / 36657), some (1775 / 24438)⟩,
    ⟨some (17975 / 219942), some (18365 / 219942)⟩,
    ⟨some (3400 / 36657), some (20795 / 219942)⟩,
    ⟨some (22835 / 219942), some (3880 / 36657)⟩]

def lastStrip : FixingPutStrip (Fin 21) where
  strike := ![
    (36517 / 41804),
    (221911 / 250824),
    (28090 / 31353),
    (75843 / 83608),
    (115169 / 125412),
    (233147 / 250824),
    (2809 / 2986),
    (238765 / 250824),
    (120787 / 125412),
    (81461 / 83608),
    (30899 / 31353),
    (250001 / 250824),
    (42135 / 41804),
    (36517 / 35832),
    (64607 / 62706),
    (87079 / 83608),
    (132023 / 125412),
    (266855 / 250824),
    (11236 / 10451),
    (272473 / 250824),
    (19663 / 17916)]
  quote := ![
    ⟨some (235 / 31353), some (1675 / 219471)⟩,
    ⟨some (1850 / 219471), some (1880 / 219471)⟩,
    ⟨some (695 / 73157), some (705 / 73157)⟩,
    ⟨some (785 / 73157), some (340 / 31353)⟩,
    ⟨some (380 / 31353), some (2690 / 219471)⟩,
    ⟨some (3020 / 219471), some (145 / 10451)⟩,
    ⟨some (3425 / 219471), some (3460 / 219471)⟩,
    ⟨some (1300 / 73157), some (3935 / 219471)⟩,
    ⟨some (635 / 31353), some (640 / 31353)⟩,
    ⟨some (725 / 31353), some (730 / 31353)⟩,
    ⟨some (830 / 31353), some (835 / 31353)⟩,
    ⟨some (2220 / 73157), some (6695 / 219471)⟩,
    ⟨some (7640 / 219471), some (1100 / 31353)⟩,
    ⟨some (8795 / 219471), some (1265 / 31353)⟩,
    ⟨some (3375 / 73157), some (3410 / 73157)⟩,
    ⟨some (3890 / 73157), some (11750 / 219471)⟩,
    ⟨some (13375 / 219471), some (13505 / 219471)⟩,
    ⟨some (15170 / 219471), some (15500 / 219471)⟩,
    ⟨some (5770 / 73157), some (5815 / 73157)⟩,
    ⟨some (6450 / 73157), some (19735 / 219471)⟩,
    ⟨some (7200 / 73157), some (21995 / 219471)⟩]

def firstGrid : RationalCutGrid 21 where
  cut := ![
    0,
    (85943 / 97752),
    (522269 / 586512),
    (33055 / 36657),
    (59499 / 65168),
    (271051 / 293256),
    (548713 / 586512),
    (46277 / 48876),
    (561935 / 586512),
    (284273 / 293256),
    (191719 / 195504),
    (72721 / 73314),
    (588379 / 586512),
    (33055 / 32584),
    (601601 / 586512),
    (152053 / 146628),
    (204941 / 195504),
    (310717 / 293256),
    (628045 / 586512),
    (13222 / 12219),
    (641267 / 586512),
    (323939 / 293256)]
  zero := by decide +kernel
  increasing := by unfold StrictMono; decide +kernel

def lastGrid : RationalCutGrid 22 where
  cut := ![
    0,
    (36517 / 41804),
    (221911 / 250824),
    (92697 / 104510),
    (28090 / 31353),
    (75843 / 83608),
    (115169 / 125412),
    (233147 / 250824),
    (2809 / 2986),
    (238765 / 250824),
    (120787 / 125412),
    (81461 / 83608),
    (30899 / 31353),
    (250001 / 250824),
    (42135 / 41804),
    (36517 / 35832),
    (64607 / 62706),
    (87079 / 83608),
    (132023 / 125412),
    (266855 / 250824),
    (11236 / 10451),
    (272473 / 250824),
    (19663 / 17916)]
  zero := by decide +kernel
  increasing := by unfold StrictMono; decide +kernel

namespace Upper

def payout : ThresholdPayoff := contract

def hedge : TwoFixingHedge (Fin 22) (Fin 21) (Fin 21) where
  cash := (1264318524309344409737 / 1225927382400000000000)
  forward := 0
  first := ![
    (-1 / 500000000000),
    (1 / 250000000000),
    0,
    0,
    (-1 / 500000000000),
    0,
    0,
    0,
    (1 / 1000000000000),
    0,
    (-246366276923 / 200000000000),
    (94973538461 / 500000000000),
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0]
  last := ![
    (1250261169231 / 100000000000),
    (-6772248000001 / 500000000000),
    0,
    0,
    0,
    0,
    0,
    0,
    (1 / 1000000000000),
    (-3 / 1000000000000),
    (1 / 1000000000000),
    0,
    (-1 / 1000000000000),
    (1041884307693 / 1000000000000),
    0,
    0,
    0,
    0,
    0,
    0,
    0]
  delta := ![
    (260471076923 / 250000000000),
    (1041884307693 / 1000000000000),
    (260471076923 / 250000000000),
    (260471076923 / 250000000000),
    (260471076923 / 250000000000),
    (260471076923 / 250000000000),
    (260471076923 / 250000000000),
    (260471076923 / 250000000000),
    (260471076923 / 250000000000),
    (260471076923 / 250000000000),
    (260471076923 / 250000000000),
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

def cost : ℚ := (1779001276952402993587 / 1716298335360000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : hedge.verify firstStrip lastStrip payout firstGrid.cell lastGrid.cell cost = true := by
  decide +kernel

def certified : TwoFixingHedge.Instance 21 22 (Fin 21) (Fin 21) :=
  ⟨firstGrid, lastGrid, firstStrip, lastStrip, payout, hedge, cost, accepted⟩

theorem reported_gap :
    0 ≤ cost - (96046001547 / 92660750000) ∧ cost - (96046001547 / 92660750000) ≤ (1 / 100000 : ℚ) := by
  decide +kernel

end Upper

namespace Lower

def payout : ThresholdPayoff := contract.scale (-1)

def hedge : TwoFixingHedge (Fin 22) (Fin 21) (Fin 21) where
  cash := (-604879209791997881 / 586512000000000000)
  forward := 0
  first := ![
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    (2704644506429 / 1000000000000),
    (-2704644506429 / 1000000000000),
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
  last := ![
    (1556248909091 / 1000000000000),
    (-1867498690909 / 200000000000),
    0,
    (219471 / 25000),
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

def cost : ℚ := (-43398010937768173480637 / 42907458384000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : hedge.verify firstStrip lastStrip payout firstGrid.cell lastGrid.cell cost = true := by
  decide +kernel

def certified : TwoFixingHedge.Instance 21 22 (Fin 21) (Fin 21) :=
  ⟨firstGrid, lastGrid, firstStrip, lastStrip, payout, hedge, cost, accepted⟩

theorem reported_gap :
    0 ≤ cost - (-273542307644203 / 270450300500000) ∧ cost - (-273542307644203 / 270450300500000) ≤ (1 / 100000 : ℚ) := by
  decide +kernel

end Lower

end Case052

namespace Case053

private def firstFixing : Fixing := { AugustClose.fixing0 with forward := (29325600 / 6611), discount := (19833 / 20000) }

private def lastFixing : Fixing := { AugustClose.fixing2 with forward := (12541200 / 2809), discount := (19663 / 20000) }

def contract : ThresholdPayoff := thresholdContract .autocall firstFixing lastFixing

def firstStrip : FixingPutStrip (Fin 6) where
  strike := ![
    (85943 / 97752),
    (271051 / 293256),
    (284273 / 293256),
    (33055 / 32584),
    (310717 / 293256),
    (323939 / 293256)]
  quote := ![
    ⟨some (565 / 219942), some (290 / 109971)⟩,
    ⟨some (590 / 109971), some (1205 / 219942)⟩,
    ⟨some (440 / 36657), some (1340 / 109971)⟩,
    ⟨some (3050 / 109971), some (3100 / 109971)⟩,
    ⟨some (6635 / 109971), some (2285 / 36657)⟩,
    ⟨some (22835 / 219942), some (3880 / 36657)⟩]

def lastStrip : FixingPutStrip (Fin 6) where
  strike := ![
    (36517 / 41804),
    (115169 / 125412),
    (120787 / 125412),
    (42135 / 41804),
    (132023 / 125412),
    (19663 / 17916)]
  quote := ![
    ⟨some (235 / 31353), some (1675 / 219471)⟩,
    ⟨some (380 / 31353), some (2690 / 219471)⟩,
    ⟨some (635 / 31353), some (640 / 31353)⟩,
    ⟨some (7640 / 219471), some (1100 / 31353)⟩,
    ⟨some (13375 / 219471), some (13505 / 219471)⟩,
    ⟨some (7200 / 73157), some (21995 / 219471)⟩]

def firstGrid : RationalCutGrid 7 where
  cut := ![
    0,
    (85943 / 97752),
    (271051 / 293256),
    (284273 / 293256),
    (72721 / 73314),
    (33055 / 32584),
    (310717 / 293256),
    (323939 / 293256)]
  zero := by decide +kernel
  increasing := by unfold StrictMono; decide +kernel

def lastGrid : RationalCutGrid 7 where
  cut := ![
    0,
    (36517 / 41804),
    (92697 / 104510),
    (115169 / 125412),
    (120787 / 125412),
    (42135 / 41804),
    (132023 / 125412),
    (19663 / 17916)]
  zero := by decide +kernel
  increasing := by unfold StrictMono; decide +kernel

namespace Upper

def payout : ThresholdPayoff := contract

def hedge : TwoFixingHedge (Fin 8) (Fin 6) (Fin 6) where
  cash := (302439604896390049 / 293256000000000000)
  forward := 0
  first := ![
    (-120769892957 / 100000000000),
    (676161126607 / 1000000000000),
    (-1014241689911 / 500000000000),
    (676161126607 / 500000000000),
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
    (239422909091 / 200000000000),
    0,
    0,
    0,
    0,
    0,
    0,
    0]

def cost : ℚ := (919965319127374567 / 879768000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : hedge.verify firstStrip lastStrip payout firstGrid.cell lastGrid.cell cost = true := by
  decide +kernel

def certified : TwoFixingHedge.Instance 7 7 (Fin 6) (Fin 6) :=
  ⟨firstGrid, lastGrid, firstStrip, lastStrip, payout, hedge, cost, accepted⟩

theorem reported_gap :
    0 ≤ cost - (280845916865779 / 268574560718750) ∧ cost - (280845916865779 / 268574560718750) ≤ (1 / 100000 : ℚ) := by
  decide +kernel

end Upper

namespace Lower

def payout : ThresholdPayoff := contract.scale (-1)

def hedge : TwoFixingHedge (Fin 8) (Fin 6) (Fin 6) where
  cash := (-1292421384387 / 1000000000000)
  forward := (29738366899 / 125000000000)
  first := ![
    0,
    0,
    (29738366899 / 125000000000),
    0,
    0,
    0]
  last := ![
    (-3337037518887 / 1000000000000),
    (126442651991 / 31250000000),
    0,
    0,
    0,
    (29738366899 / 125000000000)]
  delta := ![
    0,
    0,
    0,
    0,
    (29738366899 / 125000000000),
    (29738366899 / 125000000000),
    (29738366899 / 125000000000),
    0]

def cost : ℚ := (-201770754563753221363 / 201128711175000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : hedge.verify firstStrip lastStrip payout firstGrid.cell lastGrid.cell cost = true := by
  decide +kernel

def certified : TwoFixingHedge.Instance 7 7 (Fin 6) (Fin 6) :=
  ⟨firstGrid, lastGrid, firstStrip, lastStrip, payout, hedge, cost, accepted⟩

theorem reported_gap :
    0 ≤ cost - (-138034057591714590221303 / 137594818711802952500000) ∧ cost - (-138034057591714590221303 / 137594818711802952500000) ≤ (1 / 100000 : ℚ) := by
  decide +kernel

end Lower

end Case053

end DufetelleMath.Examples.ArchivedSPXPrimal.SemiStatic.AugustClose
