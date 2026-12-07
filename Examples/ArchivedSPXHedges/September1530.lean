import Examples.ArchivedSPXDual.Common
import Examples.ArchivedSPXPrimal.September1530
import DufetelleMath.MathematicalFinance.TwoFixingHedgeCertificate
import Mathlib.Data.Fin.VecNotation

/-! Generated from the exact V13 portfolio data at the September1530 snapshot. -/

namespace DufetelleMath.Examples.ArchivedSPXPrimal.SemiStatic.September1530

open MathematicalFinance DufetelleMath.MeasureTheory DufetelleMath.Optimization
open scoped BigOperators

namespace Case088

private def firstFixing : Fixing := { September1530.fixing0 with forward := (86696500 / 19917), discount := (19917 / 20000) }

private def lastFixing : Fixing := { September1530.fixing1 with forward := (43316900 / 9921), discount := (9921 / 10000) }

def contract : ThresholdPayoff := thresholdContract .autocall firstFixing lastFixing

def firstStrip : FixingPutStrip (Fin 11) where
  strike := ![
    (776763 / 866965),
    (159336 / 173393),
    (816597 / 866965),
    (836514 / 866965),
    (856431 / 866965),
    (79668 / 78815),
    (179253 / 173393),
    (916182 / 866965),
    (936099 / 866965),
    (956016 / 866965),
    (975933 / 866965)]
  quote := ![
    ⟨some (232 / 173393), some (240 / 173393)⟩,
    ⟨some (364 / 173393), some (372 / 173393)⟩,
    ⟨some (56 / 15763), some (624 / 173393)⟩,
    ⟨some (1104 / 173393), some (1124 / 173393)⟩,
    ⟨some (2032 / 173393), some (2060 / 173393)⟩,
    ⟨some (3676 / 173393), some (3716 / 173393)⟩,
    ⟨some (6164 / 173393), some (600 / 15763)⟩,
    ⟨some (9760 / 173393), some (10088 / 173393)⟩,
    ⟨some (13668 / 173393), some (14000 / 173393)⟩,
    ⟨some (17628 / 173393), some (17964 / 173393)⟩,
    ⟨some (21608 / 173393), some (21948 / 173393)⟩]

def lastStrip : FixingPutStrip (Fin 11) where
  strike := ![
    (386919 / 433169),
    (396840 / 433169),
    (406761 / 433169),
    (416682 / 433169),
    (426603 / 433169),
    (39684 / 39379),
    (446445 / 433169),
    (456366 / 433169),
    (466287 / 433169),
    (476208 / 433169),
    (486129 / 433169)]
  quote := ![
    ⟨some (1560 / 433169), some (1580 / 433169)⟩,
    ⟨some (2230 / 433169), some (2260 / 433169)⟩,
    ⟨some (3290 / 433169), some (3330 / 433169)⟩,
    ⟨some (4920 / 433169), some (4990 / 433169)⟩,
    ⟨some (10 / 583), some (7530 / 433169)⟩,
    ⟨some (11250 / 433169), some (11350 / 433169)⟩,
    ⟨some (16850 / 433169), some (16990 / 433169)⟩,
    ⟨some (24370 / 433169), some (24630 / 433169)⟩,
    ⟨some (33090 / 433169), some (33910 / 433169)⟩,
    ⟨some (42720 / 433169), some (3960 / 39379)⟩,
    ⟨some (52540 / 433169), some (53390 / 433169)⟩]

def firstGrid : RationalCutGrid 11 where
  cut := ![
    0,
    (776763 / 866965),
    (159336 / 173393),
    (816597 / 866965),
    (836514 / 866965),
    (856431 / 866965),
    (79668 / 78815),
    (179253 / 173393),
    (916182 / 866965),
    (936099 / 866965),
    (956016 / 866965),
    (975933 / 866965)]
  zero := by decide +kernel
  increasing := by unfold StrictMono; decide +kernel

def lastGrid : RationalCutGrid 12 where
  cut := ![
    0,
    (386919 / 433169),
    (178578 / 196895),
    (396840 / 433169),
    (406761 / 433169),
    (416682 / 433169),
    (426603 / 433169),
    (39684 / 39379),
    (446445 / 433169),
    (456366 / 433169),
    (466287 / 433169),
    (476208 / 433169),
    (486129 / 433169)]
  zero := by decide +kernel
  increasing := by unfold StrictMono; decide +kernel

namespace Upper

def payout : ThresholdPayoff := contract

def hedge : TwoFixingHedge (Fin 12) (Fin 11) (Fin 11) where
  cash := (258921 / 250000)
  forward := 0
  first := ![
    0,
    0,
    0,
    0,
    0,
    (-1749168576593 / 1000000000000),
    (351214076593 / 1000000000000),
    0,
    0,
    0,
    0]
  last := ![
    (1299507 / 100000),
    (-19571363 / 1000000),
    (2795909 / 500000),
    0,
    0,
    0,
    (2795909 / 2000000),
    0,
    0,
    0,
    0]
  delta := ![
    (2795909 / 2000000),
    (2795909 / 2000000),
    (2795909 / 2000000),
    (2795909 / 2000000),
    (2795909 / 2000000),
    (2795909 / 2000000),
    0,
    0,
    0,
    0,
    0,
    0]

def cost : ℚ := (45794507378739483 / 43348250000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : hedge.verify firstStrip lastStrip payout firstGrid.cell lastGrid.cell cost = true := by
  decide +kernel

def certified : TwoFixingHedge.Instance 11 12 (Fin 11) (Fin 11) :=
  ⟨firstGrid, lastGrid, firstStrip, lastStrip, payout, hedge, cost, accepted⟩

theorem witness_gap :
    0 ≤ cost - (September1530.Fixings01Autocall.highLaw.price September1530.Fixings01Autocall.contract) ∧ cost - (September1530.Fixings01Autocall.highLaw.price September1530.Fixings01Autocall.contract) ≤ (1 / 100000 : ℚ) := by
  rw [September1530.Fixings01Autocall.high_price]
  decide +kernel

end Upper

namespace Lower

def payout : ThresholdPayoff := contract.scale (-1)

def hedge : TwoFixingHedge (Fin 12) (Fin 11) (Fin 11) where
  cash := (-897901779059994717 / 866965000000000000)
  forward := 0
  first := ![
    0,
    0,
    0,
    0,
    (1557637975599 / 1000000000000),
    (-1557637975599 / 1000000000000),
    0,
    0,
    0,
    0,
    0]
  last := ![
    0,
    (-6418777 / 1000000),
    (1850813 / 250000),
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

def cost : ℚ := (-889794615652834637 / 866965000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : hedge.verify firstStrip lastStrip payout firstGrid.cell lastGrid.cell cost = true := by
  decide +kernel

def certified : TwoFixingHedge.Instance 11 12 (Fin 11) (Fin 11) :=
  ⟨firstGrid, lastGrid, firstStrip, lastStrip, payout, hedge, cost, accepted⟩

theorem witness_gap :
    0 ≤ cost - (-(September1530.Fixings01Autocall.lowLaw.price September1530.Fixings01Autocall.contract)) ∧ cost - (-(September1530.Fixings01Autocall.lowLaw.price September1530.Fixings01Autocall.contract)) ≤ (1 / 100000 : ℚ) := by
  rw [September1530.Fixings01Autocall.low_price]
  decide +kernel

end Lower

end Case088

namespace Case089

private def firstFixing : Fixing := { September1530.fixing0 with forward := (86696500 / 19917), discount := (19917 / 20000) }

private def lastFixing : Fixing := { September1530.fixing1 with forward := (43316900 / 9921), discount := (9921 / 10000) }

def contract : ThresholdPayoff := thresholdContract .memory firstFixing lastFixing

def firstStrip : FixingPutStrip (Fin 11) where
  strike := ![
    (776763 / 866965),
    (159336 / 173393),
    (816597 / 866965),
    (836514 / 866965),
    (856431 / 866965),
    (79668 / 78815),
    (179253 / 173393),
    (916182 / 866965),
    (936099 / 866965),
    (956016 / 866965),
    (975933 / 866965)]
  quote := ![
    ⟨some (232 / 173393), some (240 / 173393)⟩,
    ⟨some (364 / 173393), some (372 / 173393)⟩,
    ⟨some (56 / 15763), some (624 / 173393)⟩,
    ⟨some (1104 / 173393), some (1124 / 173393)⟩,
    ⟨some (2032 / 173393), some (2060 / 173393)⟩,
    ⟨some (3676 / 173393), some (3716 / 173393)⟩,
    ⟨some (6164 / 173393), some (600 / 15763)⟩,
    ⟨some (9760 / 173393), some (10088 / 173393)⟩,
    ⟨some (13668 / 173393), some (14000 / 173393)⟩,
    ⟨some (17628 / 173393), some (17964 / 173393)⟩,
    ⟨some (21608 / 173393), some (21948 / 173393)⟩]

def lastStrip : FixingPutStrip (Fin 11) where
  strike := ![
    (386919 / 433169),
    (396840 / 433169),
    (406761 / 433169),
    (416682 / 433169),
    (426603 / 433169),
    (39684 / 39379),
    (446445 / 433169),
    (456366 / 433169),
    (466287 / 433169),
    (476208 / 433169),
    (486129 / 433169)]
  quote := ![
    ⟨some (1560 / 433169), some (1580 / 433169)⟩,
    ⟨some (2230 / 433169), some (2260 / 433169)⟩,
    ⟨some (3290 / 433169), some (3330 / 433169)⟩,
    ⟨some (4920 / 433169), some (4990 / 433169)⟩,
    ⟨some (10 / 583), some (7530 / 433169)⟩,
    ⟨some (11250 / 433169), some (11350 / 433169)⟩,
    ⟨some (16850 / 433169), some (16990 / 433169)⟩,
    ⟨some (24370 / 433169), some (24630 / 433169)⟩,
    ⟨some (33090 / 433169), some (33910 / 433169)⟩,
    ⟨some (42720 / 433169), some (3960 / 39379)⟩,
    ⟨some (52540 / 433169), some (53390 / 433169)⟩]

def firstGrid : RationalCutGrid 12 where
  cut := ![
    0,
    (776763 / 866965),
    (159336 / 173393),
    (816597 / 866965),
    (378423 / 394075),
    (836514 / 866965),
    (856431 / 866965),
    (79668 / 78815),
    (179253 / 173393),
    (916182 / 866965),
    (936099 / 866965),
    (956016 / 866965),
    (975933 / 866965)]
  zero := by decide +kernel
  increasing := by unfold StrictMono; decide +kernel

def lastGrid : RationalCutGrid 13 where
  cut := ![
    0,
    (386919 / 433169),
    (178578 / 196895),
    (396840 / 433169),
    (406761 / 433169),
    (188499 / 196895),
    (416682 / 433169),
    (426603 / 433169),
    (39684 / 39379),
    (446445 / 433169),
    (456366 / 433169),
    (466287 / 433169),
    (476208 / 433169),
    (486129 / 433169)]
  zero := by decide +kernel
  increasing := by unfold StrictMono; decide +kernel

namespace Upper

def payout : ThresholdPayoff := contract

def hedge : TwoFixingHedge (Fin 13) (Fin 11) (Fin 11) where
  cash := (2188655551834793063571 / 2133763420937500000000)
  forward := 0
  first := ![
    (-3 / 500000000000),
    (9 / 1000000000000),
    (3 / 500000000000),
    (-336240479357 / 500000000000),
    (14010019973 / 125000000000),
    (-253342712129 / 200000000000),
    (142886653603 / 500000000000),
    (1 / 1000000000000),
    0,
    0,
    0]
  last := ![
    (3609741666661 / 500000000000),
    (-10700980548163 / 1000000000000),
    (4765088316731 / 1000000000000),
    (-2115823605941 / 1000000000000),
    (102039575743 / 250000000000),
    (-1 / 1000000000000),
    (766359573 / 781250000),
    (-1 / 1000000000000),
    0,
    0,
    0]
  delta := ![
    (38533526309 / 25000000000),
    (1541341052359 / 1000000000000),
    (1541341052359 / 1000000000000),
    (308268210473 / 200000000000),
    (766359573 / 781250000),
    (980940253439 / 1000000000000),
    (490470126719 / 500000000000),
    0,
    0,
    0,
    0,
    0,
    0]

def cost : ℚ := (4422061836753395416247 / 4267526841875000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : hedge.verify firstStrip lastStrip payout firstGrid.cell lastGrid.cell cost = true := by
  decide +kernel

def certified : TwoFixingHedge.Instance 12 13 (Fin 11) (Fin 11) :=
  ⟨firstGrid, lastGrid, firstStrip, lastStrip, payout, hedge, cost, accepted⟩

theorem witness_gap :
    0 ≤ cost - (September1530.Fixings01Memory.highLaw.price September1530.Fixings01Memory.contract) ∧ cost - (September1530.Fixings01Memory.highLaw.price September1530.Fixings01Memory.contract) ≤ (1 / 100000 : ℚ) := by
  rw [September1530.Fixings01Memory.high_price]
  decide +kernel

end Upper

namespace Lower

def payout : ThresholdPayoff := contract.scale (-1)

def hedge : TwoFixingHedge (Fin 13) (Fin 11) (Fin 11) where
  cash := (-1173322115127 / 1000000000000)
  forward := (131517103851 / 1000000000000)
  first := ![
    (-131517103851 / 1000000000000),
    0,
    0,
    (-774379084597 / 1000000000000),
    (2038213331843 / 1000000000000),
    (-226463428679 / 200000000000),
    0,
    0,
    0,
    0,
    0]
  last := ![
    (105410373003 / 1000000000000),
    (-2916875576813 / 1000000000000),
    (3927457307661 / 1000000000000),
    (-361982275379 / 200000000000),
    (419598568261 / 250000000000),
    0,
    0,
    0,
    0,
    0,
    (131517103851 / 1000000000000)]
  delta := ![
    (131517103851 / 1000000000000),
    0,
    0,
    0,
    0,
    (131517103851 / 1000000000000),
    (131517103851 / 1000000000000),
    (131517103851 / 1000000000000),
    (131517103851 / 1000000000000),
    (131517103851 / 1000000000000),
    (131517103851 / 1000000000000),
    (131517103851 / 1000000000000),
    0]

def cost : ℚ := (-3435571622818855185871 / 3414021473500000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : hedge.verify firstStrip lastStrip payout firstGrid.cell lastGrid.cell cost = true := by
  decide +kernel

def certified : TwoFixingHedge.Instance 12 13 (Fin 11) (Fin 11) :=
  ⟨firstGrid, lastGrid, firstStrip, lastStrip, payout, hedge, cost, accepted⟩

theorem witness_gap :
    0 ≤ cost - (-(September1530.Fixings01Memory.lowLaw.price September1530.Fixings01Memory.contract)) ∧ cost - (-(September1530.Fixings01Memory.lowLaw.price September1530.Fixings01Memory.contract)) ≤ (1 / 100000 : ℚ) := by
  rw [September1530.Fixings01Memory.low_price]
  decide +kernel

end Lower

end Case089

namespace Case090

private def firstFixing : Fixing := { September1530.fixing0 with forward := (86696500 / 19917), discount := (19917 / 20000) }

private def lastFixing : Fixing := { September1530.fixing2 with forward := (21648600 / 4943), discount := (4943 / 5000) }

def contract : ThresholdPayoff := thresholdContract .autocall firstFixing lastFixing

def firstStrip : FixingPutStrip (Fin 11) where
  strike := ![
    (776763 / 866965),
    (159336 / 173393),
    (816597 / 866965),
    (836514 / 866965),
    (856431 / 866965),
    (79668 / 78815),
    (179253 / 173393),
    (916182 / 866965),
    (936099 / 866965),
    (956016 / 866965),
    (975933 / 866965)]
  quote := ![
    ⟨some (232 / 173393), some (240 / 173393)⟩,
    ⟨some (364 / 173393), some (372 / 173393)⟩,
    ⟨some (56 / 15763), some (624 / 173393)⟩,
    ⟨some (1104 / 173393), some (1124 / 173393)⟩,
    ⟨some (2032 / 173393), some (2060 / 173393)⟩,
    ⟨some (3676 / 173393), some (3716 / 173393)⟩,
    ⟨some (6164 / 173393), some (600 / 15763)⟩,
    ⟨some (9760 / 173393), some (10088 / 173393)⟩,
    ⟨some (13668 / 173393), some (14000 / 173393)⟩,
    ⟨some (17628 / 173393), some (17964 / 173393)⟩,
    ⟨some (21608 / 173393), some (21948 / 173393)⟩]

def lastStrip : FixingPutStrip (Fin 11) where
  strike := ![
    (64259 / 72162),
    (98860 / 108243),
    (202663 / 216486),
    (34601 / 36081),
    (212549 / 216486),
    (108746 / 108243),
    (24715 / 24054),
    (113689 / 108243),
    (232321 / 216486),
    (39544 / 36081),
    (242207 / 216486)]
  quote := ![
    ⟨some (1315 / 216486), some (35 / 5697)⟩,
    ⟨some (1765 / 216486), some (895 / 108243)⟩,
    ⟨some (1205 / 108243), some (1220 / 108243)⟩,
    ⟨some (1660 / 108243), some (560 / 36081)⟩,
    ⟨some (2305 / 108243), some (4645 / 216486)⟩,
    ⟨some (3205 / 108243), some (170 / 5697)⟩,
    ⟨some (8915 / 216486), some (2995 / 72162)⟩,
    ⟨some (12215 / 216486), some (2080 / 36081)⟩,
    ⟨some (16325 / 216486), some (16475 / 216486)⟩,
    ⟨some (10385 / 108243), some (3530 / 36081)⟩,
    ⟨some (1345 / 11394), some (12985 / 108243)⟩]

def firstGrid : RationalCutGrid 11 where
  cut := ![
    0,
    (776763 / 866965),
    (159336 / 173393),
    (816597 / 866965),
    (836514 / 866965),
    (856431 / 866965),
    (79668 / 78815),
    (179253 / 173393),
    (916182 / 866965),
    (936099 / 866965),
    (956016 / 866965),
    (975933 / 866965)]
  zero := by decide +kernel
  increasing := by unfold StrictMono; decide +kernel

def lastGrid : RationalCutGrid 12 where
  cut := ![
    0,
    (64259 / 72162),
    (54373 / 60135),
    (98860 / 108243),
    (202663 / 216486),
    (34601 / 36081),
    (212549 / 216486),
    (108746 / 108243),
    (24715 / 24054),
    (113689 / 108243),
    (232321 / 216486),
    (39544 / 36081),
    (242207 / 216486)]
  zero := by decide +kernel
  increasing := by unfold StrictMono; decide +kernel

namespace Upper

def payout : ThresholdPayoff := contract

def hedge : TwoFixingHedge (Fin 12) (Fin 11) (Fin 11) where
  cash := (258921 / 250000)
  forward := 0
  first := ![
    0,
    0,
    0,
    0,
    0,
    (-204919 / 200000),
    0,
    0,
    0,
    0,
    0]
  last := ![
    (1031169 / 100000),
    (-15870799 / 1000000),
    (2267257 / 500000),
    0,
    0,
    0,
    (185197 / 500000),
    (654201 / 1000000),
    0,
    0,
    0]
  delta := ![
    (204919 / 200000),
    (204919 / 200000),
    (204919 / 200000),
    (204919 / 200000),
    (204919 / 200000),
    (204919 / 200000),
    0,
    0,
    0,
    0,
    0,
    0]

def cost : ℚ := (2505446207969 / 2381346000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : hedge.verify firstStrip lastStrip payout firstGrid.cell lastGrid.cell cost = true := by
  decide +kernel

def certified : TwoFixingHedge.Instance 11 12 (Fin 11) (Fin 11) :=
  ⟨firstGrid, lastGrid, firstStrip, lastStrip, payout, hedge, cost, accepted⟩

theorem witness_gap :
    0 ≤ cost - (September1530.Fixings02Autocall.highLaw.price September1530.Fixings02Autocall.contract) ∧ cost - (September1530.Fixings02Autocall.highLaw.price September1530.Fixings02Autocall.contract) ≤ (1 / 100000 : ℚ) := by
  rw [September1530.Fixings02Autocall.high_price]
  decide +kernel

end Upper

namespace Lower

def payout : ThresholdPayoff := contract.scale (-1)

def hedge : TwoFixingHedge (Fin 12) (Fin 11) (Fin 11) where
  cash := (-194383164541536971318567 / 187685784990000000000000)
  forward := 0
  first := ![
    0,
    0,
    0,
    0,
    (174137344103 / 125000000000),
    (-174137344103 / 125000000000),
    0,
    0,
    0,
    0,
    0]
  last := ![
    0,
    (-3207928909091 / 500000000000),
    (7399885090909 / 1000000000000),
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

def cost : ℚ := (-190983807668512102073237 / 187685784990000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : hedge.verify firstStrip lastStrip payout firstGrid.cell lastGrid.cell cost = true := by
  decide +kernel

def certified : TwoFixingHedge.Instance 11 12 (Fin 11) (Fin 11) :=
  ⟨firstGrid, lastGrid, firstStrip, lastStrip, payout, hedge, cost, accepted⟩

theorem witness_gap :
    0 ≤ cost - (-(September1530.Fixings02Autocall.lowLaw.price September1530.Fixings02Autocall.contract)) ∧ cost - (-(September1530.Fixings02Autocall.lowLaw.price September1530.Fixings02Autocall.contract)) ≤ (1 / 100000 : ℚ) := by
  rw [September1530.Fixings02Autocall.low_price]
  decide +kernel

end Lower

end Case090

namespace Case091

private def firstFixing : Fixing := { September1530.fixing0 with forward := (86696500 / 19917), discount := (19917 / 20000) }

private def lastFixing : Fixing := { September1530.fixing2 with forward := (21648600 / 4943), discount := (4943 / 5000) }

def contract : ThresholdPayoff := thresholdContract .memory firstFixing lastFixing

def firstStrip : FixingPutStrip (Fin 11) where
  strike := ![
    (776763 / 866965),
    (159336 / 173393),
    (816597 / 866965),
    (836514 / 866965),
    (856431 / 866965),
    (79668 / 78815),
    (179253 / 173393),
    (916182 / 866965),
    (936099 / 866965),
    (956016 / 866965),
    (975933 / 866965)]
  quote := ![
    ⟨some (232 / 173393), some (240 / 173393)⟩,
    ⟨some (364 / 173393), some (372 / 173393)⟩,
    ⟨some (56 / 15763), some (624 / 173393)⟩,
    ⟨some (1104 / 173393), some (1124 / 173393)⟩,
    ⟨some (2032 / 173393), some (2060 / 173393)⟩,
    ⟨some (3676 / 173393), some (3716 / 173393)⟩,
    ⟨some (6164 / 173393), some (600 / 15763)⟩,
    ⟨some (9760 / 173393), some (10088 / 173393)⟩,
    ⟨some (13668 / 173393), some (14000 / 173393)⟩,
    ⟨some (17628 / 173393), some (17964 / 173393)⟩,
    ⟨some (21608 / 173393), some (21948 / 173393)⟩]

def lastStrip : FixingPutStrip (Fin 11) where
  strike := ![
    (64259 / 72162),
    (98860 / 108243),
    (202663 / 216486),
    (34601 / 36081),
    (212549 / 216486),
    (108746 / 108243),
    (24715 / 24054),
    (113689 / 108243),
    (232321 / 216486),
    (39544 / 36081),
    (242207 / 216486)]
  quote := ![
    ⟨some (1315 / 216486), some (35 / 5697)⟩,
    ⟨some (1765 / 216486), some (895 / 108243)⟩,
    ⟨some (1205 / 108243), some (1220 / 108243)⟩,
    ⟨some (1660 / 108243), some (560 / 36081)⟩,
    ⟨some (2305 / 108243), some (4645 / 216486)⟩,
    ⟨some (3205 / 108243), some (170 / 5697)⟩,
    ⟨some (8915 / 216486), some (2995 / 72162)⟩,
    ⟨some (12215 / 216486), some (2080 / 36081)⟩,
    ⟨some (16325 / 216486), some (16475 / 216486)⟩,
    ⟨some (10385 / 108243), some (3530 / 36081)⟩,
    ⟨some (1345 / 11394), some (12985 / 108243)⟩]

def firstGrid : RationalCutGrid 12 where
  cut := ![
    0,
    (776763 / 866965),
    (159336 / 173393),
    (816597 / 866965),
    (378423 / 394075),
    (836514 / 866965),
    (856431 / 866965),
    (79668 / 78815),
    (179253 / 173393),
    (916182 / 866965),
    (936099 / 866965),
    (956016 / 866965),
    (975933 / 866965)]
  zero := by decide +kernel
  increasing := by unfold StrictMono; decide +kernel

def lastGrid : RationalCutGrid 13 where
  cut := ![
    0,
    (64259 / 72162),
    (54373 / 60135),
    (98860 / 108243),
    (202663 / 216486),
    (54373 / 56970),
    (34601 / 36081),
    (212549 / 216486),
    (108746 / 108243),
    (24715 / 24054),
    (113689 / 108243),
    (232321 / 216486),
    (39544 / 36081),
    (242207 / 216486)]
  zero := by decide +kernel
  increasing := by unfold StrictMono; decide +kernel

namespace Upper

def payout : ThresholdPayoff := contract

def hedge : TwoFixingHedge (Fin 13) (Fin 11) (Fin 11) where
  cash := (38502819130342568415077 / 37537156998000000000000)
  forward := (1 / 1000000000000)
  first := ![
    (1 / 500000000000),
    (7 / 500000000000),
    (-39 / 1000000000000),
    (-22600776217 / 40000000000),
    (11771237613 / 125000000000),
    (-141859023921 / 250000000000),
    (1 / 1000000000000),
    0,
    0,
    0,
    0]
  last := ![
    (3887791687291 / 1000000000000),
    (-1559329724041 / 250000000000),
    (177253199949 / 50000000000),
    (-2227029771581 / 1000000000000),
    (46405688579 / 100000000000),
    0,
    0,
    (141859023921 / 250000000000),
    0,
    0,
    0]
  delta := ![
    (259571400057 / 250000000000),
    (1038285600227 / 1000000000000),
    (1038285600227 / 1000000000000),
    (1038285600227 / 1000000000000),
    (567436095683 / 1000000000000),
    (567436095683 / 1000000000000),
    (567436095683 / 1000000000000),
    0,
    0,
    0,
    0,
    0,
    0]

def cost : ℚ := (7753079512688246239631 / 7507431399600000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : hedge.verify firstStrip lastStrip payout firstGrid.cell lastGrid.cell cost = true := by
  decide +kernel

def certified : TwoFixingHedge.Instance 12 13 (Fin 11) (Fin 11) :=
  ⟨firstGrid, lastGrid, firstStrip, lastStrip, payout, hedge, cost, accepted⟩

theorem witness_gap :
    0 ≤ cost - (September1530.Fixings02Memory.highLaw.price September1530.Fixings02Memory.contract) ∧ cost - (September1530.Fixings02Memory.highLaw.price September1530.Fixings02Memory.contract) ≤ (1 / 100000 : ℚ) := by
  rw [September1530.Fixings02Memory.high_price]
  decide +kernel

end Upper

namespace Lower

def payout : ThresholdPayoff := contract.scale (-1)

def hedge : TwoFixingHedge (Fin 13) (Fin 11) (Fin 11) where
  cash := (-6680586497767172666867 / 5687448030000000000000)
  forward := (66541085963 / 500000000000)
  first := ![
    (-66541085963 / 500000000000),
    0,
    0,
    (-153623762459 / 200000000000),
    (469149115363 / 250000000000),
    (-975395477231 / 1000000000000),
    0,
    0,
    0,
    0,
    0]
  last := ![
    (19976493289 / 250000000000),
    (-2877635139903 / 1000000000000),
    (3914838611401 / 1000000000000),
    (-1799338968443 / 1000000000000),
    (416564199129 / 250000000000),
    0,
    0,
    0,
    0,
    0,
    (66541085963 / 500000000000)]
  delta := ![
    (66541085963 / 500000000000),
    0,
    0,
    0,
    0,
    (66541085963 / 500000000000),
    (66541085963 / 500000000000),
    (66541085963 / 500000000000),
    (66541085963 / 500000000000),
    (66541085963 / 500000000000),
    (66541085963 / 500000000000),
    (66541085963 / 500000000000),
    0]

def cost : ℚ := (-49875626124381074203 / 49889895000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : hedge.verify firstStrip lastStrip payout firstGrid.cell lastGrid.cell cost = true := by
  decide +kernel

def certified : TwoFixingHedge.Instance 12 13 (Fin 11) (Fin 11) :=
  ⟨firstGrid, lastGrid, firstStrip, lastStrip, payout, hedge, cost, accepted⟩

theorem witness_gap :
    0 ≤ cost - (-(September1530.Fixings02Memory.lowLaw.price September1530.Fixings02Memory.contract)) ∧ cost - (-(September1530.Fixings02Memory.lowLaw.price September1530.Fixings02Memory.contract)) ≤ (1 / 100000 : ℚ) := by
  rw [September1530.Fixings02Memory.low_price]
  decide +kernel

end Lower

end Case091

namespace Case092

private def firstFixing : Fixing := { September1530.fixing0 with forward := (86696500 / 19917), discount := (19917 / 20000) }

private def lastFixing : Fixing := { September1530.fixing3 with forward := (4314890 / 977), discount := (977 / 1000) }

def contract : ThresholdPayoff := thresholdContract .autocall firstFixing lastFixing

def firstStrip : FixingPutStrip (Fin 11) where
  strike := ![
    (776763 / 866965),
    (159336 / 173393),
    (816597 / 866965),
    (836514 / 866965),
    (856431 / 866965),
    (79668 / 78815),
    (179253 / 173393),
    (916182 / 866965),
    (936099 / 866965),
    (956016 / 866965),
    (975933 / 866965)]
  quote := ![
    ⟨some (232 / 173393), some (240 / 173393)⟩,
    ⟨some (364 / 173393), some (372 / 173393)⟩,
    ⟨some (56 / 15763), some (624 / 173393)⟩,
    ⟨some (1104 / 173393), some (1124 / 173393)⟩,
    ⟨some (2032 / 173393), some (2060 / 173393)⟩,
    ⟨some (3676 / 173393), some (3716 / 173393)⟩,
    ⟨some (6164 / 173393), some (600 / 15763)⟩,
    ⟨some (9760 / 173393), some (10088 / 173393)⟩,
    ⟨some (13668 / 173393), some (14000 / 173393)⟩,
    ⟨some (17628 / 173393), some (17964 / 173393)⟩,
    ⟨some (21608 / 173393), some (21948 / 173393)⟩]

def lastStrip : FixingPutStrip (Fin 11) where
  strike := ![
    (381030 / 431489),
    (390800 / 431489),
    (400570 / 431489),
    (410340 / 431489),
    (420110 / 431489),
    (429880 / 431489),
    (439650 / 431489),
    (449420 / 431489),
    (459190 / 431489),
    (468960 / 431489),
    (478730 / 431489)]
  quote := ![
    ⟨some (4860 / 431489), some (4940 / 431489)⟩,
    ⟨some (6070 / 431489), some (6150 / 431489)⟩,
    ⟨some (7620 / 431489), some (7730 / 431489)⟩,
    ⟨some (9620 / 431489), some (9750 / 431489)⟩,
    ⟨some (12190 / 431489), some (12320 / 431489)⟩,
    ⟨some (15470 / 431489), some (15630 / 431489)⟩,
    ⟨some (19690 / 431489), some (19880 / 431489)⟩,
    ⟨some (25000 / 431489), some (25350 / 431489)⟩,
    ⟨some (31650 / 431489), some (31980 / 431489)⟩,
    ⟨some (39190 / 431489), some (40010 / 431489)⟩,
    ⟨some (47880 / 431489), some (48710 / 431489)⟩]

def firstGrid : RationalCutGrid 11 where
  cut := ![
    0,
    (776763 / 866965),
    (159336 / 173393),
    (816597 / 866965),
    (836514 / 866965),
    (856431 / 866965),
    (79668 / 78815),
    (179253 / 173393),
    (916182 / 866965),
    (936099 / 866965),
    (956016 / 866965),
    (975933 / 866965)]
  zero := by decide +kernel
  increasing := by unfold StrictMono; decide +kernel

def lastGrid : RationalCutGrid 12 where
  cut := ![
    0,
    (381030 / 431489),
    (386892 / 431489),
    (390800 / 431489),
    (400570 / 431489),
    (410340 / 431489),
    (420110 / 431489),
    (429880 / 431489),
    (439650 / 431489),
    (449420 / 431489),
    (459190 / 431489),
    (468960 / 431489),
    (478730 / 431489)]
  zero := by decide +kernel
  increasing := by unfold StrictMono; decide +kernel

namespace Upper

def payout : ThresholdPayoff := contract

def hedge : TwoFixingHedge (Fin 12) (Fin 11) (Fin 11) where
  cash := (22344312673820517 / 21574450000000000)
  forward := 0
  first := ![
    (-440998142513 / 1000000000000),
    0,
    0,
    0,
    0,
    (-158427570693 / 250000000000),
    0,
    0,
    0,
    0,
    0]
  last := ![
    (6759576349571 / 1000000000000),
    (-10350601285281 / 1000000000000),
    (2957314652937 / 1000000000000),
    0,
    0,
    0,
    0,
    (158427570693 / 250000000000),
    0,
    0,
    0]
  delta := ![
    (53718517917 / 50000000000),
    (158427570693 / 250000000000),
    (158427570693 / 250000000000),
    (158427570693 / 250000000000),
    (158427570693 / 250000000000),
    (158427570693 / 250000000000),
    0,
    0,
    0,
    0,
    0,
    0]

def cost : ℚ := (19520730939175876909357 / 18704293044250000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : hedge.verify firstStrip lastStrip payout firstGrid.cell lastGrid.cell cost = true := by
  decide +kernel

def certified : TwoFixingHedge.Instance 11 12 (Fin 11) (Fin 11) :=
  ⟨firstGrid, lastGrid, firstStrip, lastStrip, payout, hedge, cost, accepted⟩

theorem witness_gap :
    0 ≤ cost - (September1530.Fixings03Autocall.highLaw.price September1530.Fixings03Autocall.contract) ∧ cost - (September1530.Fixings03Autocall.highLaw.price September1530.Fixings03Autocall.contract) ≤ (1 / 100000 : ℚ) := by
  rw [September1530.Fixings03Autocall.high_price]
  decide +kernel

end Upper

namespace Lower

def payout : ThresholdPayoff := contract.scale (-1)

def hedge : TwoFixingHedge (Fin 12) (Fin 11) (Fin 11) where
  cash := (-387434740744818416829731 / 374085860885000000000000)
  forward := 0
  first := ![
    0,
    0,
    0,
    0,
    (847768757343 / 1000000000000),
    (-847768757343 / 1000000000000),
    0,
    0,
    0,
    0,
    0]
  last := ![
    0,
    (-1278776490909 / 200000000000),
    (7374539272727 / 1000000000000),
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

def cost : ℚ := (-374616587681683166228491 / 374085860885000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : hedge.verify firstStrip lastStrip payout firstGrid.cell lastGrid.cell cost = true := by
  decide +kernel

def certified : TwoFixingHedge.Instance 11 12 (Fin 11) (Fin 11) :=
  ⟨firstGrid, lastGrid, firstStrip, lastStrip, payout, hedge, cost, accepted⟩

theorem witness_gap :
    0 ≤ cost - (-(September1530.Fixings03Autocall.lowLaw.price September1530.Fixings03Autocall.contract)) ∧ cost - (-(September1530.Fixings03Autocall.lowLaw.price September1530.Fixings03Autocall.contract)) ≤ (1 / 100000 : ℚ) := by
  rw [September1530.Fixings03Autocall.low_price]
  decide +kernel

end Lower

end Case092

namespace Case093

private def firstFixing : Fixing := { September1530.fixing0 with forward := (86696500 / 19917), discount := (19917 / 20000) }

private def lastFixing : Fixing := { September1530.fixing3 with forward := (4314890 / 977), discount := (977 / 1000) }

def contract : ThresholdPayoff := thresholdContract .memory firstFixing lastFixing

def firstStrip : FixingPutStrip (Fin 11) where
  strike := ![
    (776763 / 866965),
    (159336 / 173393),
    (816597 / 866965),
    (836514 / 866965),
    (856431 / 866965),
    (79668 / 78815),
    (179253 / 173393),
    (916182 / 866965),
    (936099 / 866965),
    (956016 / 866965),
    (975933 / 866965)]
  quote := ![
    ⟨some (232 / 173393), some (240 / 173393)⟩,
    ⟨some (364 / 173393), some (372 / 173393)⟩,
    ⟨some (56 / 15763), some (624 / 173393)⟩,
    ⟨some (1104 / 173393), some (1124 / 173393)⟩,
    ⟨some (2032 / 173393), some (2060 / 173393)⟩,
    ⟨some (3676 / 173393), some (3716 / 173393)⟩,
    ⟨some (6164 / 173393), some (600 / 15763)⟩,
    ⟨some (9760 / 173393), some (10088 / 173393)⟩,
    ⟨some (13668 / 173393), some (14000 / 173393)⟩,
    ⟨some (17628 / 173393), some (17964 / 173393)⟩,
    ⟨some (21608 / 173393), some (21948 / 173393)⟩]

def lastStrip : FixingPutStrip (Fin 11) where
  strike := ![
    (381030 / 431489),
    (390800 / 431489),
    (400570 / 431489),
    (410340 / 431489),
    (420110 / 431489),
    (429880 / 431489),
    (439650 / 431489),
    (449420 / 431489),
    (459190 / 431489),
    (468960 / 431489),
    (478730 / 431489)]
  quote := ![
    ⟨some (4860 / 431489), some (4940 / 431489)⟩,
    ⟨some (6070 / 431489), some (6150 / 431489)⟩,
    ⟨some (7620 / 431489), some (7730 / 431489)⟩,
    ⟨some (9620 / 431489), some (9750 / 431489)⟩,
    ⟨some (12190 / 431489), some (12320 / 431489)⟩,
    ⟨some (15470 / 431489), some (15630 / 431489)⟩,
    ⟨some (19690 / 431489), some (19880 / 431489)⟩,
    ⟨some (25000 / 431489), some (25350 / 431489)⟩,
    ⟨some (31650 / 431489), some (31980 / 431489)⟩,
    ⟨some (39190 / 431489), some (40010 / 431489)⟩,
    ⟨some (47880 / 431489), some (48710 / 431489)⟩]

def firstGrid : RationalCutGrid 12 where
  cut := ![
    0,
    (776763 / 866965),
    (159336 / 173393),
    (816597 / 866965),
    (378423 / 394075),
    (836514 / 866965),
    (856431 / 866965),
    (79668 / 78815),
    (179253 / 173393),
    (916182 / 866965),
    (936099 / 866965),
    (956016 / 866965),
    (975933 / 866965)]
  zero := by decide +kernel
  increasing := by unfold StrictMono; decide +kernel

def lastGrid : RationalCutGrid 13 where
  cut := ![
    0,
    (381030 / 431489),
    (386892 / 431489),
    (390800 / 431489),
    (400570 / 431489),
    (408386 / 431489),
    (410340 / 431489),
    (420110 / 431489),
    (429880 / 431489),
    (439650 / 431489),
    (449420 / 431489),
    (459190 / 431489),
    (468960 / 431489),
    (478730 / 431489)]
  zero := by decide +kernel
  increasing := by unfold StrictMono; decide +kernel

namespace Upper

def payout : ThresholdPayoff := contract

def hedge : TwoFixingHedge (Fin 13) (Fin 11) (Fin 11) where
  cash := (383709406699217760680091 / 374085860885000000000000)
  forward := 0
  first := ![
    (-138666202531 / 1000000000000),
    (108538865961 / 1000000000000),
    (-164006587517 / 250000000000),
    (-49087928159 / 1000000000000),
    (102266517 / 12500000000),
    (-170173792303 / 500000000000),
    0,
    0,
    0,
    0,
    0]
  last := ![
    (1472929235803 / 1000000000000),
    (-634646887143 / 250000000000),
    (1171697239081 / 500000000000),
    (-970850249999 / 500000000000),
    (161808374999 / 500000000000),
    0,
    0,
    (340347584607 / 1000000000000),
    0,
    0,
    0]
  delta := ![
    (213460315447 / 200000000000),
    (185748335103 / 200000000000),
    (185748335103 / 200000000000),
    (190627095703 / 500000000000),
    (340347584607 / 1000000000000),
    (340347584607 / 1000000000000),
    (170173792303 / 500000000000),
    0,
    0,
    0,
    0,
    0,
    0]

def cost : ℚ := (383471468385137780946841 / 374085860885000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : hedge.verify firstStrip lastStrip payout firstGrid.cell lastGrid.cell cost = true := by
  decide +kernel

def certified : TwoFixingHedge.Instance 12 13 (Fin 11) (Fin 11) :=
  ⟨firstGrid, lastGrid, firstStrip, lastStrip, payout, hedge, cost, accepted⟩

theorem witness_gap :
    0 ≤ cost - (September1530.Fixings03Memory.highLaw.price September1530.Fixings03Memory.contract) ∧ cost - (September1530.Fixings03Memory.highLaw.price September1530.Fixings03Memory.contract) ≤ (1 / 100000 : ℚ) := by
  rw [September1530.Fixings03Memory.high_price]
  decide +kernel

end Upper

namespace Lower

def payout : ThresholdPayoff := contract.scale (-1)

def hedge : TwoFixingHedge (Fin 13) (Fin 11) (Fin 11) where
  cash := (-3580192123991569 / 2696806250000000)
  forward := (68716085151 / 250000000000)
  first := ![
    (-137265956959 / 1000000000000),
    (-1 / 1000000000000),
    (1 / 1000000000000),
    (-751383672163 / 1000000000000),
    (444324814561 / 500000000000),
    (27519676729 / 200000000000),
    0,
    0,
    0,
    0,
    0]
  last := ![
    (3472503817 / 500000000000),
    (-275952112549 / 100000000000),
    (3870498892997 / 1000000000000),
    (-1077346340019 / 1000000000000),
    (401240999707 / 500000000000),
    (1 / 1000000000000),
    0,
    0,
    0,
    (27519676729 / 200000000000),
    (857912231 / 6250000000)]
  delta := ![
    (857912231 / 6250000000),
    0,
    0,
    0,
    0,
    (857912231 / 6250000000),
    (857912231 / 6250000000),
    (68716085151 / 250000000000),
    (54972868121 / 200000000000),
    (68716085151 / 250000000000),
    (68716085151 / 250000000000),
    0,
    0]

def cost : ℚ := (-36900493180417774564161 / 37408586088500000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : hedge.verify firstStrip lastStrip payout firstGrid.cell lastGrid.cell cost = true := by
  decide +kernel

def certified : TwoFixingHedge.Instance 12 13 (Fin 11) (Fin 11) :=
  ⟨firstGrid, lastGrid, firstStrip, lastStrip, payout, hedge, cost, accepted⟩

theorem witness_gap :
    0 ≤ cost - (-(September1530.Fixings03Memory.lowLaw.price September1530.Fixings03Memory.contract)) ∧ cost - (-(September1530.Fixings03Memory.lowLaw.price September1530.Fixings03Memory.contract)) ≤ (1 / 100000 : ℚ) := by
  rw [September1530.Fixings03Memory.low_price]
  decide +kernel

end Lower

end Case093

namespace Case094

private def firstFixing : Fixing := { September1530.fixing1 with forward := (43316900 / 9921), discount := (9921 / 10000) }

private def lastFixing : Fixing := { September1530.fixing2 with forward := (21648600 / 4943), discount := (4943 / 5000) }

def contract : ThresholdPayoff := thresholdContract .autocall firstFixing lastFixing

def firstStrip : FixingPutStrip (Fin 11) where
  strike := ![
    (386919 / 433169),
    (396840 / 433169),
    (406761 / 433169),
    (416682 / 433169),
    (426603 / 433169),
    (39684 / 39379),
    (446445 / 433169),
    (456366 / 433169),
    (466287 / 433169),
    (476208 / 433169),
    (486129 / 433169)]
  quote := ![
    ⟨some (1560 / 433169), some (1580 / 433169)⟩,
    ⟨some (2230 / 433169), some (2260 / 433169)⟩,
    ⟨some (3290 / 433169), some (3330 / 433169)⟩,
    ⟨some (4920 / 433169), some (4990 / 433169)⟩,
    ⟨some (10 / 583), some (7530 / 433169)⟩,
    ⟨some (11250 / 433169), some (11350 / 433169)⟩,
    ⟨some (16850 / 433169), some (16990 / 433169)⟩,
    ⟨some (24370 / 433169), some (24630 / 433169)⟩,
    ⟨some (33090 / 433169), some (33910 / 433169)⟩,
    ⟨some (42720 / 433169), some (3960 / 39379)⟩,
    ⟨some (52540 / 433169), some (53390 / 433169)⟩]

def lastStrip : FixingPutStrip (Fin 11) where
  strike := ![
    (64259 / 72162),
    (98860 / 108243),
    (202663 / 216486),
    (34601 / 36081),
    (212549 / 216486),
    (108746 / 108243),
    (24715 / 24054),
    (113689 / 108243),
    (232321 / 216486),
    (39544 / 36081),
    (242207 / 216486)]
  quote := ![
    ⟨some (1315 / 216486), some (35 / 5697)⟩,
    ⟨some (1765 / 216486), some (895 / 108243)⟩,
    ⟨some (1205 / 108243), some (1220 / 108243)⟩,
    ⟨some (1660 / 108243), some (560 / 36081)⟩,
    ⟨some (2305 / 108243), some (4645 / 216486)⟩,
    ⟨some (3205 / 108243), some (170 / 5697)⟩,
    ⟨some (8915 / 216486), some (2995 / 72162)⟩,
    ⟨some (12215 / 216486), some (2080 / 36081)⟩,
    ⟨some (16325 / 216486), some (16475 / 216486)⟩,
    ⟨some (10385 / 108243), some (3530 / 36081)⟩,
    ⟨some (1345 / 11394), some (12985 / 108243)⟩]

def firstGrid : RationalCutGrid 11 where
  cut := ![
    0,
    (386919 / 433169),
    (396840 / 433169),
    (406761 / 433169),
    (416682 / 433169),
    (426603 / 433169),
    (39684 / 39379),
    (446445 / 433169),
    (456366 / 433169),
    (466287 / 433169),
    (476208 / 433169),
    (486129 / 433169)]
  zero := by decide +kernel
  increasing := by unfold StrictMono; decide +kernel

def lastGrid : RationalCutGrid 12 where
  cut := ![
    0,
    (64259 / 72162),
    (54373 / 60135),
    (98860 / 108243),
    (202663 / 216486),
    (34601 / 36081),
    (212549 / 216486),
    (108746 / 108243),
    (24715 / 24054),
    (113689 / 108243),
    (232321 / 216486),
    (39544 / 36081),
    (242207 / 216486)]
  zero := by decide +kernel
  increasing := by unfold StrictMono; decide +kernel

namespace Upper

def payout : ThresholdPayoff := contract

def hedge : TwoFixingHedge (Fin 12) (Fin 11) (Fin 11) where
  cash := (128973 / 125000)
  forward := 0
  first := ![
    0,
    0,
    0,
    0,
    0,
    (-1760955605107 / 1000000000000),
    (72727375567 / 200000000000),
    0,
    0,
    0,
    0]
  last := ![
    (324729 / 25000),
    (-9781231090909 / 500000000000),
    (5589274909091 / 1000000000000),
    0,
    0,
    0,
    (1397318727273 / 1000000000000),
    0,
    0,
    0,
    0]
  delta := ![
    (1397318727273 / 1000000000000),
    (1397318727273 / 1000000000000),
    (1397318727273 / 1000000000000),
    (1397318727273 / 1000000000000),
    (1397318727273 / 1000000000000),
    (1397318727273 / 1000000000000),
    0,
    0,
    0,
    0,
    0,
    0]

def cost : ℚ := (1302361223172802038973 / 1250333655120000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : hedge.verify firstStrip lastStrip payout firstGrid.cell lastGrid.cell cost = true := by
  decide +kernel

def certified : TwoFixingHedge.Instance 11 12 (Fin 11) (Fin 11) :=
  ⟨firstGrid, lastGrid, firstStrip, lastStrip, payout, hedge, cost, accepted⟩

theorem witness_gap :
    0 ≤ cost - (September1530.Fixings12Autocall.highLaw.price September1530.Fixings12Autocall.contract) ∧ cost - (September1530.Fixings12Autocall.highLaw.price September1530.Fixings12Autocall.contract) ≤ (1 / 100000 : ℚ) := by
  rw [September1530.Fixings12Autocall.high_price]
  decide +kernel

end Upper

namespace Lower

def payout : ThresholdPayoff := contract.scale (-1)

def hedge : TwoFixingHedge (Fin 12) (Fin 11) (Fin 11) where
  cash := (-1825576783038706960013 / 1769340078000000000000)
  forward := 0
  first := ![
    0,
    0,
    0,
    0,
    (1567634288479 / 1000000000000),
    (-1567634288479 / 1000000000000),
    0,
    0,
    0,
    0,
    0]
  last := ![
    0,
    (-3207928909091 / 500000000000),
    (7399885090909 / 1000000000000),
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

def cost : ℚ := (-1794378342668971264283 / 1769340078000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : hedge.verify firstStrip lastStrip payout firstGrid.cell lastGrid.cell cost = true := by
  decide +kernel

def certified : TwoFixingHedge.Instance 11 12 (Fin 11) (Fin 11) :=
  ⟨firstGrid, lastGrid, firstStrip, lastStrip, payout, hedge, cost, accepted⟩

theorem witness_gap :
    0 ≤ cost - (-(September1530.Fixings12Autocall.lowLaw.price September1530.Fixings12Autocall.contract)) ∧ cost - (-(September1530.Fixings12Autocall.lowLaw.price September1530.Fixings12Autocall.contract)) ≤ (1 / 100000 : ℚ) := by
  rw [September1530.Fixings12Autocall.low_price]
  decide +kernel

end Lower

end Case094

namespace Case095

private def firstFixing : Fixing := { September1530.fixing1 with forward := (43316900 / 9921), discount := (9921 / 10000) }

private def lastFixing : Fixing := { September1530.fixing2 with forward := (21648600 / 4943), discount := (4943 / 5000) }

def contract : ThresholdPayoff := thresholdContract .memory firstFixing lastFixing

def firstStrip : FixingPutStrip (Fin 11) where
  strike := ![
    (386919 / 433169),
    (396840 / 433169),
    (406761 / 433169),
    (416682 / 433169),
    (426603 / 433169),
    (39684 / 39379),
    (446445 / 433169),
    (456366 / 433169),
    (466287 / 433169),
    (476208 / 433169),
    (486129 / 433169)]
  quote := ![
    ⟨some (1560 / 433169), some (1580 / 433169)⟩,
    ⟨some (2230 / 433169), some (2260 / 433169)⟩,
    ⟨some (3290 / 433169), some (3330 / 433169)⟩,
    ⟨some (4920 / 433169), some (4990 / 433169)⟩,
    ⟨some (10 / 583), some (7530 / 433169)⟩,
    ⟨some (11250 / 433169), some (11350 / 433169)⟩,
    ⟨some (16850 / 433169), some (16990 / 433169)⟩,
    ⟨some (24370 / 433169), some (24630 / 433169)⟩,
    ⟨some (33090 / 433169), some (33910 / 433169)⟩,
    ⟨some (42720 / 433169), some (3960 / 39379)⟩,
    ⟨some (52540 / 433169), some (53390 / 433169)⟩]

def lastStrip : FixingPutStrip (Fin 11) where
  strike := ![
    (64259 / 72162),
    (98860 / 108243),
    (202663 / 216486),
    (34601 / 36081),
    (212549 / 216486),
    (108746 / 108243),
    (24715 / 24054),
    (113689 / 108243),
    (232321 / 216486),
    (39544 / 36081),
    (242207 / 216486)]
  quote := ![
    ⟨some (1315 / 216486), some (35 / 5697)⟩,
    ⟨some (1765 / 216486), some (895 / 108243)⟩,
    ⟨some (1205 / 108243), some (1220 / 108243)⟩,
    ⟨some (1660 / 108243), some (560 / 36081)⟩,
    ⟨some (2305 / 108243), some (4645 / 216486)⟩,
    ⟨some (3205 / 108243), some (170 / 5697)⟩,
    ⟨some (8915 / 216486), some (2995 / 72162)⟩,
    ⟨some (12215 / 216486), some (2080 / 36081)⟩,
    ⟨some (16325 / 216486), some (16475 / 216486)⟩,
    ⟨some (10385 / 108243), some (3530 / 36081)⟩,
    ⟨some (1345 / 11394), some (12985 / 108243)⟩]

def firstGrid : RationalCutGrid 12 where
  cut := ![
    0,
    (386919 / 433169),
    (396840 / 433169),
    (406761 / 433169),
    (188499 / 196895),
    (416682 / 433169),
    (426603 / 433169),
    (39684 / 39379),
    (446445 / 433169),
    (456366 / 433169),
    (466287 / 433169),
    (476208 / 433169),
    (486129 / 433169)]
  zero := by decide +kernel
  increasing := by unfold StrictMono; decide +kernel

def lastGrid : RationalCutGrid 13 where
  cut := ![
    0,
    (64259 / 72162),
    (54373 / 60135),
    (98860 / 108243),
    (202663 / 216486),
    (54373 / 56970),
    (34601 / 36081),
    (212549 / 216486),
    (108746 / 108243),
    (24715 / 24054),
    (113689 / 108243),
    (232321 / 216486),
    (39544 / 36081),
    (242207 / 216486)]
  zero := by decide +kernel
  increasing := by unfold StrictMono; decide +kernel

namespace Upper

def payout : ThresholdPayoff := contract

def hedge : TwoFixingHedge (Fin 13) (Fin 11) (Fin 11) where
  cash := (9582522748923356786167 / 9377502413400000000000)
  forward := 0
  first := ![
    (-7 / 125000000000),
    (41 / 500000000000),
    0,
    (-671652323809 / 1000000000000),
    (111942053967 / 1000000000000),
    (-127776509271 / 100000000000),
    (297227392421 / 1000000000000),
    0,
    0,
    0,
    0]
  last := ![
    (721620000001 / 100000000000),
    (-5348361902023 / 500000000000),
    (2382146779541 / 500000000000),
    (-132328594743 / 62500000000),
    (409170757927 / 1000000000000),
    (-1 / 500000000000),
    (980537700297 / 1000000000000),
    0,
    (-1 / 500000000000),
    0,
    0]
  delta := ![
    (308049594021 / 200000000000),
    (385061992533 / 250000000000),
    (770123985067 / 500000000000),
    (385061992533 / 250000000000),
    (98053770029 / 100000000000),
    (980537700289 / 1000000000000),
    (980537700291 / 1000000000000),
    0,
    0,
    0,
    0,
    0,
    0]

def cost : ℚ := (9588307053323822068433 / 9377502413400000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : hedge.verify firstStrip lastStrip payout firstGrid.cell lastGrid.cell cost = true := by
  decide +kernel

def certified : TwoFixingHedge.Instance 12 13 (Fin 11) (Fin 11) :=
  ⟨firstGrid, lastGrid, firstStrip, lastStrip, payout, hedge, cost, accepted⟩

theorem witness_gap :
    0 ≤ cost - (September1530.Fixings12Memory.highLaw.price September1530.Fixings12Memory.contract) ∧ cost - (September1530.Fixings12Memory.highLaw.price September1530.Fixings12Memory.contract) ≤ (1 / 100000 : ℚ) := by
  rw [September1530.Fixings12Memory.high_price]
  decide +kernel

end Upper

namespace Lower

def payout : ThresholdPayoff := contract.scale (-1)

def hedge : TwoFixingHedge (Fin 13) (Fin 11) (Fin 11) where
  cash := (-18269818452728313278693 / 15629170689000000000000)
  forward := (32868220961 / 250000000000)
  first := ![
    (-32868220961 / 250000000000),
    0,
    0,
    (-773615464623 / 1000000000000),
    (81887778277 / 40000000000),
    (-1142106108457 / 1000000000000),
    0,
    0,
    0,
    0,
    0]
  last := ![
    (21023630621 / 200000000000),
    (-2915185195147 / 1000000000000),
    (1962783599307 / 500000000000),
    (-904497348467 / 500000000000),
    (1677521813089 / 1000000000000),
    (-1 / 1000000000000),
    0,
    0,
    0,
    0,
    (32868220961 / 250000000000)]
  delta := ![
    (32868220961 / 250000000000),
    0,
    0,
    0,
    0,
    (32868220961 / 250000000000),
    (32868220961 / 250000000000),
    (26294576769 / 200000000000),
    (32868220961 / 250000000000),
    (32868220961 / 250000000000),
    (32868220961 / 250000000000),
    (32868220961 / 250000000000),
    0]

def cost : ℚ := (-614271131439027601181 / 616940948250000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : hedge.verify firstStrip lastStrip payout firstGrid.cell lastGrid.cell cost = true := by
  decide +kernel

def certified : TwoFixingHedge.Instance 12 13 (Fin 11) (Fin 11) :=
  ⟨firstGrid, lastGrid, firstStrip, lastStrip, payout, hedge, cost, accepted⟩

theorem witness_gap :
    0 ≤ cost - (-(September1530.Fixings12Memory.lowLaw.price September1530.Fixings12Memory.contract)) ∧ cost - (-(September1530.Fixings12Memory.lowLaw.price September1530.Fixings12Memory.contract)) ≤ (1 / 100000 : ℚ) := by
  rw [September1530.Fixings12Memory.low_price]
  decide +kernel

end Lower

end Case095

namespace Case096

private def firstFixing : Fixing := { September1530.fixing1 with forward := (43316900 / 9921), discount := (9921 / 10000) }

private def lastFixing : Fixing := { September1530.fixing3 with forward := (4314890 / 977), discount := (977 / 1000) }

def contract : ThresholdPayoff := thresholdContract .autocall firstFixing lastFixing

def firstStrip : FixingPutStrip (Fin 11) where
  strike := ![
    (386919 / 433169),
    (396840 / 433169),
    (406761 / 433169),
    (416682 / 433169),
    (426603 / 433169),
    (39684 / 39379),
    (446445 / 433169),
    (456366 / 433169),
    (466287 / 433169),
    (476208 / 433169),
    (486129 / 433169)]
  quote := ![
    ⟨some (1560 / 433169), some (1580 / 433169)⟩,
    ⟨some (2230 / 433169), some (2260 / 433169)⟩,
    ⟨some (3290 / 433169), some (3330 / 433169)⟩,
    ⟨some (4920 / 433169), some (4990 / 433169)⟩,
    ⟨some (10 / 583), some (7530 / 433169)⟩,
    ⟨some (11250 / 433169), some (11350 / 433169)⟩,
    ⟨some (16850 / 433169), some (16990 / 433169)⟩,
    ⟨some (24370 / 433169), some (24630 / 433169)⟩,
    ⟨some (33090 / 433169), some (33910 / 433169)⟩,
    ⟨some (42720 / 433169), some (3960 / 39379)⟩,
    ⟨some (52540 / 433169), some (53390 / 433169)⟩]

def lastStrip : FixingPutStrip (Fin 11) where
  strike := ![
    (381030 / 431489),
    (390800 / 431489),
    (400570 / 431489),
    (410340 / 431489),
    (420110 / 431489),
    (429880 / 431489),
    (439650 / 431489),
    (449420 / 431489),
    (459190 / 431489),
    (468960 / 431489),
    (478730 / 431489)]
  quote := ![
    ⟨some (4860 / 431489), some (4940 / 431489)⟩,
    ⟨some (6070 / 431489), some (6150 / 431489)⟩,
    ⟨some (7620 / 431489), some (7730 / 431489)⟩,
    ⟨some (9620 / 431489), some (9750 / 431489)⟩,
    ⟨some (12190 / 431489), some (12320 / 431489)⟩,
    ⟨some (15470 / 431489), some (15630 / 431489)⟩,
    ⟨some (19690 / 431489), some (19880 / 431489)⟩,
    ⟨some (25000 / 431489), some (25350 / 431489)⟩,
    ⟨some (31650 / 431489), some (31980 / 431489)⟩,
    ⟨some (39190 / 431489), some (40010 / 431489)⟩,
    ⟨some (47880 / 431489), some (48710 / 431489)⟩]

def firstGrid : RationalCutGrid 11 where
  cut := ![
    0,
    (386919 / 433169),
    (396840 / 433169),
    (406761 / 433169),
    (416682 / 433169),
    (426603 / 433169),
    (39684 / 39379),
    (446445 / 433169),
    (456366 / 433169),
    (466287 / 433169),
    (476208 / 433169),
    (486129 / 433169)]
  zero := by decide +kernel
  increasing := by unfold StrictMono; decide +kernel

def lastGrid : RationalCutGrid 12 where
  cut := ![
    0,
    (381030 / 431489),
    (386892 / 431489),
    (390800 / 431489),
    (400570 / 431489),
    (410340 / 431489),
    (420110 / 431489),
    (429880 / 431489),
    (439650 / 431489),
    (449420 / 431489),
    (459190 / 431489),
    (468960 / 431489),
    (478730 / 431489)]
  zero := by decide +kernel
  increasing := by unfold StrictMono; decide +kernel

namespace Upper

def payout : ThresholdPayoff := contract

def hedge : TwoFixingHedge (Fin 12) (Fin 11) (Fin 11) where
  cash := (128973 / 125000)
  forward := 0
  first := ![
    0,
    0,
    0,
    0,
    0,
    (-511927 / 500000),
    0,
    0,
    0,
    0,
    0]
  last := ![
    (1261707 / 125000),
    (-7782257 / 500000),
    (1111751 / 250000),
    0,
    0,
    0,
    (62059 / 125000),
    (263691 / 500000),
    0,
    0,
    0]
  delta := ![
    (511927 / 500000),
    (511927 / 500000),
    (511927 / 500000),
    (511927 / 500000),
    (511927 / 500000),
    (511927 / 500000),
    0,
    0,
    0,
    0,
    0,
    0]

def cost : ℚ := (1228507940669 / 1186594750000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : hedge.verify firstStrip lastStrip payout firstGrid.cell lastGrid.cell cost = true := by
  decide +kernel

def certified : TwoFixingHedge.Instance 11 12 (Fin 11) (Fin 11) :=
  ⟨firstGrid, lastGrid, firstStrip, lastStrip, payout, hedge, cost, accepted⟩

theorem witness_gap :
    0 ≤ cost - (September1530.Fixings13Autocall.highLaw.price September1530.Fixings13Autocall.contract) ∧ cost - (September1530.Fixings13Autocall.highLaw.price September1530.Fixings13Autocall.contract) ≤ (1 / 100000 : ℚ) := by
  rw [September1530.Fixings13Autocall.high_price]
  decide +kernel

end Upper

namespace Lower

def payout : ThresholdPayoff := contract.scale (-1)

def hedge : TwoFixingHedge (Fin 12) (Fin 11) (Fin 11) where
  cash := (-96424165831621528101809 / 93453829320500000000000)
  forward := 0
  first := ![
    0,
    0,
    0,
    0,
    (255159725431 / 250000000000),
    (-255159725431 / 250000000000),
    0,
    0,
    0,
    0,
    0]
  last := ![
    0,
    (-1278776490909 / 200000000000),
    (7374539272727 / 1000000000000),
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

def cost : ℚ := (-1760428139153684113433 / 1763279798500000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : hedge.verify firstStrip lastStrip payout firstGrid.cell lastGrid.cell cost = true := by
  decide +kernel

def certified : TwoFixingHedge.Instance 11 12 (Fin 11) (Fin 11) :=
  ⟨firstGrid, lastGrid, firstStrip, lastStrip, payout, hedge, cost, accepted⟩

theorem witness_gap :
    0 ≤ cost - (-(September1530.Fixings13Autocall.lowLaw.price September1530.Fixings13Autocall.contract)) ∧ cost - (-(September1530.Fixings13Autocall.lowLaw.price September1530.Fixings13Autocall.contract)) ≤ (1 / 100000 : ℚ) := by
  rw [September1530.Fixings13Autocall.low_price]
  decide +kernel

end Lower

end Case096

namespace Case097

private def firstFixing : Fixing := { September1530.fixing1 with forward := (43316900 / 9921), discount := (9921 / 10000) }

private def lastFixing : Fixing := { September1530.fixing3 with forward := (4314890 / 977), discount := (977 / 1000) }

def contract : ThresholdPayoff := thresholdContract .memory firstFixing lastFixing

def firstStrip : FixingPutStrip (Fin 11) where
  strike := ![
    (386919 / 433169),
    (396840 / 433169),
    (406761 / 433169),
    (416682 / 433169),
    (426603 / 433169),
    (39684 / 39379),
    (446445 / 433169),
    (456366 / 433169),
    (466287 / 433169),
    (476208 / 433169),
    (486129 / 433169)]
  quote := ![
    ⟨some (1560 / 433169), some (1580 / 433169)⟩,
    ⟨some (2230 / 433169), some (2260 / 433169)⟩,
    ⟨some (3290 / 433169), some (3330 / 433169)⟩,
    ⟨some (4920 / 433169), some (4990 / 433169)⟩,
    ⟨some (10 / 583), some (7530 / 433169)⟩,
    ⟨some (11250 / 433169), some (11350 / 433169)⟩,
    ⟨some (16850 / 433169), some (16990 / 433169)⟩,
    ⟨some (24370 / 433169), some (24630 / 433169)⟩,
    ⟨some (33090 / 433169), some (33910 / 433169)⟩,
    ⟨some (42720 / 433169), some (3960 / 39379)⟩,
    ⟨some (52540 / 433169), some (53390 / 433169)⟩]

def lastStrip : FixingPutStrip (Fin 11) where
  strike := ![
    (381030 / 431489),
    (390800 / 431489),
    (400570 / 431489),
    (410340 / 431489),
    (420110 / 431489),
    (429880 / 431489),
    (439650 / 431489),
    (449420 / 431489),
    (459190 / 431489),
    (468960 / 431489),
    (478730 / 431489)]
  quote := ![
    ⟨some (4860 / 431489), some (4940 / 431489)⟩,
    ⟨some (6070 / 431489), some (6150 / 431489)⟩,
    ⟨some (7620 / 431489), some (7730 / 431489)⟩,
    ⟨some (9620 / 431489), some (9750 / 431489)⟩,
    ⟨some (12190 / 431489), some (12320 / 431489)⟩,
    ⟨some (15470 / 431489), some (15630 / 431489)⟩,
    ⟨some (19690 / 431489), some (19880 / 431489)⟩,
    ⟨some (25000 / 431489), some (25350 / 431489)⟩,
    ⟨some (31650 / 431489), some (31980 / 431489)⟩,
    ⟨some (39190 / 431489), some (40010 / 431489)⟩,
    ⟨some (47880 / 431489), some (48710 / 431489)⟩]

def firstGrid : RationalCutGrid 12 where
  cut := ![
    0,
    (386919 / 433169),
    (396840 / 433169),
    (406761 / 433169),
    (188499 / 196895),
    (416682 / 433169),
    (426603 / 433169),
    (39684 / 39379),
    (446445 / 433169),
    (456366 / 433169),
    (466287 / 433169),
    (476208 / 433169),
    (486129 / 433169)]
  zero := by decide +kernel
  increasing := by unfold StrictMono; decide +kernel

def lastGrid : RationalCutGrid 13 where
  cut := ![
    0,
    (381030 / 431489),
    (386892 / 431489),
    (390800 / 431489),
    (400570 / 431489),
    (408386 / 431489),
    (410340 / 431489),
    (420110 / 431489),
    (429880 / 431489),
    (439650 / 431489),
    (449420 / 431489),
    (459190 / 431489),
    (468960 / 431489),
    (478730 / 431489)]
  zero := by decide +kernel
  increasing := by unfold StrictMono; decide +kernel

namespace Upper

def payout : ThresholdPayoff := contract

def hedge : TwoFixingHedge (Fin 13) (Fin 11) (Fin 11) where
  cash := (38198804156383093358203 / 37381531728200000000000)
  forward := 0
  first := ![
    0,
    (-1 / 1000000000000),
    (-1 / 1000000000000),
    (-147064840671 / 250000000000),
    (49021613557 / 500000000000),
    (-68537990151 / 125000000000),
    (1 / 1000000000000),
    0,
    0,
    0,
    0]
  last := ![
    (674501917189 / 200000000000),
    (-2744569455007 / 500000000000),
    (86409963251 / 25000000000),
    (-1240839627179 / 500000000000),
    (593606127179 / 1000000000000),
    0,
    (1194827151 / 6250000000),
    (44641447131 / 125000000000),
    0,
    0,
    0]
  delta := ![
    (1038520056779 / 1000000000000),
    (1038520056779 / 1000000000000),
    (1038520056779 / 1000000000000),
    (519260028389 / 500000000000),
    (548303921207 / 1000000000000),
    (548303921207 / 1000000000000),
    (548303921207 / 1000000000000),
    0,
    0,
    0,
    0,
    0,
    0]

def cost : ℚ := (38030755821114830871733 / 37381531728200000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : hedge.verify firstStrip lastStrip payout firstGrid.cell lastGrid.cell cost = true := by
  decide +kernel

def certified : TwoFixingHedge.Instance 12 13 (Fin 11) (Fin 11) :=
  ⟨firstGrid, lastGrid, firstStrip, lastStrip, payout, hedge, cost, accepted⟩

theorem witness_gap :
    0 ≤ cost - (September1530.Fixings13Memory.highLaw.price September1530.Fixings13Memory.contract) ∧ cost - (September1530.Fixings13Memory.highLaw.price September1530.Fixings13Memory.contract) ≤ (1 / 100000 : ℚ) := by
  rw [September1530.Fixings13Memory.high_price]
  decide +kernel

end Upper

namespace Lower

def payout : ThresholdPayoff := contract.scale (-1)

def hedge : TwoFixingHedge (Fin 13) (Fin 11) (Fin 11) where
  cash := (-9959088230070493888873 / 8495802665500000000000)
  forward := (135534481231 / 1000000000000)
  first := ![
    (-135534481231 / 1000000000000),
    0,
    (1 / 1000000000000),
    (-757369075077 / 1000000000000),
    (1513338138499 / 1000000000000),
    (-155108645547 / 250000000000),
    (-1 / 1000000000000),
    (-1 / 500000000000),
    0,
    0,
    0]
  last := ![
    (8517865179 / 250000000000),
    (-87497569557 / 31250000000),
    (97051051613 / 25000000000),
    (-1775727112607 / 1000000000000),
    (13121541051 / 8000000000),
    0,
    (-1 / 1000000000000),
    (1 / 500000000000),
    0,
    0,
    (135534481231 / 1000000000000)]
  delta := ![
    (135534481231 / 1000000000000),
    0,
    0,
    0,
    0,
    (135534481231 / 1000000000000),
    (135534481231 / 1000000000000),
    (135534481233 / 1000000000000),
    (135534481231 / 1000000000000),
    (8470905077 / 62500000000),
    (8470905077 / 62500000000),
    (135534481233 / 1000000000000),
    0]

def cost : ℚ := (-36727696998332899418817 / 37381531728200000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : hedge.verify firstStrip lastStrip payout firstGrid.cell lastGrid.cell cost = true := by
  decide +kernel

def certified : TwoFixingHedge.Instance 12 13 (Fin 11) (Fin 11) :=
  ⟨firstGrid, lastGrid, firstStrip, lastStrip, payout, hedge, cost, accepted⟩

theorem witness_gap :
    0 ≤ cost - (-(September1530.Fixings13Memory.lowLaw.price September1530.Fixings13Memory.contract)) ∧ cost - (-(September1530.Fixings13Memory.lowLaw.price September1530.Fixings13Memory.contract)) ≤ (1 / 100000 : ℚ) := by
  rw [September1530.Fixings13Memory.low_price]
  decide +kernel

end Lower

end Case097

namespace Case098

private def firstFixing : Fixing := { September1530.fixing2 with forward := (21648600 / 4943), discount := (4943 / 5000) }

private def lastFixing : Fixing := { September1530.fixing3 with forward := (4314890 / 977), discount := (977 / 1000) }

def contract : ThresholdPayoff := thresholdContract .autocall firstFixing lastFixing

def firstStrip : FixingPutStrip (Fin 11) where
  strike := ![
    (64259 / 72162),
    (98860 / 108243),
    (202663 / 216486),
    (34601 / 36081),
    (212549 / 216486),
    (108746 / 108243),
    (24715 / 24054),
    (113689 / 108243),
    (232321 / 216486),
    (39544 / 36081),
    (242207 / 216486)]
  quote := ![
    ⟨some (1315 / 216486), some (35 / 5697)⟩,
    ⟨some (1765 / 216486), some (895 / 108243)⟩,
    ⟨some (1205 / 108243), some (1220 / 108243)⟩,
    ⟨some (1660 / 108243), some (560 / 36081)⟩,
    ⟨some (2305 / 108243), some (4645 / 216486)⟩,
    ⟨some (3205 / 108243), some (170 / 5697)⟩,
    ⟨some (8915 / 216486), some (2995 / 72162)⟩,
    ⟨some (12215 / 216486), some (2080 / 36081)⟩,
    ⟨some (16325 / 216486), some (16475 / 216486)⟩,
    ⟨some (10385 / 108243), some (3530 / 36081)⟩,
    ⟨some (1345 / 11394), some (12985 / 108243)⟩]

def lastStrip : FixingPutStrip (Fin 11) where
  strike := ![
    (381030 / 431489),
    (390800 / 431489),
    (400570 / 431489),
    (410340 / 431489),
    (420110 / 431489),
    (429880 / 431489),
    (439650 / 431489),
    (449420 / 431489),
    (459190 / 431489),
    (468960 / 431489),
    (478730 / 431489)]
  quote := ![
    ⟨some (4860 / 431489), some (4940 / 431489)⟩,
    ⟨some (6070 / 431489), some (6150 / 431489)⟩,
    ⟨some (7620 / 431489), some (7730 / 431489)⟩,
    ⟨some (9620 / 431489), some (9750 / 431489)⟩,
    ⟨some (12190 / 431489), some (12320 / 431489)⟩,
    ⟨some (15470 / 431489), some (15630 / 431489)⟩,
    ⟨some (19690 / 431489), some (19880 / 431489)⟩,
    ⟨some (25000 / 431489), some (25350 / 431489)⟩,
    ⟨some (31650 / 431489), some (31980 / 431489)⟩,
    ⟨some (39190 / 431489), some (40010 / 431489)⟩,
    ⟨some (47880 / 431489), some (48710 / 431489)⟩]

def firstGrid : RationalCutGrid 11 where
  cut := ![
    0,
    (64259 / 72162),
    (98860 / 108243),
    (202663 / 216486),
    (34601 / 36081),
    (212549 / 216486),
    (108746 / 108243),
    (24715 / 24054),
    (113689 / 108243),
    (232321 / 216486),
    (39544 / 36081),
    (242207 / 216486)]
  zero := by decide +kernel
  increasing := by unfold StrictMono; decide +kernel

def lastGrid : RationalCutGrid 12 where
  cut := ![
    0,
    (381030 / 431489),
    (386892 / 431489),
    (390800 / 431489),
    (400570 / 431489),
    (410340 / 431489),
    (420110 / 431489),
    (429880 / 431489),
    (439650 / 431489),
    (449420 / 431489),
    (459190 / 431489),
    (468960 / 431489),
    (478730 / 431489)]
  zero := by decide +kernel
  increasing := by unfold StrictMono; decide +kernel

namespace Upper

def payout : ThresholdPayoff := contract

def hedge : TwoFixingHedge (Fin 12) (Fin 11) (Fin 11) where
  cash := (64259 / 62500)
  forward := 0
  first := ![
    0,
    0,
    0,
    0,
    0,
    (-255847090909 / 250000000000),
    0,
    0,
    0,
    0,
    0]
  last := ![
    (2531097 / 250000),
    (-15606886909091 / 1000000000000),
    (891822109091 / 200000000000),
    0,
    0,
    0,
    (475052727273 / 1000000000000),
    (137083909091 / 250000000000),
    0,
    0,
    0]
  delta := ![
    (255847090909 / 250000000000),
    (255847090909 / 250000000000),
    (255847090909 / 250000000000),
    (255847090909 / 250000000000),
    (255847090909 / 250000000000),
    (255847090909 / 250000000000),
    0,
    0,
    0,
    0,
    0,
    0]

def cost : ℚ := (600277629893758929203 / 583820797837500000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : hedge.verify firstStrip lastStrip payout firstGrid.cell lastGrid.cell cost = true := by
  decide +kernel

def certified : TwoFixingHedge.Instance 11 12 (Fin 11) (Fin 11) :=
  ⟨firstGrid, lastGrid, firstStrip, lastStrip, payout, hedge, cost, accepted⟩

theorem witness_gap :
    0 ≤ cost - (September1530.Fixings23Autocall.highLaw.price September1530.Fixings23Autocall.contract) ∧ cost - (September1530.Fixings23Autocall.highLaw.price September1530.Fixings23Autocall.contract) ≤ (1 / 100000 : ℚ) := by
  rw [September1530.Fixings23Autocall.high_price]
  decide +kernel

end Upper

namespace Lower

def payout : ThresholdPayoff := contract.scale (-1)

def hedge : TwoFixingHedge (Fin 12) (Fin 11) (Fin 11) where
  cash := (-48020148029746957181621 / 46705663827000000000000)
  forward := 0
  first := ![
    0,
    0,
    0,
    0,
    (591602850091 / 500000000000),
    (-591602850091 / 500000000000),
    0,
    0,
    0,
    0,
    0]
  last := ![
    0,
    (-1278776490909 / 200000000000),
    (7374539272727 / 1000000000000),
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

def cost : ℚ := (-11625322947648173827069 / 11676415956750000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : hedge.verify firstStrip lastStrip payout firstGrid.cell lastGrid.cell cost = true := by
  decide +kernel

def certified : TwoFixingHedge.Instance 11 12 (Fin 11) (Fin 11) :=
  ⟨firstGrid, lastGrid, firstStrip, lastStrip, payout, hedge, cost, accepted⟩

theorem witness_gap :
    0 ≤ cost - (-(September1530.Fixings23Autocall.lowLaw.price September1530.Fixings23Autocall.contract)) ∧ cost - (-(September1530.Fixings23Autocall.lowLaw.price September1530.Fixings23Autocall.contract)) ≤ (1 / 100000 : ℚ) := by
  rw [September1530.Fixings23Autocall.low_price]
  decide +kernel

end Lower

end Case098

namespace Case099

private def firstFixing : Fixing := { September1530.fixing2 with forward := (21648600 / 4943), discount := (4943 / 5000) }

private def lastFixing : Fixing := { September1530.fixing3 with forward := (4314890 / 977), discount := (977 / 1000) }

def contract : ThresholdPayoff := thresholdContract .memory firstFixing lastFixing

def firstStrip : FixingPutStrip (Fin 11) where
  strike := ![
    (64259 / 72162),
    (98860 / 108243),
    (202663 / 216486),
    (34601 / 36081),
    (212549 / 216486),
    (108746 / 108243),
    (24715 / 24054),
    (113689 / 108243),
    (232321 / 216486),
    (39544 / 36081),
    (242207 / 216486)]
  quote := ![
    ⟨some (1315 / 216486), some (35 / 5697)⟩,
    ⟨some (1765 / 216486), some (895 / 108243)⟩,
    ⟨some (1205 / 108243), some (1220 / 108243)⟩,
    ⟨some (1660 / 108243), some (560 / 36081)⟩,
    ⟨some (2305 / 108243), some (4645 / 216486)⟩,
    ⟨some (3205 / 108243), some (170 / 5697)⟩,
    ⟨some (8915 / 216486), some (2995 / 72162)⟩,
    ⟨some (12215 / 216486), some (2080 / 36081)⟩,
    ⟨some (16325 / 216486), some (16475 / 216486)⟩,
    ⟨some (10385 / 108243), some (3530 / 36081)⟩,
    ⟨some (1345 / 11394), some (12985 / 108243)⟩]

def lastStrip : FixingPutStrip (Fin 11) where
  strike := ![
    (381030 / 431489),
    (390800 / 431489),
    (400570 / 431489),
    (410340 / 431489),
    (420110 / 431489),
    (429880 / 431489),
    (439650 / 431489),
    (449420 / 431489),
    (459190 / 431489),
    (468960 / 431489),
    (478730 / 431489)]
  quote := ![
    ⟨some (4860 / 431489), some (4940 / 431489)⟩,
    ⟨some (6070 / 431489), some (6150 / 431489)⟩,
    ⟨some (7620 / 431489), some (7730 / 431489)⟩,
    ⟨some (9620 / 431489), some (9750 / 431489)⟩,
    ⟨some (12190 / 431489), some (12320 / 431489)⟩,
    ⟨some (15470 / 431489), some (15630 / 431489)⟩,
    ⟨some (19690 / 431489), some (19880 / 431489)⟩,
    ⟨some (25000 / 431489), some (25350 / 431489)⟩,
    ⟨some (31650 / 431489), some (31980 / 431489)⟩,
    ⟨some (39190 / 431489), some (40010 / 431489)⟩,
    ⟨some (47880 / 431489), some (48710 / 431489)⟩]

def firstGrid : RationalCutGrid 12 where
  cut := ![
    0,
    (64259 / 72162),
    (98860 / 108243),
    (202663 / 216486),
    (54373 / 56970),
    (34601 / 36081),
    (212549 / 216486),
    (108746 / 108243),
    (24715 / 24054),
    (113689 / 108243),
    (232321 / 216486),
    (39544 / 36081),
    (242207 / 216486)]
  zero := by decide +kernel
  increasing := by unfold StrictMono; decide +kernel

def lastGrid : RationalCutGrid 13 where
  cut := ![
    0,
    (381030 / 431489),
    (386892 / 431489),
    (390800 / 431489),
    (400570 / 431489),
    (408386 / 431489),
    (410340 / 431489),
    (420110 / 431489),
    (429880 / 431489),
    (439650 / 431489),
    (449420 / 431489),
    (459190 / 431489),
    (468960 / 431489),
    (478730 / 431489)]
  zero := by decide +kernel
  increasing := by unfold StrictMono; decide +kernel

namespace Upper

def payout : ThresholdPayoff := contract

def hedge : TwoFixingHedge (Fin 13) (Fin 11) (Fin 11) where
  cash := (95116831674392625303763 / 93411327654000000000000)
  forward := 0
  first := ![
    (-1 / 1000000000000),
    (1 / 1000000000000),
    (419528261101 / 1000000000000),
    (-240076154801 / 250000000000),
    (160050769867 / 1000000000000),
    (-2013221861 / 3125000000),
    0,
    0,
    0,
    0,
    0]
  last := ![
    (4267698805479 / 1000000000000),
    (-6876701721399 / 1000000000000),
    (259621503297 / 62500000000),
    (-48185582261 / 15625000000),
    (13979767693 / 15625000000),
    0,
    (6699802201 / 25000000000),
    (9405972687 / 25000000000),
    0,
    0,
    0]
  delta := ![
    (204991316751 / 200000000000),
    (204991316751 / 200000000000),
    (204991316751 / 200000000000),
    (512478291877 / 500000000000),
    (2013221861 / 3125000000),
    (2013221861 / 3125000000),
    (2013221861 / 3125000000),
    0,
    0,
    0,
    0,
    0,
    0]

def cost : ℚ := (94382679246559405693513 / 93411327654000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : hedge.verify firstStrip lastStrip payout firstGrid.cell lastGrid.cell cost = true := by
  decide +kernel

def certified : TwoFixingHedge.Instance 12 13 (Fin 11) (Fin 11) :=
  ⟨firstGrid, lastGrid, firstStrip, lastStrip, payout, hedge, cost, accepted⟩

theorem witness_gap :
    0 ≤ cost - (September1530.Fixings23Memory.highLaw.price September1530.Fixings23Memory.contract) ∧ cost - (September1530.Fixings23Memory.highLaw.price September1530.Fixings23Memory.contract) ≤ (1 / 100000 : ℚ) := by
  rw [September1530.Fixings23Memory.high_price]
  decide +kernel

end Upper

namespace Lower

def payout : ThresholdPayoff := contract.scale (-1)

def hedge : TwoFixingHedge (Fin 13) (Fin 11) (Fin 11) where
  cash := (-220438601387999899 / 216486000000000000)
  forward := 0
  first := ![
    0,
    0,
    0,
    (-1298916000001 / 1000000000000),
    (518637914627 / 250000000000),
    (-775635658507 / 1000000000000),
    0,
    0,
    0,
    0,
    0]
  last := ![
    0,
    (-1470985227273 / 500000000000),
    (490328409091 / 125000000000),
    (-1294467 / 1000000),
    (1294467 / 1000000),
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

def cost : ℚ := (-983978208672617600977 / 1004422878000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : hedge.verify firstStrip lastStrip payout firstGrid.cell lastGrid.cell cost = true := by
  decide +kernel

def certified : TwoFixingHedge.Instance 12 13 (Fin 11) (Fin 11) :=
  ⟨firstGrid, lastGrid, firstStrip, lastStrip, payout, hedge, cost, accepted⟩

theorem witness_gap :
    0 ≤ cost - (-(September1530.Fixings23Memory.lowLaw.price September1530.Fixings23Memory.contract)) ∧ cost - (-(September1530.Fixings23Memory.lowLaw.price September1530.Fixings23Memory.contract)) ≤ (1 / 100000 : ℚ) := by
  rw [September1530.Fixings23Memory.low_price]
  decide +kernel

end Lower

end Case099

namespace Case100

private def firstFixing : Fixing := { September1530.fixing0 with forward := (86696500 / 19917), discount := (19917 / 20000) }

private def lastFixing : Fixing := { September1530.fixing2 with forward := (21648600 / 4943), discount := (4943 / 5000) }

def contract : ThresholdPayoff := thresholdContract .autocall firstFixing lastFixing

def firstStrip : FixingPutStrip (Fin 21) where
  strike := ![
    (776763 / 866965),
    (1573443 / 1733930),
    (159336 / 173393),
    (1613277 / 1733930),
    (816597 / 866965),
    (1653111 / 1733930),
    (836514 / 866965),
    (338589 / 346786),
    (856431 / 866965),
    (1732779 / 1733930),
    (79668 / 78815),
    (1772613 / 1733930),
    (179253 / 173393),
    (1812447 / 1733930),
    (916182 / 866965),
    (1852281 / 1733930),
    (936099 / 866965),
    (378423 / 346786),
    (956016 / 866965),
    (1931949 / 1733930),
    (975933 / 866965)]
  quote := ![
    ⟨some (232 / 173393), some (240 / 173393)⟩,
    ⟨some (288 / 173393), some (296 / 173393)⟩,
    ⟨some (364 / 173393), some (372 / 173393)⟩,
    ⟨some (468 / 173393), some (480 / 173393)⟩,
    ⟨some (56 / 15763), some (624 / 173393)⟩,
    ⟨some (820 / 173393), some (832 / 173393)⟩,
    ⟨some (1104 / 173393), some (1124 / 173393)⟩,
    ⟨some (1500 / 173393), some (1524 / 173393)⟩,
    ⟨some (2032 / 173393), some (2060 / 173393)⟩,
    ⟨some (2744 / 173393), some (252 / 15763)⟩,
    ⟨some (3676 / 173393), some (3716 / 173393)⟩,
    ⟨some (4876 / 173393), some (4920 / 173393)⟩,
    ⟨some (6164 / 173393), some (600 / 15763)⟩,
    ⟨some (7856 / 173393), some (752 / 15763)⟩,
    ⟨some (9760 / 173393), some (10088 / 173393)⟩,
    ⟨some (11688 / 173393), some (12024 / 173393)⟩,
    ⟨some (13668 / 173393), some (14000 / 173393)⟩,
    ⟨some (15648 / 173393), some (15984 / 173393)⟩,
    ⟨some (17628 / 173393), some (17964 / 173393)⟩,
    ⟨some (19616 / 173393), some (19952 / 173393)⟩,
    ⟨some (21608 / 173393), some (21948 / 173393)⟩]

def lastStrip : FixingPutStrip (Fin 21) where
  strike := ![
    (64259 / 72162),
    (390497 / 432972),
    (98860 / 108243),
    (14829 / 16036),
    (202663 / 216486),
    (410269 / 432972),
    (34601 / 36081),
    (420155 / 432972),
    (212549 / 216486),
    (143347 / 144324),
    (108746 / 108243),
    (439927 / 432972),
    (24715 / 24054),
    (449813 / 432972),
    (113689 / 108243),
    (153233 / 144324),
    (232321 / 216486),
    (24715 / 22788),
    (39544 / 36081),
    (479471 / 432972),
    (242207 / 216486)]
  quote := ![
    ⟨some (1315 / 216486), some (35 / 5697)⟩,
    ⟨some (40 / 5697), some (770 / 108243)⟩,
    ⟨some (1765 / 216486), some (895 / 108243)⟩,
    ⟨some (2065 / 216486), some (695 / 72162)⟩,
    ⟨some (1205 / 108243), some (1220 / 108243)⟩,
    ⟨some (2825 / 216486), some (2855 / 216486)⟩,
    ⟨some (1660 / 108243), some (560 / 36081)⟩,
    ⟨some (1960 / 108243), some (1975 / 108243)⟩,
    ⟨some (2305 / 108243), some (4645 / 216486)⟩,
    ⟨some (5435 / 216486), some (2740 / 108243)⟩,
    ⟨some (3205 / 108243), some (170 / 5697)⟩,
    ⟨some (140 / 4009), some (7625 / 216486)⟩,
    ⟨some (8915 / 216486), some (2995 / 72162)⟩,
    ⟨some (5245 / 108243), some (10555 / 216486)⟩,
    ⟨some (12215 / 216486), some (2080 / 36081)⟩,
    ⟨some (370 / 5697), some (7235 / 108243)⟩,
    ⟨some (16325 / 216486), some (16475 / 216486)⟩,
    ⟨some (9220 / 108243), some (18845 / 216486)⟩,
    ⟨some (10385 / 108243), some (3530 / 36081)⟩,
    ⟨some (11575 / 108243), some (620 / 5697)⟩,
    ⟨some (1345 / 11394), some (12985 / 108243)⟩]

def firstGrid : RationalCutGrid 21 where
  cut := ![
    0,
    (776763 / 866965),
    (1573443 / 1733930),
    (159336 / 173393),
    (1613277 / 1733930),
    (816597 / 866965),
    (1653111 / 1733930),
    (836514 / 866965),
    (338589 / 346786),
    (856431 / 866965),
    (1732779 / 1733930),
    (79668 / 78815),
    (1772613 / 1733930),
    (179253 / 173393),
    (1812447 / 1733930),
    (916182 / 866965),
    (1852281 / 1733930),
    (936099 / 866965),
    (378423 / 346786),
    (956016 / 866965),
    (1931949 / 1733930),
    (975933 / 866965)]
  zero := by decide +kernel
  increasing := by unfold StrictMono; decide +kernel

def lastGrid : RationalCutGrid 22 where
  cut := ![
    0,
    (64259 / 72162),
    (390497 / 432972),
    (54373 / 60135),
    (98860 / 108243),
    (14829 / 16036),
    (202663 / 216486),
    (410269 / 432972),
    (34601 / 36081),
    (420155 / 432972),
    (212549 / 216486),
    (143347 / 144324),
    (108746 / 108243),
    (439927 / 432972),
    (24715 / 24054),
    (449813 / 432972),
    (113689 / 108243),
    (153233 / 144324),
    (232321 / 216486),
    (24715 / 22788),
    (39544 / 36081),
    (479471 / 432972),
    (242207 / 216486)]
  zero := by decide +kernel
  increasing := by unfold StrictMono; decide +kernel

namespace Upper

def payout : ThresholdPayoff := contract

def hedge : TwoFixingHedge (Fin 22) (Fin 21) (Fin 21) where
  cash := (388766329083774515356789 / 375371569980000000000000)
  forward := 0
  first := ![
    (13 / 1000000000000),
    (-7 / 500000000000),
    (-1 / 50000000000),
    (1 / 50000000000),
    (23 / 1000000000000),
    (-11 / 500000000000),
    (-1 / 125000000000),
    (7 / 1000000000000),
    (1 / 250000000000),
    (7 / 500000000000),
    (-114000883057 / 100000000000),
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
    (13811116884427 / 1000000000000),
    (-3705028699327 / 250000000000),
    (1 / 31250000000),
    (23 / 1000000000000),
    (-37 / 1000000000000),
    (13 / 1000000000000),
    (-7 / 1000000000000),
    (1 / 62500000000),
    (-3 / 200000000000),
    (1 / 50000000000),
    (-19 / 1000000000000),
    (-27 / 1000000000000),
    (7 / 200000000000),
    (1140008830567 / 1000000000000),
    (-1 / 100000000000),
    0,
    (-7 / 1000000000000),
    0,
    0,
    0,
    0]
  delta := ![
    (142501103819 / 125000000000),
    (1140008830551 / 1000000000000),
    (1140008830551 / 1000000000000),
    (142501103819 / 125000000000),
    (285002207639 / 250000000000),
    (1140008830553 / 1000000000000),
    (142501103819 / 125000000000),
    (142501103819 / 125000000000),
    (1140008830551 / 1000000000000),
    (1140008830553 / 1000000000000),
    (1140008830557 / 1000000000000),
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

def cost : ℚ := (393348815881624326335479 / 375371569980000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : hedge.verify firstStrip lastStrip payout firstGrid.cell lastGrid.cell cost = true := by
  decide +kernel

def certified : TwoFixingHedge.Instance 21 22 (Fin 21) (Fin 21) :=
  ⟨firstGrid, lastGrid, firstStrip, lastStrip, payout, hedge, cost, accepted⟩

theorem reported_gap :
    0 ≤ cost - (35888660938238457 / 34248439189250000) ∧ cost - (35888660938238457 / 34248439189250000) ≤ (1 / 100000 : ℚ) := by
  decide +kernel

end Upper

namespace Lower

def payout : ThresholdPayoff := contract.scale (-1)

def hedge : TwoFixingHedge (Fin 22) (Fin 21) (Fin 21) where
  cash := (-388766329082364637449931 / 375371569980000000000000)
  forward := 0
  first := ![
    (-1 / 250000000000),
    (1 / 250000000000),
    (1 / 250000000000),
    (-7 / 1000000000000),
    (3 / 1000000000000),
    0,
    (-1 / 500000000000),
    (1 / 500000000000),
    0,
    (2786197505649 / 1000000000000),
    (-55723950113 / 20000000000),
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
    (739988509091 / 200000000000),
    (-22199655272729 / 1000000000000),
    (19483740000001 / 1000000000000),
    (-1 / 1000000000000),
    0,
    0,
    0,
    (1 / 500000000000),
    (-1 / 250000000000),
    (3 / 1000000000000),
    (-1 / 1000000000000),
    (1 / 1000000000000),
    (-1 / 500000000000),
    (1 / 1000000000000),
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

def cost : ℚ := (-383722939180969581217501 / 375371569980000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : hedge.verify firstStrip lastStrip payout firstGrid.cell lastGrid.cell cost = true := by
  decide +kernel

def certified : TwoFixingHedge.Instance 21 22 (Fin 21) (Fin 21) :=
  ⟨firstGrid, lastGrid, firstStrip, lastStrip, payout, hedge, cost, accepted⟩

theorem reported_gap :
    0 ≤ cost - (-622116308487957 / 608576521437500) ∧ cost - (-622116308487957 / 608576521437500) ≤ (1 / 100000 : ℚ) := by
  decide +kernel

end Lower

end Case100

namespace Case101

private def firstFixing : Fixing := { September1530.fixing0 with forward := (86696500 / 19917), discount := (19917 / 20000) }

private def lastFixing : Fixing := { September1530.fixing2 with forward := (21648600 / 4943), discount := (4943 / 5000) }

def contract : ThresholdPayoff := thresholdContract .autocall firstFixing lastFixing

def firstStrip : FixingPutStrip (Fin 6) where
  strike := ![
    (776763 / 866965),
    (816597 / 866965),
    (856431 / 866965),
    (179253 / 173393),
    (936099 / 866965),
    (975933 / 866965)]
  quote := ![
    ⟨some (232 / 173393), some (240 / 173393)⟩,
    ⟨some (56 / 15763), some (624 / 173393)⟩,
    ⟨some (2032 / 173393), some (2060 / 173393)⟩,
    ⟨some (6164 / 173393), some (600 / 15763)⟩,
    ⟨some (13668 / 173393), some (14000 / 173393)⟩,
    ⟨some (21608 / 173393), some (21948 / 173393)⟩]

def lastStrip : FixingPutStrip (Fin 6) where
  strike := ![
    (64259 / 72162),
    (202663 / 216486),
    (212549 / 216486),
    (24715 / 24054),
    (232321 / 216486),
    (242207 / 216486)]
  quote := ![
    ⟨some (1315 / 216486), some (35 / 5697)⟩,
    ⟨some (1205 / 108243), some (1220 / 108243)⟩,
    ⟨some (2305 / 108243), some (4645 / 216486)⟩,
    ⟨some (8915 / 216486), some (2995 / 72162)⟩,
    ⟨some (16325 / 216486), some (16475 / 216486)⟩,
    ⟨some (1345 / 11394), some (12985 / 108243)⟩]

def firstGrid : RationalCutGrid 7 where
  cut := ![
    0,
    (776763 / 866965),
    (816597 / 866965),
    (856431 / 866965),
    (79668 / 78815),
    (179253 / 173393),
    (936099 / 866965),
    (975933 / 866965)]
  zero := by decide +kernel
  increasing := by unfold StrictMono; decide +kernel

def lastGrid : RationalCutGrid 7 where
  cut := ![
    0,
    (64259 / 72162),
    (54373 / 60135),
    (202663 / 216486),
    (212549 / 216486),
    (24715 / 24054),
    (232321 / 216486),
    (242207 / 216486)]
  zero := by decide +kernel
  increasing := by unfold StrictMono; decide +kernel

namespace Upper

def payout : ThresholdPayoff := contract

def hedge : TwoFixingHedge (Fin 8) (Fin 6) (Fin 6) where
  cash := (258921 / 250000)
  forward := 0
  first := ![
    (-23063898529 / 40000000000),
    (256759987889 / 1000000000000),
    (-385139981833 / 500000000000),
    0,
    0,
    0]
  last := ![
    (-309428703353 / 500000000000),
    0,
    0,
    0,
    (256759987889 / 500000000000),
    0]
  delta := ![
    (542435961859 / 500000000000),
    (256759987889 / 500000000000),
    (256759987889 / 500000000000),
    (256759987889 / 500000000000),
    0,
    0,
    0,
    0]

def cost : ℚ := (2491834532551239199859 / 2346072312375000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : hedge.verify firstStrip lastStrip payout firstGrid.cell lastGrid.cell cost = true := by
  decide +kernel

def certified : TwoFixingHedge.Instance 7 7 (Fin 6) (Fin 6) :=
  ⟨firstGrid, lastGrid, firstStrip, lastStrip, payout, hedge, cost, accepted⟩

theorem reported_gap :
    0 ≤ cost - (6056647438498737431369 / 5702358555326852250000) ∧ cost - (6056647438498737431369 / 5702358555326852250000) ≤ (1 / 100000 : ℚ) := by
  decide +kernel

end Upper

namespace Lower

def payout : ThresholdPayoff := contract.scale (-1)

def hedge : TwoFixingHedge (Fin 8) (Fin 6) (Fin 6) where
  cash := (-89985316352371351834633 / 62561928330000000000000)
  forward := (375210852109 / 1000000000000)
  first := ![
    0,
    0,
    (375210852109 / 1000000000000),
    0,
    0,
    0]
  last := ![
    (-1510236915191 / 500000000000),
    (1791762747997 / 500000000000),
    0,
    0,
    (375210852109 / 1000000000000),
    0]
  delta := ![
    0,
    0,
    0,
    0,
    (375210852109 / 1000000000000),
    (375210852109 / 1000000000000),
    0,
    0]

def cost : ℚ := (-1433343003259373946977 / 1421862007500000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : hedge.verify firstStrip lastStrip payout firstGrid.cell lastGrid.cell cost = true := by
  decide +kernel

def certified : TwoFixingHedge.Instance 7 7 (Fin 6) (Fin 6) :=
  ⟨firstGrid, lastGrid, firstStrip, lastStrip, payout, hedge, cost, accepted⟩

theorem reported_gap :
    0 ≤ cost - (-807716403419525906597327 / 801246591564197135500000) ∧ cost - (-807716403419525906597327 / 801246591564197135500000) ≤ (1 / 100000 : ℚ) := by
  decide +kernel

end Lower

end Case101

end DufetelleMath.Examples.ArchivedSPXPrimal.SemiStatic.September1530
