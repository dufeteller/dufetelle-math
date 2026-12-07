import Examples.ArchivedSPXDual.Common
import Examples.ArchivedSPXPrimal.August1545
import DufetelleMath.MathematicalFinance.TwoFixingHedgeCertificate
import Mathlib.Data.Fin.VecNotation

/-! Generated from the exact V13 portfolio data at the August1545 snapshot. -/

namespace DufetelleMath.Examples.ArchivedSPXPrimal.SemiStatic.August1545

open MathematicalFinance DufetelleMath.MeasureTheory DufetelleMath.Optimization
open scoped BigOperators

namespace Case020

private def firstFixing : Fixing := { August1545.fixing0 with forward := (3523576 / 793), discount := (793 / 800) }

private def lastFixing : Fixing := { August1545.fixing1 with forward := (29343600 / 6583), discount := (19749 / 20000) }

def contract : ThresholdPayoff := thresholdContract .autocall firstFixing lastFixing

def firstStrip : FixingPutStrip (Fin 11) where
  strike := ![
    (773175 / 880894),
    (396500 / 440447),
    (812825 / 880894),
    (59475 / 62921),
    (852475 / 880894),
    (436150 / 440447),
    (892125 / 880894),
    (455975 / 440447),
    (931775 / 880894),
    (475800 / 440447),
    (138775 / 125842)]
  quote := ![
    ⟨some (1090 / 440447), some (160 / 62921)⟩,
    ⟨some (1550 / 440447), some (1580 / 440447)⟩,
    ⟨some (2260 / 440447), some (2300 / 440447)⟩,
    ⟨some (3380 / 440447), some (3420 / 440447)⟩,
    ⟨some (5070 / 440447), some (5130 / 440447)⟩,
    ⟨some (7670 / 440447), some (7760 / 440447)⟩,
    ⟨some (11770 / 440447), some (1700 / 62921)⟩,
    ⟨some (17830 / 440447), some (18300 / 440447)⟩,
    ⟨some (25990 / 440447), some (26580 / 440447)⟩,
    ⟨some (35290 / 440447), some (35930 / 440447)⟩,
    ⟨some (45030 / 440447), some (45680 / 440447)⟩]

def lastStrip : FixingPutStrip (Fin 11) where
  strike := ![
    (6583 / 7524),
    (65830 / 73359),
    (269903 / 293436),
    (46081 / 48906),
    (283069 / 293436),
    (6583 / 6669),
    (32915 / 32604),
    (151409 / 146718),
    (309401 / 293436),
    (26332 / 24453),
    (322567 / 293436)]
  quote := ![
    ⟨some (1075 / 220077), some (1090 / 220077)⟩,
    ⟨some (1415 / 220077), some (1435 / 220077)⟩,
    ⟨some (70 / 8151), some (1910 / 220077)⟩,
    ⟨some (2555 / 220077), some (235 / 20007)⟩,
    ⟨some (1165 / 73359), some (3530 / 220077)⟩,
    ⟨some (4825 / 220077), some (125 / 5643)⟩,
    ⟨some (2245 / 73359), some (755 / 24453)⟩,
    ⟨some (3145 / 73359), some (9520 / 220077)⟩,
    ⟨some (995 / 16929), some (400 / 6669)⟩,
    ⟨some (5735 / 73359), some (1945 / 24453)⟩,
    ⟨some (1150 / 11583), some (7390 / 73359)⟩]

def firstGrid : RationalCutGrid 11 where
  cut := ![
    0,
    (773175 / 880894),
    (396500 / 440447),
    (812825 / 880894),
    (59475 / 62921),
    (852475 / 880894),
    (436150 / 440447),
    (892125 / 880894),
    (455975 / 440447),
    (931775 / 880894),
    (475800 / 440447),
    (138775 / 125842)]
  zero := by decide +kernel
  increasing := by unfold StrictMono; decide +kernel

def lastGrid : RationalCutGrid 12 where
  cut := ![
    0,
    (6583 / 7524),
    (6583 / 7410),
    (65830 / 73359),
    (269903 / 293436),
    (46081 / 48906),
    (283069 / 293436),
    (6583 / 6669),
    (32915 / 32604),
    (151409 / 146718),
    (309401 / 293436),
    (26332 / 24453),
    (322567 / 293436)]
  zero := by decide +kernel
  increasing := by unfold StrictMono; decide +kernel

namespace Upper

def payout : ThresholdPayoff := contract

def hedge : TwoFixingHedge (Fin 12) (Fin 11) (Fin 11) where
  cash := (10309 / 10000)
  forward := 0
  first := ![
    0,
    0,
    0,
    0,
    0,
    (-54067 / 31250),
    (421109 / 625000),
    0,
    0,
    0,
    0]
  last := ![
    (5942079 / 625000),
    (-4621617 / 312500),
    (660231 / 156250),
    0,
    0,
    0,
    (660231 / 625000),
    0,
    0,
    0,
    0]
  delta := ![
    (660231 / 625000),
    (660231 / 625000),
    (660231 / 625000),
    (660231 / 625000),
    (660231 / 625000),
    (660231 / 625000),
    0,
    0,
    0,
    0,
    0,
    0]

def cost : ℚ := (114545189729 / 110111750000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : hedge.verify firstStrip lastStrip payout firstGrid.cell lastGrid.cell cost = true := by
  decide +kernel

def certified : TwoFixingHedge.Instance 11 12 (Fin 11) (Fin 11) :=
  ⟨firstGrid, lastGrid, firstStrip, lastStrip, payout, hedge, cost, accepted⟩

theorem witness_gap :
    0 ≤ cost - (August1545.Fixings01Autocall.highLaw.price August1545.Fixings01Autocall.contract) ∧ cost - (August1545.Fixings01Autocall.highLaw.price August1545.Fixings01Autocall.contract) ≤ (1 / 100000 : ℚ) := by
  rw [August1545.Fixings01Autocall.high_price]
  decide +kernel

end Upper

namespace Lower

def payout : ThresholdPayoff := contract.scale (-1)

def hedge : TwoFixingHedge (Fin 12) (Fin 11) (Fin 11) where
  cash := (-10309 / 10000)
  forward := 0
  first := ![
    0,
    0,
    0,
    0,
    (98714559029 / 62500000000),
    (-98714559029 / 62500000000),
    0,
    0,
    0,
    0,
    0]
  last := ![
    0,
    (-3261141 / 500000),
    (940329 / 125000),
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

def cost : ℚ := (-15392552096494763 / 15140365625000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : hedge.verify firstStrip lastStrip payout firstGrid.cell lastGrid.cell cost = true := by
  decide +kernel

def certified : TwoFixingHedge.Instance 11 12 (Fin 11) (Fin 11) :=
  ⟨firstGrid, lastGrid, firstStrip, lastStrip, payout, hedge, cost, accepted⟩

theorem witness_gap :
    0 ≤ cost - (-(August1545.Fixings01Autocall.lowLaw.price August1545.Fixings01Autocall.contract)) ∧ cost - (-(August1545.Fixings01Autocall.lowLaw.price August1545.Fixings01Autocall.contract)) ≤ (1 / 100000 : ℚ) := by
  rw [August1545.Fixings01Autocall.low_price]
  decide +kernel

end Lower

end Case020

namespace Case021

private def firstFixing : Fixing := { August1545.fixing0 with forward := (3523576 / 793), discount := (793 / 800) }

private def lastFixing : Fixing := { August1545.fixing1 with forward := (29343600 / 6583), discount := (19749 / 20000) }

def contract : ThresholdPayoff := thresholdContract .memory firstFixing lastFixing

def firstStrip : FixingPutStrip (Fin 11) where
  strike := ![
    (773175 / 880894),
    (396500 / 440447),
    (812825 / 880894),
    (59475 / 62921),
    (852475 / 880894),
    (436150 / 440447),
    (892125 / 880894),
    (455975 / 440447),
    (931775 / 880894),
    (475800 / 440447),
    (138775 / 125842)]
  quote := ![
    ⟨some (1090 / 440447), some (160 / 62921)⟩,
    ⟨some (1550 / 440447), some (1580 / 440447)⟩,
    ⟨some (2260 / 440447), some (2300 / 440447)⟩,
    ⟨some (3380 / 440447), some (3420 / 440447)⟩,
    ⟨some (5070 / 440447), some (5130 / 440447)⟩,
    ⟨some (7670 / 440447), some (7760 / 440447)⟩,
    ⟨some (11770 / 440447), some (1700 / 62921)⟩,
    ⟨some (17830 / 440447), some (18300 / 440447)⟩,
    ⟨some (25990 / 440447), some (26580 / 440447)⟩,
    ⟨some (35290 / 440447), some (35930 / 440447)⟩,
    ⟨some (45030 / 440447), some (45680 / 440447)⟩]

def lastStrip : FixingPutStrip (Fin 11) where
  strike := ![
    (6583 / 7524),
    (65830 / 73359),
    (269903 / 293436),
    (46081 / 48906),
    (283069 / 293436),
    (6583 / 6669),
    (32915 / 32604),
    (151409 / 146718),
    (309401 / 293436),
    (26332 / 24453),
    (322567 / 293436)]
  quote := ![
    ⟨some (1075 / 220077), some (1090 / 220077)⟩,
    ⟨some (1415 / 220077), some (1435 / 220077)⟩,
    ⟨some (70 / 8151), some (1910 / 220077)⟩,
    ⟨some (2555 / 220077), some (235 / 20007)⟩,
    ⟨some (1165 / 73359), some (3530 / 220077)⟩,
    ⟨some (4825 / 220077), some (125 / 5643)⟩,
    ⟨some (2245 / 73359), some (755 / 24453)⟩,
    ⟨some (3145 / 73359), some (9520 / 220077)⟩,
    ⟨some (995 / 16929), some (400 / 6669)⟩,
    ⟨some (5735 / 73359), some (1945 / 24453)⟩,
    ⟨some (1150 / 11583), some (7390 / 73359)⟩]

def firstGrid : RationalCutGrid 12 where
  cut := ![
    0,
    (773175 / 880894),
    (396500 / 440447),
    (812825 / 880894),
    (828685 / 880894),
    (59475 / 62921),
    (852475 / 880894),
    (436150 / 440447),
    (892125 / 880894),
    (455975 / 440447),
    (931775 / 880894),
    (475800 / 440447),
    (138775 / 125842)]
  zero := by decide +kernel
  increasing := by unfold StrictMono; decide +kernel

def lastGrid : RationalCutGrid 13 where
  cut := ![
    0,
    (6583 / 7524),
    (6583 / 7410),
    (65830 / 73359),
    (269903 / 293436),
    (6583 / 7020),
    (46081 / 48906),
    (283069 / 293436),
    (6583 / 6669),
    (32915 / 32604),
    (151409 / 146718),
    (309401 / 293436),
    (26332 / 24453),
    (322567 / 293436)]
  zero := by decide +kernel
  increasing := by unfold StrictMono; decide +kernel

namespace Upper

def payout : ThresholdPayoff := contract

def hedge : TwoFixingHedge (Fin 13) (Fin 11) (Fin 11) where
  cash := (131955493478445931658941 / 129243005892000000000000)
  forward := 0
  first := ![
    (1 / 500000000000),
    0,
    (-1 / 200000000000),
    (-136364313959 / 200000000000),
    (1136369283 / 10000000000),
    (-609913605647 / 500000000000),
    (712366095811 / 1000000000000),
    0,
    0,
    0,
    0]
  last := ![
    (2366380039341 / 1000000000000),
    (-4023377616753 / 1000000000000),
    (722045924453 / 250000000000),
    (-2156832471767 / 1000000000000),
    (104546308971 / 250000000000),
    0,
    (253730557741 / 500000000000),
    0,
    0,
    0,
    0]
  delta := ![
    (53782287849 / 50000000000),
    (53782287849 / 50000000000),
    (1075645756979 / 1000000000000),
    (1075645756979 / 1000000000000),
    (507461115483 / 1000000000000),
    (507461115483 / 1000000000000),
    (253730557741 / 500000000000),
    0,
    0,
    0,
    0,
    0,
    0]

def cost : ℚ := (44086368864541044303247 / 43081001964000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : hedge.verify firstStrip lastStrip payout firstGrid.cell lastGrid.cell cost = true := by
  decide +kernel

def certified : TwoFixingHedge.Instance 12 13 (Fin 11) (Fin 11) :=
  ⟨firstGrid, lastGrid, firstStrip, lastStrip, payout, hedge, cost, accepted⟩

theorem witness_gap :
    0 ≤ cost - (August1545.Fixings01Memory.highLaw.price August1545.Fixings01Memory.contract) ∧ cost - (August1545.Fixings01Memory.highLaw.price August1545.Fixings01Memory.contract) ≤ (1 / 100000 : ℚ) := by
  rw [August1545.Fixings01Memory.high_price]
  decide +kernel

end Upper

namespace Lower

def payout : ThresholdPayoff := contract.scale (-1)

def hedge : TwoFixingHedge (Fin 13) (Fin 11) (Fin 11) where
  cash := (-81679 / 80000)
  forward := 0
  first := ![
    0,
    0,
    0,
    (-1321341 / 1000000),
    (1234384654073 / 500000000000),
    (-573714154073 / 500000000000),
    0,
    0,
    0,
    0,
    0]
  last := ![
    0,
    (-60021 / 20000),
    (20007 / 5000),
    (-660231 / 500000),
    (660231 / 500000),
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

def cost : ℚ := (-121252859637927481 / 121122925000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : hedge.verify firstStrip lastStrip payout firstGrid.cell lastGrid.cell cost = true := by
  decide +kernel

def certified : TwoFixingHedge.Instance 12 13 (Fin 11) (Fin 11) :=
  ⟨firstGrid, lastGrid, firstStrip, lastStrip, payout, hedge, cost, accepted⟩

theorem witness_gap :
    0 ≤ cost - (-(August1545.Fixings01Memory.lowLaw.price August1545.Fixings01Memory.contract)) ∧ cost - (-(August1545.Fixings01Memory.lowLaw.price August1545.Fixings01Memory.contract)) ≤ (1 / 100000 : ℚ) := by
  rw [August1545.Fixings01Memory.low_price]
  decide +kernel

end Lower

end Case021

namespace Case022

private def firstFixing : Fixing := { August1545.fixing0 with forward := (3523576 / 793), discount := (793 / 800) }

private def lastFixing : Fixing := { August1545.fixing2 with forward := (14655000 / 3277), discount := (9831 / 10000) }

def contract : ThresholdPayoff := thresholdContract .autocall firstFixing lastFixing

def firstStrip : FixingPutStrip (Fin 11) where
  strike := ![
    (773175 / 880894),
    (396500 / 440447),
    (812825 / 880894),
    (59475 / 62921),
    (852475 / 880894),
    (436150 / 440447),
    (892125 / 880894),
    (455975 / 440447),
    (931775 / 880894),
    (475800 / 440447),
    (138775 / 125842)]
  quote := ![
    ⟨some (1090 / 440447), some (160 / 62921)⟩,
    ⟨some (1550 / 440447), some (1580 / 440447)⟩,
    ⟨some (2260 / 440447), some (2300 / 440447)⟩,
    ⟨some (3380 / 440447), some (3420 / 440447)⟩,
    ⟨some (5070 / 440447), some (5130 / 440447)⟩,
    ⟨some (7670 / 440447), some (7760 / 440447)⟩,
    ⟨some (11770 / 440447), some (1700 / 62921)⟩,
    ⟨some (17830 / 440447), some (18300 / 440447)⟩,
    ⟨some (25990 / 440447), some (26580 / 440447)⟩,
    ⟨some (35290 / 440447), some (35930 / 440447)⟩,
    ⟨some (45030 / 440447), some (45680 / 440447)⟩]

def lastStrip : FixingPutStrip (Fin 11) where
  strike := ![
    (42601 / 48850),
    (13108 / 14655),
    (134357 / 146550),
    (22939 / 24425),
    (140911 / 146550),
    (72094 / 73275),
    (9831 / 9770),
    (75371 / 73275),
    (154019 / 146550),
    (26216 / 24425),
    (160573 / 146550)]
  quote := ![
    ⟨some (107 / 14655), some (65 / 8793)⟩,
    ⟨some (406 / 43965), some (82 / 8793)⟩,
    ⟨some (517 / 43965), some (58 / 4885)⟩,
    ⟨some (74 / 4885), some (671 / 43965)⟩,
    ⟨some (96 / 4885), some (869 / 43965)⟩,
    ⟨some (226 / 8793), some (227 / 8793)⟩,
    ⟨some (496 / 14655), some (1499 / 43965)⟩,
    ⟨some (1978 / 43965), some (1993 / 43965)⟩,
    ⟨some (2618 / 43965), some (2639 / 43965)⟩,
    ⟨some (3398 / 43965), some (3421 / 43965)⟩,
    ⟨some (473 / 4885), some (4324 / 43965)⟩]

def firstGrid : RationalCutGrid 11 where
  cut := ![
    0,
    (773175 / 880894),
    (396500 / 440447),
    (812825 / 880894),
    (59475 / 62921),
    (852475 / 880894),
    (436150 / 440447),
    (892125 / 880894),
    (455975 / 440447),
    (931775 / 880894),
    (475800 / 440447),
    (138775 / 125842)]
  zero := by decide +kernel
  increasing := by unfold StrictMono; decide +kernel

def lastGrid : RationalCutGrid 12 where
  cut := ![
    0,
    (42601 / 48850),
    (108141 / 122125),
    (13108 / 14655),
    (134357 / 146550),
    (22939 / 24425),
    (140911 / 146550),
    (72094 / 73275),
    (9831 / 9770),
    (75371 / 73275),
    (154019 / 146550),
    (26216 / 24425),
    (160573 / 146550)]
  zero := by decide +kernel
  increasing := by unfold StrictMono; decide +kernel

namespace Upper

def payout : ThresholdPayoff := contract

def hedge : TwoFixingHedge (Fin 12) (Fin 11) (Fin 11) where
  cash := (10309 / 10000)
  forward := 0
  first := ![
    0,
    0,
    0,
    0,
    0,
    (-26183 / 15625),
    (77569 / 125000),
    0,
    0,
    0,
    0]
  last := ![
    (237411 / 25000),
    (-184653 / 12500),
    (26379 / 6250),
    0,
    0,
    0,
    (26379 / 25000),
    0,
    0,
    0,
    0]
  delta := ![
    (26379 / 25000),
    (26379 / 25000),
    (26379 / 25000),
    (26379 / 25000),
    (26379 / 25000),
    (26379 / 25000),
    0,
    0,
    0,
    0,
    0,
    0]

def cost : ℚ := (114335308211 / 110111750000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : hedge.verify firstStrip lastStrip payout firstGrid.cell lastGrid.cell cost = true := by
  decide +kernel

def certified : TwoFixingHedge.Instance 11 12 (Fin 11) (Fin 11) :=
  ⟨firstGrid, lastGrid, firstStrip, lastStrip, payout, hedge, cost, accepted⟩

theorem witness_gap :
    0 ≤ cost - (August1545.Fixings02Autocall.highLaw.price August1545.Fixings02Autocall.contract) ∧ cost - (August1545.Fixings02Autocall.highLaw.price August1545.Fixings02Autocall.contract) ≤ (1 / 100000 : ℚ) := by
  rw [August1545.Fixings02Autocall.high_price]
  decide +kernel

end Upper

namespace Lower

def payout : ThresholdPayoff := contract.scale (-1)

def hedge : TwoFixingHedge (Fin 12) (Fin 11) (Fin 11) where
  cash := (-33271012921266564586991 / 32273753925000000000000)
  forward := 0
  first := ![
    0,
    0,
    0,
    0,
    (21416943657 / 15625000000),
    (-21416943657 / 15625000000),
    0,
    0,
    0,
    0,
    0]
  last := ![
    0,
    (-1628703409091 / 250000000000),
    (3757009090909 / 500000000000),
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

def cost : ℚ := (-97765446221430686876153 / 96821261775000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : hedge.verify firstStrip lastStrip payout firstGrid.cell lastGrid.cell cost = true := by
  decide +kernel

def certified : TwoFixingHedge.Instance 11 12 (Fin 11) (Fin 11) :=
  ⟨firstGrid, lastGrid, firstStrip, lastStrip, payout, hedge, cost, accepted⟩

theorem witness_gap :
    0 ≤ cost - (-(August1545.Fixings02Autocall.lowLaw.price August1545.Fixings02Autocall.contract)) ∧ cost - (-(August1545.Fixings02Autocall.lowLaw.price August1545.Fixings02Autocall.contract)) ≤ (1 / 100000 : ℚ) := by
  rw [August1545.Fixings02Autocall.low_price]
  decide +kernel

end Lower

end Case022

namespace Case023

private def firstFixing : Fixing := { August1545.fixing0 with forward := (3523576 / 793), discount := (793 / 800) }

private def lastFixing : Fixing := { August1545.fixing2 with forward := (14655000 / 3277), discount := (9831 / 10000) }

def contract : ThresholdPayoff := thresholdContract .memory firstFixing lastFixing

def firstStrip : FixingPutStrip (Fin 11) where
  strike := ![
    (773175 / 880894),
    (396500 / 440447),
    (812825 / 880894),
    (59475 / 62921),
    (852475 / 880894),
    (436150 / 440447),
    (892125 / 880894),
    (455975 / 440447),
    (931775 / 880894),
    (475800 / 440447),
    (138775 / 125842)]
  quote := ![
    ⟨some (1090 / 440447), some (160 / 62921)⟩,
    ⟨some (1550 / 440447), some (1580 / 440447)⟩,
    ⟨some (2260 / 440447), some (2300 / 440447)⟩,
    ⟨some (3380 / 440447), some (3420 / 440447)⟩,
    ⟨some (5070 / 440447), some (5130 / 440447)⟩,
    ⟨some (7670 / 440447), some (7760 / 440447)⟩,
    ⟨some (11770 / 440447), some (1700 / 62921)⟩,
    ⟨some (17830 / 440447), some (18300 / 440447)⟩,
    ⟨some (25990 / 440447), some (26580 / 440447)⟩,
    ⟨some (35290 / 440447), some (35930 / 440447)⟩,
    ⟨some (45030 / 440447), some (45680 / 440447)⟩]

def lastStrip : FixingPutStrip (Fin 11) where
  strike := ![
    (42601 / 48850),
    (13108 / 14655),
    (134357 / 146550),
    (22939 / 24425),
    (140911 / 146550),
    (72094 / 73275),
    (9831 / 9770),
    (75371 / 73275),
    (154019 / 146550),
    (26216 / 24425),
    (160573 / 146550)]
  quote := ![
    ⟨some (107 / 14655), some (65 / 8793)⟩,
    ⟨some (406 / 43965), some (82 / 8793)⟩,
    ⟨some (517 / 43965), some (58 / 4885)⟩,
    ⟨some (74 / 4885), some (671 / 43965)⟩,
    ⟨some (96 / 4885), some (869 / 43965)⟩,
    ⟨some (226 / 8793), some (227 / 8793)⟩,
    ⟨some (496 / 14655), some (1499 / 43965)⟩,
    ⟨some (1978 / 43965), some (1993 / 43965)⟩,
    ⟨some (2618 / 43965), some (2639 / 43965)⟩,
    ⟨some (3398 / 43965), some (3421 / 43965)⟩,
    ⟨some (473 / 4885), some (4324 / 43965)⟩]

def firstGrid : RationalCutGrid 12 where
  cut := ![
    0,
    (773175 / 880894),
    (396500 / 440447),
    (812825 / 880894),
    (828685 / 880894),
    (59475 / 62921),
    (852475 / 880894),
    (436150 / 440447),
    (892125 / 880894),
    (455975 / 440447),
    (931775 / 880894),
    (475800 / 440447),
    (138775 / 125842)]
  zero := by decide +kernel
  increasing := by unfold StrictMono; decide +kernel

def lastGrid : RationalCutGrid 13 where
  cut := ![
    0,
    (42601 / 48850),
    (108141 / 122125),
    (13108 / 14655),
    (134357 / 146550),
    (684893 / 732750),
    (22939 / 24425),
    (140911 / 146550),
    (72094 / 73275),
    (9831 / 9770),
    (75371 / 73275),
    (154019 / 146550),
    (26216 / 24425),
    (160573 / 146550)]
  zero := by decide +kernel
  increasing := by unfold StrictMono; decide +kernel

namespace Upper

def payout : ThresholdPayoff := contract

def hedge : TwoFixingHedge (Fin 13) (Fin 11) (Fin 11) where
  cash := (81679 / 80000)
  forward := 0
  first := ![
    0,
    0,
    0,
    (-646029314517 / 1000000000000),
    (5383577621 / 50000000000),
    (-551148038307 / 500000000000),
    (28487045363 / 50000000000),
    0,
    0,
    0,
    0]
  last := ![
    (2594746524189 / 1000000000000),
    (-54727779637 / 12500000000),
    (61356236633 / 20000000000),
    (-462966461693 / 200000000000),
    (497941154233 / 1000000000000),
    0,
    (266277584677 / 500000000000),
    0,
    0,
    0,
    0]
  delta := ![
    (267728232863 / 250000000000),
    (267728232863 / 250000000000),
    (267728232863 / 250000000000),
    (267728232863 / 250000000000),
    (266277584677 / 500000000000),
    (266277584677 / 500000000000),
    (266277584677 / 500000000000),
    0,
    0,
    0,
    0,
    0,
    0]

def cost : ℚ := (9891159394076445050653 / 9682126177500000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : hedge.verify firstStrip lastStrip payout firstGrid.cell lastGrid.cell cost = true := by
  decide +kernel

def certified : TwoFixingHedge.Instance 12 13 (Fin 11) (Fin 11) :=
  ⟨firstGrid, lastGrid, firstStrip, lastStrip, payout, hedge, cost, accepted⟩

theorem witness_gap :
    0 ≤ cost - (August1545.Fixings02Memory.highLaw.price August1545.Fixings02Memory.contract) ∧ cost - (August1545.Fixings02Memory.highLaw.price August1545.Fixings02Memory.contract) ≤ (1 / 100000 : ℚ) := by
  rw [August1545.Fixings02Memory.high_price]
  decide +kernel

end Upper

namespace Lower

def payout : ThresholdPayoff := contract.scale (-1)

def hedge : TwoFixingHedge (Fin 13) (Fin 11) (Fin 11) where
  cash := (-77562359021245780490119 / 64547507850000000000000)
  forward := (26379 / 160000)
  first := ![
    0,
    0,
    0,
    (-1321341 / 1000000),
    (374309587607 / 250000000000),
    (-2757150107 / 250000000000),
    (1 / 1000000000000),
    (-1 / 1000000000000),
    0,
    0,
    0]
  last := ![
    0,
    (-749403409091 / 250000000000),
    (1998409090909 / 500000000000),
    (-329737499999 / 1000000000000),
    (26379 / 160000),
    0,
    0,
    0,
    0,
    0,
    (26379 / 160000)]
  delta := ![
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    (26379 / 160000),
    (26379 / 160000),
    (164868749999 / 1000000000000),
    (164868749999 / 1000000000000),
    (26379 / 160000),
    0]

def cost : ℚ := (-27536111507844759661171 / 27663217650000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : hedge.verify firstStrip lastStrip payout firstGrid.cell lastGrid.cell cost = true := by
  decide +kernel

def certified : TwoFixingHedge.Instance 12 13 (Fin 11) (Fin 11) :=
  ⟨firstGrid, lastGrid, firstStrip, lastStrip, payout, hedge, cost, accepted⟩

theorem witness_gap :
    0 ≤ cost - (-(August1545.Fixings02Memory.lowLaw.price August1545.Fixings02Memory.contract)) ∧ cost - (-(August1545.Fixings02Memory.lowLaw.price August1545.Fixings02Memory.contract)) ≤ (1 / 100000 : ℚ) := by
  rw [August1545.Fixings02Memory.low_price]
  decide +kernel

end Lower

end Case023

namespace Case024

private def firstFixing : Fixing := { August1545.fixing0 with forward := (3523576 / 793), discount := (793 / 800) }

private def lastFixing : Fixing := { August1545.fixing3 with forward := (21929950 / 4861), discount := (4861 / 5000) }

def contract : ThresholdPayoff := thresholdContract .autocall firstFixing lastFixing

def firstStrip : FixingPutStrip (Fin 11) where
  strike := ![
    (773175 / 880894),
    (396500 / 440447),
    (812825 / 880894),
    (59475 / 62921),
    (852475 / 880894),
    (436150 / 440447),
    (892125 / 880894),
    (455975 / 440447),
    (931775 / 880894),
    (475800 / 440447),
    (138775 / 125842)]
  quote := ![
    ⟨some (1090 / 440447), some (160 / 62921)⟩,
    ⟨some (1550 / 440447), some (1580 / 440447)⟩,
    ⟨some (2260 / 440447), some (2300 / 440447)⟩,
    ⟨some (3380 / 440447), some (3420 / 440447)⟩,
    ⟨some (5070 / 440447), some (5130 / 440447)⟩,
    ⟨some (7670 / 440447), some (7760 / 440447)⟩,
    ⟨some (11770 / 440447), some (1700 / 62921)⟩,
    ⟨some (17830 / 440447), some (18300 / 440447)⟩,
    ⟨some (25990 / 440447), some (26580 / 440447)⟩,
    ⟨some (35290 / 440447), some (35930 / 440447)⟩,
    ⟨some (45030 / 440447), some (45680 / 440447)⟩]

def lastStrip : FixingPutStrip (Fin 11) where
  strike := ![
    (379158 / 438599),
    (388880 / 438599),
    (398602 / 438599),
    (58332 / 62657),
    (418046 / 438599),
    (427768 / 438599),
    (437490 / 438599),
    (447212 / 438599),
    (456934 / 438599),
    (466656 / 438599),
    (9722 / 8951)]
  quote := ![
    ⟨some (750 / 62657), some (5300 / 438599)⟩,
    ⟨some (6340 / 438599), some (6390 / 438599)⟩,
    ⟨some (7680 / 438599), some (7750 / 438599)⟩,
    ⟨some (9360 / 438599), some (9420 / 438599)⟩,
    ⟨some (11460 / 438599), some (11520 / 438599)⟩,
    ⟨some (14080 / 438599), some (14150 / 438599)⟩,
    ⟨some (17370 / 438599), some (17440 / 438599)⟩,
    ⟨some (21500 / 438599), some (21620 / 438599)⟩,
    ⟨some (26640 / 438599), some (550 / 8951)⟩,
    ⟨some (32920 / 438599), some (33490 / 438599)⟩,
    ⟨some (40380 / 438599), some (41050 / 438599)⟩]

def firstGrid : RationalCutGrid 11 where
  cut := ![
    0,
    (773175 / 880894),
    (396500 / 440447),
    (812825 / 880894),
    (59475 / 62921),
    (852475 / 880894),
    (436150 / 440447),
    (892125 / 880894),
    (455975 / 440447),
    (931775 / 880894),
    (475800 / 440447),
    (138775 / 125842)]
  zero := by decide +kernel
  increasing := by unfold StrictMono; decide +kernel

def lastGrid : RationalCutGrid 12 where
  cut := ![
    0,
    (379158 / 438599),
    (1924956 / 2192995),
    (388880 / 438599),
    (398602 / 438599),
    (58332 / 62657),
    (418046 / 438599),
    (427768 / 438599),
    (437490 / 438599),
    (447212 / 438599),
    (456934 / 438599),
    (466656 / 438599),
    (9722 / 8951)]
  zero := by decide +kernel
  increasing := by unfold StrictMono; decide +kernel

namespace Upper

def payout : ThresholdPayoff := contract

def hedge : TwoFixingHedge (Fin 12) (Fin 11) (Fin 11) where
  cash := (3556229711036919613017 / 3449635959875000000000)
  forward := 0
  first := ![
    0,
    0,
    0,
    0,
    0,
    (-208211309091 / 200000000000),
    0,
    0,
    0,
    0,
    0]
  last := ![
    (1279761 / 125000),
    (-3947700590909 / 250000000000),
    (2255828909091 / 500000000000),
    0,
    0,
    0,
    (519909090909 / 1000000000000),
    (104229490909 / 200000000000),
    0,
    0,
    0]
  delta := ![
    (208211309091 / 200000000000),
    (208211309091 / 200000000000),
    (208211309091 / 200000000000),
    (208211309091 / 200000000000),
    (208211309091 / 200000000000),
    (208211309091 / 200000000000),
    0,
    0,
    0,
    0,
    0,
    0]

def cost : ℚ := (14272001020014964313603 / 13798543839500000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : hedge.verify firstStrip lastStrip payout firstGrid.cell lastGrid.cell cost = true := by
  decide +kernel

def certified : TwoFixingHedge.Instance 11 12 (Fin 11) (Fin 11) :=
  ⟨firstGrid, lastGrid, firstStrip, lastStrip, payout, hedge, cost, accepted⟩

theorem witness_gap :
    0 ≤ cost - (August1545.Fixings03Autocall.highLaw.price August1545.Fixings03Autocall.contract) ∧ cost - (August1545.Fixings03Autocall.highLaw.price August1545.Fixings03Autocall.contract) ≤ (1 / 100000 : ℚ) := by
  rw [August1545.Fixings03Autocall.high_price]
  decide +kernel

end Upper

namespace Lower

def payout : ThresholdPayoff := contract.scale (-1)

def hedge : TwoFixingHedge (Fin 12) (Fin 11) (Fin 11) where
  cash := (-7264908996799973 / 7047152000000000)
  forward := 0
  first := ![
    0,
    0,
    0,
    0,
    (169522662739 / 200000000000),
    (-169522662739 / 200000000000),
    0,
    0,
    0,
    0,
    0]
  last := ![
    0,
    (-6499239727273 / 1000000000000),
    (1874013909091 / 250000000000),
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

def cost : ℚ := (-11008818292533412549053 / 11038835071600000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : hedge.verify firstStrip lastStrip payout firstGrid.cell lastGrid.cell cost = true := by
  decide +kernel

def certified : TwoFixingHedge.Instance 11 12 (Fin 11) (Fin 11) :=
  ⟨firstGrid, lastGrid, firstStrip, lastStrip, payout, hedge, cost, accepted⟩

theorem witness_gap :
    0 ≤ cost - (-(August1545.Fixings03Autocall.lowLaw.price August1545.Fixings03Autocall.contract)) ∧ cost - (-(August1545.Fixings03Autocall.lowLaw.price August1545.Fixings03Autocall.contract)) ≤ (1 / 100000 : ℚ) := by
  rw [August1545.Fixings03Autocall.low_price]
  decide +kernel

end Lower

end Case024

namespace Case025

private def firstFixing : Fixing := { August1545.fixing0 with forward := (3523576 / 793), discount := (793 / 800) }

private def lastFixing : Fixing := { August1545.fixing3 with forward := (21929950 / 4861), discount := (4861 / 5000) }

def contract : ThresholdPayoff := thresholdContract .memory firstFixing lastFixing

def firstStrip : FixingPutStrip (Fin 11) where
  strike := ![
    (773175 / 880894),
    (396500 / 440447),
    (812825 / 880894),
    (59475 / 62921),
    (852475 / 880894),
    (436150 / 440447),
    (892125 / 880894),
    (455975 / 440447),
    (931775 / 880894),
    (475800 / 440447),
    (138775 / 125842)]
  quote := ![
    ⟨some (1090 / 440447), some (160 / 62921)⟩,
    ⟨some (1550 / 440447), some (1580 / 440447)⟩,
    ⟨some (2260 / 440447), some (2300 / 440447)⟩,
    ⟨some (3380 / 440447), some (3420 / 440447)⟩,
    ⟨some (5070 / 440447), some (5130 / 440447)⟩,
    ⟨some (7670 / 440447), some (7760 / 440447)⟩,
    ⟨some (11770 / 440447), some (1700 / 62921)⟩,
    ⟨some (17830 / 440447), some (18300 / 440447)⟩,
    ⟨some (25990 / 440447), some (26580 / 440447)⟩,
    ⟨some (35290 / 440447), some (35930 / 440447)⟩,
    ⟨some (45030 / 440447), some (45680 / 440447)⟩]

def lastStrip : FixingPutStrip (Fin 11) where
  strike := ![
    (379158 / 438599),
    (388880 / 438599),
    (398602 / 438599),
    (58332 / 62657),
    (418046 / 438599),
    (427768 / 438599),
    (437490 / 438599),
    (447212 / 438599),
    (456934 / 438599),
    (466656 / 438599),
    (9722 / 8951)]
  quote := ![
    ⟨some (750 / 62657), some (5300 / 438599)⟩,
    ⟨some (6340 / 438599), some (6390 / 438599)⟩,
    ⟨some (7680 / 438599), some (7750 / 438599)⟩,
    ⟨some (9360 / 438599), some (9420 / 438599)⟩,
    ⟨some (11460 / 438599), some (11520 / 438599)⟩,
    ⟨some (14080 / 438599), some (14150 / 438599)⟩,
    ⟨some (17370 / 438599), some (17440 / 438599)⟩,
    ⟨some (21500 / 438599), some (21620 / 438599)⟩,
    ⟨some (26640 / 438599), some (550 / 8951)⟩,
    ⟨some (32920 / 438599), some (33490 / 438599)⟩,
    ⟨some (40380 / 438599), some (41050 / 438599)⟩]

def firstGrid : RationalCutGrid 12 where
  cut := ![
    0,
    (773175 / 880894),
    (396500 / 440447),
    (812825 / 880894),
    (828685 / 880894),
    (59475 / 62921),
    (852475 / 880894),
    (436150 / 440447),
    (892125 / 880894),
    (455975 / 440447),
    (931775 / 880894),
    (475800 / 440447),
    (138775 / 125842)]
  zero := by decide +kernel
  increasing := by unfold StrictMono; decide +kernel

def lastGrid : RationalCutGrid 13 where
  cut := ![
    0,
    (379158 / 438599),
    (1924956 / 2192995),
    (388880 / 438599),
    (398602 / 438599),
    (2031898 / 2192995),
    (58332 / 62657),
    (418046 / 438599),
    (427768 / 438599),
    (437490 / 438599),
    (447212 / 438599),
    (456934 / 438599),
    (466656 / 438599),
    (9722 / 8951)]
  zero := by decide +kernel
  increasing := by unfold StrictMono; decide +kernel

namespace Upper

def payout : ThresholdPayoff := contract

def hedge : TwoFixingHedge (Fin 13) (Fin 11) (Fin 11) where
  cash := (140881407783321628779829 / 137985438395000000000000)
  forward := 0
  first := ![
    0,
    (94504083991 / 1000000000000),
    (-652323367919 / 1000000000000),
    (-48324313831 / 1000000000000),
    (1610810461 / 200000000000),
    (-470855666889 / 1000000000000),
    (-1 / 1000000000000),
    0,
    0,
    0,
    0]
  last := ![
    (1274724659303 / 500000000000),
    (-2114213489847 / 500000000000),
    (2852868244199 / 1000000000000),
    (-1973695500001 / 1000000000000),
    (1315797 / 4000000),
    0,
    (42002419233 / 250000000000),
    (151422994979 / 500000000000),
    0,
    0,
    0]
  delta := ![
    (133618151543 / 125000000000),
    (133618151543 / 125000000000),
    (133618151543 / 125000000000),
    (15972685263 / 31250000000),
    (47085566689 / 100000000000),
    (47085566689 / 100000000000),
    (47085566689 / 100000000000),
    0,
    0,
    0,
    0,
    0,
    0]

def cost : ℚ := (140431433080654628684029 / 137985438395000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : hedge.verify firstStrip lastStrip payout firstGrid.cell lastGrid.cell cost = true := by
  decide +kernel

def certified : TwoFixingHedge.Instance 12 13 (Fin 11) (Fin 11) :=
  ⟨firstGrid, lastGrid, firstStrip, lastStrip, payout, hedge, cost, accepted⟩

theorem witness_gap :
    0 ≤ cost - (August1545.Fixings03Memory.highLaw.price August1545.Fixings03Memory.contract) ∧ cost - (August1545.Fixings03Memory.highLaw.price August1545.Fixings03Memory.contract) ≤ (1 / 100000 : ℚ) := by
  rw [August1545.Fixings03Memory.high_price]
  decide +kernel

end Upper

namespace Lower

def payout : ThresholdPayoff := contract.scale (-1)

def hedge : TwoFixingHedge (Fin 13) (Fin 11) (Fin 11) where
  cash := (-283892098147 / 250000000000)
  forward := (52747046367 / 500000000000)
  first := ![
    0,
    0,
    0,
    (-1321341 / 1000000),
    (1321341 / 1000000),
    (52747046367 / 500000000000),
    0,
    0,
    0,
    0,
    0]
  last := ![
    0,
    (-2990447727273 / 1000000000000),
    (996815909091 / 250000000000),
    (-682832443597 / 1000000000000),
    (577338350863 / 1000000000000),
    0,
    0,
    0,
    0,
    0,
    (52747046367 / 500000000000)]
  delta := ![
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    (52747046367 / 500000000000),
    (52747046367 / 500000000000),
    (52747046367 / 500000000000),
    (52747046367 / 500000000000),
    (52747046367 / 500000000000),
    0]

def cost : ℚ := (-13595331046906560757433 / 13798543839500000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : hedge.verify firstStrip lastStrip payout firstGrid.cell lastGrid.cell cost = true := by
  decide +kernel

def certified : TwoFixingHedge.Instance 12 13 (Fin 11) (Fin 11) :=
  ⟨firstGrid, lastGrid, firstStrip, lastStrip, payout, hedge, cost, accepted⟩

theorem witness_gap :
    0 ≤ cost - (-(August1545.Fixings03Memory.lowLaw.price August1545.Fixings03Memory.contract)) ∧ cost - (-(August1545.Fixings03Memory.lowLaw.price August1545.Fixings03Memory.contract)) ≤ (1 / 100000 : ℚ) := by
  rw [August1545.Fixings03Memory.low_price]
  decide +kernel

end Lower

end Case025

namespace Case026

private def firstFixing : Fixing := { August1545.fixing1 with forward := (29343600 / 6583), discount := (19749 / 20000) }

private def lastFixing : Fixing := { August1545.fixing2 with forward := (14655000 / 3277), discount := (9831 / 10000) }

def contract : ThresholdPayoff := thresholdContract .autocall firstFixing lastFixing

def firstStrip : FixingPutStrip (Fin 11) where
  strike := ![
    (6583 / 7524),
    (65830 / 73359),
    (269903 / 293436),
    (46081 / 48906),
    (283069 / 293436),
    (6583 / 6669),
    (32915 / 32604),
    (151409 / 146718),
    (309401 / 293436),
    (26332 / 24453),
    (322567 / 293436)]
  quote := ![
    ⟨some (1075 / 220077), some (1090 / 220077)⟩,
    ⟨some (1415 / 220077), some (1435 / 220077)⟩,
    ⟨some (70 / 8151), some (1910 / 220077)⟩,
    ⟨some (2555 / 220077), some (235 / 20007)⟩,
    ⟨some (1165 / 73359), some (3530 / 220077)⟩,
    ⟨some (4825 / 220077), some (125 / 5643)⟩,
    ⟨some (2245 / 73359), some (755 / 24453)⟩,
    ⟨some (3145 / 73359), some (9520 / 220077)⟩,
    ⟨some (995 / 16929), some (400 / 6669)⟩,
    ⟨some (5735 / 73359), some (1945 / 24453)⟩,
    ⟨some (1150 / 11583), some (7390 / 73359)⟩]

def lastStrip : FixingPutStrip (Fin 11) where
  strike := ![
    (42601 / 48850),
    (13108 / 14655),
    (134357 / 146550),
    (22939 / 24425),
    (140911 / 146550),
    (72094 / 73275),
    (9831 / 9770),
    (75371 / 73275),
    (154019 / 146550),
    (26216 / 24425),
    (160573 / 146550)]
  quote := ![
    ⟨some (107 / 14655), some (65 / 8793)⟩,
    ⟨some (406 / 43965), some (82 / 8793)⟩,
    ⟨some (517 / 43965), some (58 / 4885)⟩,
    ⟨some (74 / 4885), some (671 / 43965)⟩,
    ⟨some (96 / 4885), some (869 / 43965)⟩,
    ⟨some (226 / 8793), some (227 / 8793)⟩,
    ⟨some (496 / 14655), some (1499 / 43965)⟩,
    ⟨some (1978 / 43965), some (1993 / 43965)⟩,
    ⟨some (2618 / 43965), some (2639 / 43965)⟩,
    ⟨some (3398 / 43965), some (3421 / 43965)⟩,
    ⟨some (473 / 4885), some (4324 / 43965)⟩]

def firstGrid : RationalCutGrid 11 where
  cut := ![
    0,
    (6583 / 7524),
    (65830 / 73359),
    (269903 / 293436),
    (46081 / 48906),
    (283069 / 293436),
    (6583 / 6669),
    (32915 / 32604),
    (151409 / 146718),
    (309401 / 293436),
    (26332 / 24453),
    (322567 / 293436)]
  zero := by decide +kernel
  increasing := by unfold StrictMono; decide +kernel

def lastGrid : RationalCutGrid 12 where
  cut := ![
    0,
    (42601 / 48850),
    (108141 / 122125),
    (13108 / 14655),
    (134357 / 146550),
    (22939 / 24425),
    (140911 / 146550),
    (72094 / 73275),
    (9831 / 9770),
    (75371 / 73275),
    (154019 / 146550),
    (26216 / 24425),
    (160573 / 146550)]
  zero := by decide +kernel
  increasing := by unfold StrictMono; decide +kernel

namespace Upper

def payout : ThresholdPayoff := contract

def hedge : TwoFixingHedge (Fin 12) (Fin 11) (Fin 11) where
  cash := (75249614700003277 / 73275000000000000)
  forward := 0
  first := ![
    0,
    0,
    0,
    0,
    0,
    (-43990132509 / 25000000000),
    (68146969163 / 200000000000),
    0,
    0,
    0,
    0]
  last := ![
    (26379 / 2000),
    (-4966046590909 / 250000000000),
    (2837740909091 / 500000000000),
    0,
    0,
    0,
    (283774090909 / 200000000000),
    0,
    0,
    0,
    0]
  delta := ![
    (283774090909 / 200000000000),
    (283774090909 / 200000000000),
    (283774090909 / 200000000000),
    (283774090909 / 200000000000),
    (283774090909 / 200000000000),
    (283774090909 / 200000000000),
    0,
    0,
    0,
    0,
    0,
    0]

def cost : ℚ := (614414753565387912607 / 597264525000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : hedge.verify firstStrip lastStrip payout firstGrid.cell lastGrid.cell cost = true := by
  decide +kernel

def certified : TwoFixingHedge.Instance 11 12 (Fin 11) (Fin 11) :=
  ⟨firstGrid, lastGrid, firstStrip, lastStrip, payout, hedge, cost, accepted⟩

theorem witness_gap :
    0 ≤ cost - (August1545.Fixings12Autocall.highLaw.price August1545.Fixings12Autocall.contract) ∧ cost - (August1545.Fixings12Autocall.highLaw.price August1545.Fixings12Autocall.contract) ≤ (1 / 100000 : ℚ) := by
  rw [August1545.Fixings12Autocall.high_price]
  decide +kernel

end Upper

namespace Lower

def payout : ThresholdPayoff := contract.scale (-1)

def hedge : TwoFixingHedge (Fin 12) (Fin 11) (Fin 11) where
  cash := (-7360315313032886212361 / 7167174300000000000000)
  forward := 0
  first := ![
    0,
    0,
    0,
    0,
    (1551203524229 / 1000000000000),
    (-1551203524229 / 1000000000000),
    0,
    0,
    0,
    0,
    0]
  last := ![
    0,
    (-1628703409091 / 250000000000),
    (3757009090909 / 500000000000),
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

def cost : ℚ := (-21652528655027516679863 / 21501522900000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : hedge.verify firstStrip lastStrip payout firstGrid.cell lastGrid.cell cost = true := by
  decide +kernel

def certified : TwoFixingHedge.Instance 11 12 (Fin 11) (Fin 11) :=
  ⟨firstGrid, lastGrid, firstStrip, lastStrip, payout, hedge, cost, accepted⟩

theorem witness_gap :
    0 ≤ cost - (-(August1545.Fixings12Autocall.lowLaw.price August1545.Fixings12Autocall.contract)) ∧ cost - (-(August1545.Fixings12Autocall.lowLaw.price August1545.Fixings12Autocall.contract)) ≤ (1 / 100000 : ℚ) := by
  rw [August1545.Fixings12Autocall.low_price]
  decide +kernel

end Lower

end Case026

namespace Case027

private def firstFixing : Fixing := { August1545.fixing1 with forward := (29343600 / 6583), discount := (19749 / 20000) }

private def lastFixing : Fixing := { August1545.fixing2 with forward := (14655000 / 3277), discount := (9831 / 10000) }

def contract : ThresholdPayoff := thresholdContract .memory firstFixing lastFixing

def firstStrip : FixingPutStrip (Fin 11) where
  strike := ![
    (6583 / 7524),
    (65830 / 73359),
    (269903 / 293436),
    (46081 / 48906),
    (283069 / 293436),
    (6583 / 6669),
    (32915 / 32604),
    (151409 / 146718),
    (309401 / 293436),
    (26332 / 24453),
    (322567 / 293436)]
  quote := ![
    ⟨some (1075 / 220077), some (1090 / 220077)⟩,
    ⟨some (1415 / 220077), some (1435 / 220077)⟩,
    ⟨some (70 / 8151), some (1910 / 220077)⟩,
    ⟨some (2555 / 220077), some (235 / 20007)⟩,
    ⟨some (1165 / 73359), some (3530 / 220077)⟩,
    ⟨some (4825 / 220077), some (125 / 5643)⟩,
    ⟨some (2245 / 73359), some (755 / 24453)⟩,
    ⟨some (3145 / 73359), some (9520 / 220077)⟩,
    ⟨some (995 / 16929), some (400 / 6669)⟩,
    ⟨some (5735 / 73359), some (1945 / 24453)⟩,
    ⟨some (1150 / 11583), some (7390 / 73359)⟩]

def lastStrip : FixingPutStrip (Fin 11) where
  strike := ![
    (42601 / 48850),
    (13108 / 14655),
    (134357 / 146550),
    (22939 / 24425),
    (140911 / 146550),
    (72094 / 73275),
    (9831 / 9770),
    (75371 / 73275),
    (154019 / 146550),
    (26216 / 24425),
    (160573 / 146550)]
  quote := ![
    ⟨some (107 / 14655), some (65 / 8793)⟩,
    ⟨some (406 / 43965), some (82 / 8793)⟩,
    ⟨some (517 / 43965), some (58 / 4885)⟩,
    ⟨some (74 / 4885), some (671 / 43965)⟩,
    ⟨some (96 / 4885), some (869 / 43965)⟩,
    ⟨some (226 / 8793), some (227 / 8793)⟩,
    ⟨some (496 / 14655), some (1499 / 43965)⟩,
    ⟨some (1978 / 43965), some (1993 / 43965)⟩,
    ⟨some (2618 / 43965), some (2639 / 43965)⟩,
    ⟨some (3398 / 43965), some (3421 / 43965)⟩,
    ⟨some (473 / 4885), some (4324 / 43965)⟩]

def firstGrid : RationalCutGrid 12 where
  cut := ![
    0,
    (6583 / 7524),
    (65830 / 73359),
    (269903 / 293436),
    (6583 / 7020),
    (46081 / 48906),
    (283069 / 293436),
    (6583 / 6669),
    (32915 / 32604),
    (151409 / 146718),
    (309401 / 293436),
    (26332 / 24453),
    (322567 / 293436)]
  zero := by decide +kernel
  increasing := by unfold StrictMono; decide +kernel

def lastGrid : RationalCutGrid 13 where
  cut := ![
    0,
    (42601 / 48850),
    (108141 / 122125),
    (13108 / 14655),
    (134357 / 146550),
    (684893 / 732750),
    (22939 / 24425),
    (140911 / 146550),
    (72094 / 73275),
    (9831 / 9770),
    (75371 / 73275),
    (154019 / 146550),
    (26216 / 24425),
    (160573 / 146550)]
  zero := by decide +kernel
  increasing := by unfold StrictMono; decide +kernel

namespace Upper

def payout : ThresholdPayoff := contract

def hedge : TwoFixingHedge (Fin 13) (Fin 11) (Fin 11) where
  cash := (149052121425003277 / 146550000000000000)
  forward := 0
  first := ![
    0,
    (1 / 1000000000000),
    (-1 / 1000000000000),
    (-680284304067 / 1000000000000),
    (56690358673 / 500000000000),
    (-1267007053869 / 1000000000000),
    (67800489499 / 250000000000),
    0,
    0,
    0,
    0]
  last := ![
    (7327500000001 / 1000000000000),
    (-434548853689 / 40000000000),
    (1210577630001 / 250000000000),
    (-1078915136513 / 500000000000),
    (209720068257 / 500000000000),
    0,
    (995805095873 / 1000000000000),
    0,
    0,
    0,
    0]
  delta := ![
    (312541736519 / 200000000000),
    (312541736519 / 200000000000),
    (312541736519 / 200000000000),
    (312541736519 / 200000000000),
    (995805095873 / 1000000000000),
    (995805095873 / 1000000000000),
    (995805095873 / 1000000000000),
    0,
    0,
    0,
    0,
    0,
    0]

def cost : ℚ := (10884956347534717838393 / 10750761450000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : hedge.verify firstStrip lastStrip payout firstGrid.cell lastGrid.cell cost = true := by
  decide +kernel

def certified : TwoFixingHedge.Instance 12 13 (Fin 11) (Fin 11) :=
  ⟨firstGrid, lastGrid, firstStrip, lastStrip, payout, hedge, cost, accepted⟩

theorem witness_gap :
    0 ≤ cost - (August1545.Fixings12Memory.highLaw.price August1545.Fixings12Memory.contract) ∧ cost - (August1545.Fixings12Memory.highLaw.price August1545.Fixings12Memory.contract) ≤ (1 / 100000 : ℚ) := by
  rw [August1545.Fixings12Memory.high_price]
  decide +kernel

end Upper

namespace Lower

def payout : ThresholdPayoff := contract.scale (-1)

def hedge : TwoFixingHedge (Fin 13) (Fin 11) (Fin 11) where
  cash := (-1822385762601861209609 / 1791793575000000000000)
  forward := 0
  first := ![
    0,
    0,
    0,
    (-660231 / 500000),
    (152575409141 / 62500000000),
    (-70046534141 / 62500000000),
    0,
    0,
    0,
    0,
    0]
  last := ![
    0,
    (-749403409091 / 250000000000),
    (1998409090909 / 500000000000),
    (-26379 / 20000),
    (26379 / 20000),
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

def cost : ℚ := (-5332138875163895409647 / 5375380725000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : hedge.verify firstStrip lastStrip payout firstGrid.cell lastGrid.cell cost = true := by
  decide +kernel

def certified : TwoFixingHedge.Instance 12 13 (Fin 11) (Fin 11) :=
  ⟨firstGrid, lastGrid, firstStrip, lastStrip, payout, hedge, cost, accepted⟩

theorem witness_gap :
    0 ≤ cost - (-(August1545.Fixings12Memory.lowLaw.price August1545.Fixings12Memory.contract)) ∧ cost - (-(August1545.Fixings12Memory.lowLaw.price August1545.Fixings12Memory.contract)) ≤ (1 / 100000 : ℚ) := by
  rw [August1545.Fixings12Memory.low_price]
  decide +kernel

end Lower

end Case027

namespace Case028

private def firstFixing : Fixing := { August1545.fixing1 with forward := (29343600 / 6583), discount := (19749 / 20000) }

private def lastFixing : Fixing := { August1545.fixing3 with forward := (21929950 / 4861), discount := (4861 / 5000) }

def contract : ThresholdPayoff := thresholdContract .autocall firstFixing lastFixing

def firstStrip : FixingPutStrip (Fin 11) where
  strike := ![
    (6583 / 7524),
    (65830 / 73359),
    (269903 / 293436),
    (46081 / 48906),
    (283069 / 293436),
    (6583 / 6669),
    (32915 / 32604),
    (151409 / 146718),
    (309401 / 293436),
    (26332 / 24453),
    (322567 / 293436)]
  quote := ![
    ⟨some (1075 / 220077), some (1090 / 220077)⟩,
    ⟨some (1415 / 220077), some (1435 / 220077)⟩,
    ⟨some (70 / 8151), some (1910 / 220077)⟩,
    ⟨some (2555 / 220077), some (235 / 20007)⟩,
    ⟨some (1165 / 73359), some (3530 / 220077)⟩,
    ⟨some (4825 / 220077), some (125 / 5643)⟩,
    ⟨some (2245 / 73359), some (755 / 24453)⟩,
    ⟨some (3145 / 73359), some (9520 / 220077)⟩,
    ⟨some (995 / 16929), some (400 / 6669)⟩,
    ⟨some (5735 / 73359), some (1945 / 24453)⟩,
    ⟨some (1150 / 11583), some (7390 / 73359)⟩]

def lastStrip : FixingPutStrip (Fin 11) where
  strike := ![
    (379158 / 438599),
    (388880 / 438599),
    (398602 / 438599),
    (58332 / 62657),
    (418046 / 438599),
    (427768 / 438599),
    (437490 / 438599),
    (447212 / 438599),
    (456934 / 438599),
    (466656 / 438599),
    (9722 / 8951)]
  quote := ![
    ⟨some (750 / 62657), some (5300 / 438599)⟩,
    ⟨some (6340 / 438599), some (6390 / 438599)⟩,
    ⟨some (7680 / 438599), some (7750 / 438599)⟩,
    ⟨some (9360 / 438599), some (9420 / 438599)⟩,
    ⟨some (11460 / 438599), some (11520 / 438599)⟩,
    ⟨some (14080 / 438599), some (14150 / 438599)⟩,
    ⟨some (17370 / 438599), some (17440 / 438599)⟩,
    ⟨some (21500 / 438599), some (21620 / 438599)⟩,
    ⟨some (26640 / 438599), some (550 / 8951)⟩,
    ⟨some (32920 / 438599), some (33490 / 438599)⟩,
    ⟨some (40380 / 438599), some (41050 / 438599)⟩]

def firstGrid : RationalCutGrid 11 where
  cut := ![
    0,
    (6583 / 7524),
    (65830 / 73359),
    (269903 / 293436),
    (46081 / 48906),
    (283069 / 293436),
    (6583 / 6669),
    (32915 / 32604),
    (151409 / 146718),
    (309401 / 293436),
    (26332 / 24453),
    (322567 / 293436)]
  zero := by decide +kernel
  increasing := by unfold StrictMono; decide +kernel

def lastGrid : RationalCutGrid 12 where
  cut := ![
    0,
    (379158 / 438599),
    (1924956 / 2192995),
    (388880 / 438599),
    (398602 / 438599),
    (58332 / 62657),
    (418046 / 438599),
    (427768 / 438599),
    (437490 / 438599),
    (447212 / 438599),
    (456934 / 438599),
    (466656 / 438599),
    (9722 / 8951)]
  zero := by decide +kernel
  increasing := by unfold StrictMono; decide +kernel

namespace Upper

def payout : ThresholdPayoff := contract

def hedge : TwoFixingHedge (Fin 12) (Fin 11) (Fin 11) where
  cash := (256737 / 250000)
  forward := 0
  first := ![
    0,
    0,
    0,
    0,
    0,
    (-260091 / 250000),
    0,
    0,
    0,
    0,
    0]
  last := ![
    (2570949 / 250000),
    (-247716 / 15625),
    (70776 / 15625),
    0,
    0,
    0,
    (122013 / 250000),
    (69039 / 125000),
    0,
    0,
    0]
  delta := ![
    (260091 / 250000),
    (260091 / 250000),
    (260091 / 250000),
    (260091 / 250000),
    (260091 / 250000),
    (260091 / 250000),
    0,
    0,
    0,
    0,
    0,
    0]

def cost : ℚ := (618698718479 / 603073625000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : hedge.verify firstStrip lastStrip payout firstGrid.cell lastGrid.cell cost = true := by
  decide +kernel

def certified : TwoFixingHedge.Instance 11 12 (Fin 11) (Fin 11) :=
  ⟨firstGrid, lastGrid, firstStrip, lastStrip, payout, hedge, cost, accepted⟩

theorem witness_gap :
    0 ≤ cost - (August1545.Fixings13Autocall.highLaw.price August1545.Fixings13Autocall.contract) ∧ cost - (August1545.Fixings13Autocall.highLaw.price August1545.Fixings13Autocall.contract) ≤ (1 / 100000 : ℚ) := by
  rw [August1545.Fixings13Autocall.high_price]
  decide +kernel

end Upper

namespace Lower

def payout : ThresholdPayoff := contract.scale (-1)

def hedge : TwoFixingHedge (Fin 12) (Fin 11) (Fin 11) where
  cash := (-256737 / 250000)
  forward := 0
  first := ![
    0,
    0,
    0,
    0,
    (513234407413 / 500000000000),
    (-513234407413 / 500000000000),
    0,
    0,
    0,
    0,
    0]
  last := ![
    0,
    (-6499239727273 / 1000000000000),
    (1874013909091 / 250000000000),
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

def cost : ℚ := (-738406204263914495219 / 742504247100000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : hedge.verify firstStrip lastStrip payout firstGrid.cell lastGrid.cell cost = true := by
  decide +kernel

def certified : TwoFixingHedge.Instance 11 12 (Fin 11) (Fin 11) :=
  ⟨firstGrid, lastGrid, firstStrip, lastStrip, payout, hedge, cost, accepted⟩

theorem witness_gap :
    0 ≤ cost - (-(August1545.Fixings13Autocall.lowLaw.price August1545.Fixings13Autocall.contract)) ∧ cost - (-(August1545.Fixings13Autocall.lowLaw.price August1545.Fixings13Autocall.contract)) ≤ (1 / 100000 : ℚ) := by
  rw [August1545.Fixings13Autocall.low_price]
  decide +kernel

end Lower

end Case028

namespace Case029

private def firstFixing : Fixing := { August1545.fixing1 with forward := (29343600 / 6583), discount := (19749 / 20000) }

private def lastFixing : Fixing := { August1545.fixing3 with forward := (21929950 / 4861), discount := (4861 / 5000) }

def contract : ThresholdPayoff := thresholdContract .memory firstFixing lastFixing

def firstStrip : FixingPutStrip (Fin 11) where
  strike := ![
    (6583 / 7524),
    (65830 / 73359),
    (269903 / 293436),
    (46081 / 48906),
    (283069 / 293436),
    (6583 / 6669),
    (32915 / 32604),
    (151409 / 146718),
    (309401 / 293436),
    (26332 / 24453),
    (322567 / 293436)]
  quote := ![
    ⟨some (1075 / 220077), some (1090 / 220077)⟩,
    ⟨some (1415 / 220077), some (1435 / 220077)⟩,
    ⟨some (70 / 8151), some (1910 / 220077)⟩,
    ⟨some (2555 / 220077), some (235 / 20007)⟩,
    ⟨some (1165 / 73359), some (3530 / 220077)⟩,
    ⟨some (4825 / 220077), some (125 / 5643)⟩,
    ⟨some (2245 / 73359), some (755 / 24453)⟩,
    ⟨some (3145 / 73359), some (9520 / 220077)⟩,
    ⟨some (995 / 16929), some (400 / 6669)⟩,
    ⟨some (5735 / 73359), some (1945 / 24453)⟩,
    ⟨some (1150 / 11583), some (7390 / 73359)⟩]

def lastStrip : FixingPutStrip (Fin 11) where
  strike := ![
    (379158 / 438599),
    (388880 / 438599),
    (398602 / 438599),
    (58332 / 62657),
    (418046 / 438599),
    (427768 / 438599),
    (437490 / 438599),
    (447212 / 438599),
    (456934 / 438599),
    (466656 / 438599),
    (9722 / 8951)]
  quote := ![
    ⟨some (750 / 62657), some (5300 / 438599)⟩,
    ⟨some (6340 / 438599), some (6390 / 438599)⟩,
    ⟨some (7680 / 438599), some (7750 / 438599)⟩,
    ⟨some (9360 / 438599), some (9420 / 438599)⟩,
    ⟨some (11460 / 438599), some (11520 / 438599)⟩,
    ⟨some (14080 / 438599), some (14150 / 438599)⟩,
    ⟨some (17370 / 438599), some (17440 / 438599)⟩,
    ⟨some (21500 / 438599), some (21620 / 438599)⟩,
    ⟨some (26640 / 438599), some (550 / 8951)⟩,
    ⟨some (32920 / 438599), some (33490 / 438599)⟩,
    ⟨some (40380 / 438599), some (41050 / 438599)⟩]

def firstGrid : RationalCutGrid 12 where
  cut := ![
    0,
    (6583 / 7524),
    (65830 / 73359),
    (269903 / 293436),
    (6583 / 7020),
    (46081 / 48906),
    (283069 / 293436),
    (6583 / 6669),
    (32915 / 32604),
    (151409 / 146718),
    (309401 / 293436),
    (26332 / 24453),
    (322567 / 293436)]
  zero := by decide +kernel
  increasing := by unfold StrictMono; decide +kernel

def lastGrid : RationalCutGrid 13 where
  cut := ![
    0,
    (379158 / 438599),
    (1924956 / 2192995),
    (388880 / 438599),
    (398602 / 438599),
    (2031898 / 2192995),
    (58332 / 62657),
    (418046 / 438599),
    (427768 / 438599),
    (437490 / 438599),
    (447212 / 438599),
    (456934 / 438599),
    (466656 / 438599),
    (9722 / 8951)]
  zero := by decide +kernel
  increasing := by unfold StrictMono; decide +kernel

namespace Upper

def payout : ThresholdPayoff := contract

def hedge : TwoFixingHedge (Fin 13) (Fin 11) (Fin 11) where
  cash := (130898108183128406527877 / 128700736164000000000000)
  forward := 0
  first := ![
    0,
    (1 / 500000000000),
    (357349079521 / 1000000000000),
    (-223304459151 / 250000000000),
    (148869639433 / 1000000000000),
    (-164053520561 / 250000000000),
    0,
    0,
    (1 / 1000000000000),
    0,
    0]
  last := ![
    (4247762140531 / 1000000000000),
    (-1373113342377 / 200000000000),
    (4186835415577 / 1000000000000),
    (-626938570587 / 200000000000),
    (909447926467 / 1000000000000),
    0,
    (67063168409 / 200000000000),
    (320898240199 / 1000000000000),
    0,
    0,
    0]
  delta := ![
    (1043213199891 / 1000000000000),
    (260803299973 / 250000000000),
    (260803299973 / 250000000000),
    (104321319989 / 100000000000),
    (164053520561 / 250000000000),
    (164053520561 / 250000000000),
    (164053520561 / 250000000000),
    0,
    0,
    0,
    0,
    0,
    0]

def cost : ℚ := (4285377355615667087501 / 4242881412000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : hedge.verify firstStrip lastStrip payout firstGrid.cell lastGrid.cell cost = true := by
  decide +kernel

def certified : TwoFixingHedge.Instance 12 13 (Fin 11) (Fin 11) :=
  ⟨firstGrid, lastGrid, firstStrip, lastStrip, payout, hedge, cost, accepted⟩

theorem witness_gap :
    0 ≤ cost - (August1545.Fixings13Memory.highLaw.price August1545.Fixings13Memory.contract) ∧ cost - (August1545.Fixings13Memory.highLaw.price August1545.Fixings13Memory.contract) ≤ (1 / 100000 : ℚ) := by
  rw [August1545.Fixings13Memory.high_price]
  decide +kernel

end Upper

namespace Lower

def payout : ThresholdPayoff := contract.scale (-1)

def hedge : TwoFixingHedge (Fin 13) (Fin 11) (Fin 11) where
  cash := (-1015568097297 / 1000000000000)
  forward := 0
  first := ![
    0,
    0,
    (-1 / 250000000000),
    (-660230999997 / 500000000000),
    (358757423157 / 250000000000),
    0,
    0,
    0,
    0,
    0,
    (-11456769263 / 100000000000)]
  last := ![
    0,
    (-2990447727273 / 1000000000000),
    (797452727273 / 200000000000),
    (-628390844223 / 1000000000000),
    (64227893949 / 125000000000),
    0,
    0,
    0,
    0,
    0,
    (11456769263 / 100000000000)]
  delta := ![
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    (11456769263 / 100000000000),
    (11456769263 / 100000000000),
    (11456769263 / 100000000000),
    (11456769263 / 100000000000),
    (11456769263 / 100000000000),
    0]

def cost : ℚ := (-94712759202820720501411 / 96525552123000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : hedge.verify firstStrip lastStrip payout firstGrid.cell lastGrid.cell cost = true := by
  decide +kernel

def certified : TwoFixingHedge.Instance 12 13 (Fin 11) (Fin 11) :=
  ⟨firstGrid, lastGrid, firstStrip, lastStrip, payout, hedge, cost, accepted⟩

theorem witness_gap :
    0 ≤ cost - (-(August1545.Fixings13Memory.lowLaw.price August1545.Fixings13Memory.contract)) ∧ cost - (-(August1545.Fixings13Memory.lowLaw.price August1545.Fixings13Memory.contract)) ≤ (1 / 100000 : ℚ) := by
  rw [August1545.Fixings13Memory.low_price]
  decide +kernel

end Lower

end Case029

namespace Case030

private def firstFixing : Fixing := { August1545.fixing2 with forward := (14655000 / 3277), discount := (9831 / 10000) }

private def lastFixing : Fixing := { August1545.fixing3 with forward := (21929950 / 4861), discount := (4861 / 5000) }

def contract : ThresholdPayoff := thresholdContract .autocall firstFixing lastFixing

def firstStrip : FixingPutStrip (Fin 11) where
  strike := ![
    (42601 / 48850),
    (13108 / 14655),
    (134357 / 146550),
    (22939 / 24425),
    (140911 / 146550),
    (72094 / 73275),
    (9831 / 9770),
    (75371 / 73275),
    (154019 / 146550),
    (26216 / 24425),
    (160573 / 146550)]
  quote := ![
    ⟨some (107 / 14655), some (65 / 8793)⟩,
    ⟨some (406 / 43965), some (82 / 8793)⟩,
    ⟨some (517 / 43965), some (58 / 4885)⟩,
    ⟨some (74 / 4885), some (671 / 43965)⟩,
    ⟨some (96 / 4885), some (869 / 43965)⟩,
    ⟨some (226 / 8793), some (227 / 8793)⟩,
    ⟨some (496 / 14655), some (1499 / 43965)⟩,
    ⟨some (1978 / 43965), some (1993 / 43965)⟩,
    ⟨some (2618 / 43965), some (2639 / 43965)⟩,
    ⟨some (3398 / 43965), some (3421 / 43965)⟩,
    ⟨some (473 / 4885), some (4324 / 43965)⟩]

def lastStrip : FixingPutStrip (Fin 11) where
  strike := ![
    (379158 / 438599),
    (388880 / 438599),
    (398602 / 438599),
    (58332 / 62657),
    (418046 / 438599),
    (427768 / 438599),
    (437490 / 438599),
    (447212 / 438599),
    (456934 / 438599),
    (466656 / 438599),
    (9722 / 8951)]
  quote := ![
    ⟨some (750 / 62657), some (5300 / 438599)⟩,
    ⟨some (6340 / 438599), some (6390 / 438599)⟩,
    ⟨some (7680 / 438599), some (7750 / 438599)⟩,
    ⟨some (9360 / 438599), some (9420 / 438599)⟩,
    ⟨some (11460 / 438599), some (11520 / 438599)⟩,
    ⟨some (14080 / 438599), some (14150 / 438599)⟩,
    ⟨some (17370 / 438599), some (17440 / 438599)⟩,
    ⟨some (21500 / 438599), some (21620 / 438599)⟩,
    ⟨some (26640 / 438599), some (550 / 8951)⟩,
    ⟨some (32920 / 438599), some (33490 / 438599)⟩,
    ⟨some (40380 / 438599), some (41050 / 438599)⟩]

def firstGrid : RationalCutGrid 11 where
  cut := ![
    0,
    (42601 / 48850),
    (13108 / 14655),
    (134357 / 146550),
    (22939 / 24425),
    (140911 / 146550),
    (72094 / 73275),
    (9831 / 9770),
    (75371 / 73275),
    (154019 / 146550),
    (26216 / 24425),
    (160573 / 146550)]
  zero := by decide +kernel
  increasing := by unfold StrictMono; decide +kernel

def lastGrid : RationalCutGrid 12 where
  cut := ![
    0,
    (379158 / 438599),
    (1924956 / 2192995),
    (388880 / 438599),
    (398602 / 438599),
    (58332 / 62657),
    (418046 / 438599),
    (427768 / 438599),
    (437490 / 438599),
    (447212 / 438599),
    (456934 / 438599),
    (466656 / 438599),
    (9722 / 8951)]
  zero := by decide +kernel
  increasing := by unfold StrictMono; decide +kernel

namespace Upper

def payout : ThresholdPayoff := contract

def hedge : TwoFixingHedge (Fin 12) (Fin 11) (Fin 11) where
  cash := (5476501983313561405623 / 5356390287500000000000)
  forward := 0
  first := ![
    0,
    0,
    0,
    0,
    0,
    (-1039172727273 / 1000000000000),
    0,
    0,
    0,
    0,
    0]
  last := ![
    (518121 / 50000),
    (-7981114909091 / 500000000000),
    (4560637090909 / 1000000000000),
    0,
    0,
    0,
    (86650690909 / 200000000000),
    (605919272727 / 1000000000000),
    0,
    0,
    0]
  delta := ![
    (1039172727273 / 1000000000000),
    (1039172727273 / 1000000000000),
    (1039172727273 / 1000000000000),
    (1039172727273 / 1000000000000),
    (1039172727273 / 1000000000000),
    (1039172727273 / 1000000000000),
    0,
    0,
    0,
    0,
    0,
    0]

def cost : ℚ := (16356471320050951612819 / 16069170862500000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : hedge.verify firstStrip lastStrip payout firstGrid.cell lastGrid.cell cost = true := by
  decide +kernel

def certified : TwoFixingHedge.Instance 11 12 (Fin 11) (Fin 11) :=
  ⟨firstGrid, lastGrid, firstStrip, lastStrip, payout, hedge, cost, accepted⟩

theorem witness_gap :
    0 ≤ cost - (August1545.Fixings23Autocall.highLaw.price August1545.Fixings23Autocall.contract) ∧ cost - (August1545.Fixings23Autocall.highLaw.price August1545.Fixings23Autocall.contract) ≤ (1 / 100000 : ℚ) := by
  rw [August1545.Fixings23Autocall.high_price]
  decide +kernel

end Upper

namespace Lower

def payout : ThresholdPayoff := contract.scale (-1)

def hedge : TwoFixingHedge (Fin 12) (Fin 11) (Fin 11) where
  cash := (-127803 / 125000)
  forward := 0
  first := ![
    0,
    0,
    0,
    0,
    (616073481843 / 500000000000),
    (-616073481843 / 500000000000),
    0,
    0,
    0,
    0,
    0]
  last := ![
    0,
    (-6499239727273 / 1000000000000),
    (1874013909091 / 250000000000),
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

def cost : ℚ := (-1061884467513304766103 / 1071278057500000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : hedge.verify firstStrip lastStrip payout firstGrid.cell lastGrid.cell cost = true := by
  decide +kernel

def certified : TwoFixingHedge.Instance 11 12 (Fin 11) (Fin 11) :=
  ⟨firstGrid, lastGrid, firstStrip, lastStrip, payout, hedge, cost, accepted⟩

theorem witness_gap :
    0 ≤ cost - (-(August1545.Fixings23Autocall.lowLaw.price August1545.Fixings23Autocall.contract)) ∧ cost - (-(August1545.Fixings23Autocall.lowLaw.price August1545.Fixings23Autocall.contract)) ≤ (1 / 100000 : ℚ) := by
  rw [August1545.Fixings23Autocall.low_price]
  decide +kernel

end Lower

end Case030

namespace Case031

private def firstFixing : Fixing := { August1545.fixing2 with forward := (14655000 / 3277), discount := (9831 / 10000) }

private def lastFixing : Fixing := { August1545.fixing3 with forward := (21929950 / 4861), discount := (4861 / 5000) }

def contract : ThresholdPayoff := thresholdContract .memory firstFixing lastFixing

def firstStrip : FixingPutStrip (Fin 11) where
  strike := ![
    (42601 / 48850),
    (13108 / 14655),
    (134357 / 146550),
    (22939 / 24425),
    (140911 / 146550),
    (72094 / 73275),
    (9831 / 9770),
    (75371 / 73275),
    (154019 / 146550),
    (26216 / 24425),
    (160573 / 146550)]
  quote := ![
    ⟨some (107 / 14655), some (65 / 8793)⟩,
    ⟨some (406 / 43965), some (82 / 8793)⟩,
    ⟨some (517 / 43965), some (58 / 4885)⟩,
    ⟨some (74 / 4885), some (671 / 43965)⟩,
    ⟨some (96 / 4885), some (869 / 43965)⟩,
    ⟨some (226 / 8793), some (227 / 8793)⟩,
    ⟨some (496 / 14655), some (1499 / 43965)⟩,
    ⟨some (1978 / 43965), some (1993 / 43965)⟩,
    ⟨some (2618 / 43965), some (2639 / 43965)⟩,
    ⟨some (3398 / 43965), some (3421 / 43965)⟩,
    ⟨some (473 / 4885), some (4324 / 43965)⟩]

def lastStrip : FixingPutStrip (Fin 11) where
  strike := ![
    (379158 / 438599),
    (388880 / 438599),
    (398602 / 438599),
    (58332 / 62657),
    (418046 / 438599),
    (427768 / 438599),
    (437490 / 438599),
    (447212 / 438599),
    (456934 / 438599),
    (466656 / 438599),
    (9722 / 8951)]
  quote := ![
    ⟨some (750 / 62657), some (5300 / 438599)⟩,
    ⟨some (6340 / 438599), some (6390 / 438599)⟩,
    ⟨some (7680 / 438599), some (7750 / 438599)⟩,
    ⟨some (9360 / 438599), some (9420 / 438599)⟩,
    ⟨some (11460 / 438599), some (11520 / 438599)⟩,
    ⟨some (14080 / 438599), some (14150 / 438599)⟩,
    ⟨some (17370 / 438599), some (17440 / 438599)⟩,
    ⟨some (21500 / 438599), some (21620 / 438599)⟩,
    ⟨some (26640 / 438599), some (550 / 8951)⟩,
    ⟨some (32920 / 438599), some (33490 / 438599)⟩,
    ⟨some (40380 / 438599), some (41050 / 438599)⟩]

def firstGrid : RationalCutGrid 12 where
  cut := ![
    0,
    (42601 / 48850),
    (13108 / 14655),
    (134357 / 146550),
    (684893 / 732750),
    (22939 / 24425),
    (140911 / 146550),
    (72094 / 73275),
    (9831 / 9770),
    (75371 / 73275),
    (154019 / 146550),
    (26216 / 24425),
    (160573 / 146550)]
  zero := by decide +kernel
  increasing := by unfold StrictMono; decide +kernel

def lastGrid : RationalCutGrid 13 where
  cut := ![
    0,
    (379158 / 438599),
    (1924956 / 2192995),
    (388880 / 438599),
    (398602 / 438599),
    (2031898 / 2192995),
    (58332 / 62657),
    (418046 / 438599),
    (427768 / 438599),
    (437490 / 438599),
    (447212 / 438599),
    (456934 / 438599),
    (466656 / 438599),
    (9722 / 8951)]
  zero := by decide +kernel
  increasing := by unfold StrictMono; decide +kernel

namespace Upper

def payout : ThresholdPayoff := contract

def hedge : TwoFixingHedge (Fin 13) (Fin 11) (Fin 11) where
  cash := (222061138603709023 / 219299500000000000)
  forward := 0
  first := ![
    0,
    0,
    (417440095609 / 1000000000000),
    (-965327055907 / 1000000000000),
    (160887842651 / 1000000000000),
    (-653941700133 / 1000000000000),
    0,
    0,
    0,
    0,
    0]
  last := ![
    (1099434839957 / 250000000000),
    (-3536176741973 / 500000000000),
    (849183470091 / 200000000000),
    (-3134692852941 / 1000000000000),
    (90944792647 / 100000000000),
    0,
    (57696566239 / 250000000000),
    (423155435177 / 1000000000000),
    0,
    0,
    0]
  delta := ![
    (52047040889 / 50000000000),
    (52047040889 / 50000000000),
    (52047040889 / 50000000000),
    (52047040889 / 50000000000),
    (653941700133 / 1000000000000),
    (653941700133 / 1000000000000),
    (653941700133 / 1000000000000),
    0,
    0,
    0,
    0,
    0,
    0]

def cost : ℚ := (773063146401997965923 / 771320201400000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : hedge.verify firstStrip lastStrip payout firstGrid.cell lastGrid.cell cost = true := by
  decide +kernel

def certified : TwoFixingHedge.Instance 12 13 (Fin 11) (Fin 11) :=
  ⟨firstGrid, lastGrid, firstStrip, lastStrip, payout, hedge, cost, accepted⟩

theorem witness_gap :
    0 ≤ cost - (August1545.Fixings23Memory.highLaw.price August1545.Fixings23Memory.contract) ∧ cost - (August1545.Fixings23Memory.highLaw.price August1545.Fixings23Memory.contract) ≤ (1 / 100000 : ℚ) := by
  rw [August1545.Fixings23Memory.high_price]
  decide +kernel

end Upper

namespace Lower

def payout : ThresholdPayoff := contract.scale (-1)

def hedge : TwoFixingHedge (Fin 13) (Fin 11) (Fin 11) where
  cash := (-24732584024999761 / 24425000000000000)
  forward := 0
  first := ![
    0,
    0,
    0,
    (-26379 / 20000),
    (1067909894721 / 500000000000),
    (-408434894721 / 500000000000),
    0,
    0,
    0,
    0,
    0]
  last := ![
    0,
    (-2990447727273 / 1000000000000),
    (996815909091 / 250000000000),
    (-1315797 / 1000000),
    (1315797 / 1000000),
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

def cost : ℚ := (-10473297520123162433249 / 10712780575000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : hedge.verify firstStrip lastStrip payout firstGrid.cell lastGrid.cell cost = true := by
  decide +kernel

def certified : TwoFixingHedge.Instance 12 13 (Fin 11) (Fin 11) :=
  ⟨firstGrid, lastGrid, firstStrip, lastStrip, payout, hedge, cost, accepted⟩

theorem witness_gap :
    0 ≤ cost - (-(August1545.Fixings23Memory.lowLaw.price August1545.Fixings23Memory.contract)) ∧ cost - (-(August1545.Fixings23Memory.lowLaw.price August1545.Fixings23Memory.contract)) ≤ (1 / 100000 : ℚ) := by
  rw [August1545.Fixings23Memory.low_price]
  decide +kernel

end Lower

end Case031

namespace Case032

private def firstFixing : Fixing := { August1545.fixing0 with forward := (3523576 / 793), discount := (793 / 800) }

private def lastFixing : Fixing := { August1545.fixing2 with forward := (14655000 / 3277), discount := (9831 / 10000) }

def contract : ThresholdPayoff := thresholdContract .autocall firstFixing lastFixing

def firstStrip : FixingPutStrip (Fin 21) where
  strike := ![
    (773175 / 880894),
    (1566175 / 1761788),
    (396500 / 440447),
    (1605825 / 1761788),
    (812825 / 880894),
    (1645475 / 1761788),
    (59475 / 62921),
    (1685125 / 1761788),
    (852475 / 880894),
    (1724775 / 1761788),
    (436150 / 440447),
    (1764425 / 1761788),
    (892125 / 880894),
    (257725 / 251684),
    (455975 / 440447),
    (1843725 / 1761788),
    (931775 / 880894),
    (1883375 / 1761788),
    (475800 / 440447),
    (1923025 / 1761788),
    (138775 / 125842)]
  quote := ![
    ⟨some (1090 / 440447), some (160 / 62921)⟩,
    ⟨some (1300 / 440447), some (1320 / 440447)⟩,
    ⟨some (1550 / 440447), some (1580 / 440447)⟩,
    ⟨some (1870 / 440447), some (1900 / 440447)⟩,
    ⟨some (2260 / 440447), some (2300 / 440447)⟩,
    ⟨some (2760 / 440447), some (400 / 62921)⟩,
    ⟨some (3380 / 440447), some (3420 / 440447)⟩,
    ⟨some (4120 / 440447), some (4190 / 440447)⟩,
    ⟨some (5070 / 440447), some (5130 / 440447)⟩,
    ⟨some (890 / 62921), some (900 / 62921)⟩,
    ⟨some (7670 / 440447), some (7760 / 440447)⟩,
    ⟨some (9480 / 440447), some (1370 / 62921)⟩,
    ⟨some (11770 / 440447), some (1700 / 62921)⟩,
    ⟨some (14610 / 440447), some (14740 / 440447)⟩,
    ⟨some (17830 / 440447), some (18300 / 440447)⟩,
    ⟨some (21710 / 440447), some (22250 / 440447)⟩,
    ⟨some (25990 / 440447), some (26580 / 440447)⟩,
    ⟨some (30550 / 440447), some (31170 / 440447)⟩,
    ⟨some (35290 / 440447), some (35930 / 440447)⟩,
    ⟨some (40130 / 440447), some (40780 / 440447)⟩,
    ⟨some (45030 / 440447), some (45680 / 440447)⟩]

def lastStrip : FixingPutStrip (Fin 21) where
  strike := ![
    (42601 / 48850),
    (258883 / 293100),
    (13108 / 14655),
    (88479 / 97700),
    (134357 / 146550),
    (271991 / 293100),
    (22939 / 24425),
    (55709 / 58620),
    (140911 / 146550),
    (95033 / 97700),
    (72094 / 73275),
    (291653 / 293100),
    (9831 / 9770),
    (298207 / 293100),
    (75371 / 73275),
    (101587 / 97700),
    (154019 / 146550),
    (62263 / 58620),
    (26216 / 24425),
    (317869 / 293100),
    (160573 / 146550)]
  quote := ![
    ⟨some (107 / 14655), some (65 / 8793)⟩,
    ⟨some (361 / 43965), some (364 / 43965)⟩,
    ⟨some (406 / 43965), some (82 / 8793)⟩,
    ⟨some (457 / 43965), some (154 / 14655)⟩,
    ⟨some (517 / 43965), some (58 / 4885)⟩,
    ⟨some (586 / 43965), some (197 / 14655)⟩,
    ⟨some (74 / 4885), some (671 / 43965)⟩,
    ⟨some (757 / 43965), some (763 / 43965)⟩,
    ⟨some (96 / 4885), some (869 / 43965)⟩,
    ⟨some (986 / 43965), some (331 / 14655)⟩,
    ⟨some (226 / 8793), some (227 / 8793)⟩,
    ⟨some (144 / 4885), some (434 / 14655)⟩,
    ⟨some (496 / 14655), some (1499 / 43965)⟩,
    ⟨some (343 / 8793), some (1726 / 43965)⟩,
    ⟨some (1978 / 43965), some (1993 / 43965)⟩,
    ⟨some (2281 / 43965), some (2294 / 43965)⟩,
    ⟨some (2618 / 43965), some (2639 / 43965)⟩,
    ⟨some (331 / 4885), some (3031 / 43965)⟩,
    ⟨some (3398 / 43965), some (3421 / 43965)⟩,
    ⟨some (3806 / 43965), some (3871 / 43965)⟩,
    ⟨some (473 / 4885), some (4324 / 43965)⟩]

def firstGrid : RationalCutGrid 21 where
  cut := ![
    0,
    (773175 / 880894),
    (1566175 / 1761788),
    (396500 / 440447),
    (1605825 / 1761788),
    (812825 / 880894),
    (1645475 / 1761788),
    (59475 / 62921),
    (1685125 / 1761788),
    (852475 / 880894),
    (1724775 / 1761788),
    (436150 / 440447),
    (1764425 / 1761788),
    (892125 / 880894),
    (257725 / 251684),
    (455975 / 440447),
    (1843725 / 1761788),
    (931775 / 880894),
    (1883375 / 1761788),
    (475800 / 440447),
    (1923025 / 1761788),
    (138775 / 125842)]
  zero := by decide +kernel
  increasing := by unfold StrictMono; decide +kernel

def lastGrid : RationalCutGrid 22 where
  cut := ![
    0,
    (42601 / 48850),
    (258883 / 293100),
    (108141 / 122125),
    (13108 / 14655),
    (88479 / 97700),
    (134357 / 146550),
    (271991 / 293100),
    (22939 / 24425),
    (55709 / 58620),
    (140911 / 146550),
    (95033 / 97700),
    (72094 / 73275),
    (291653 / 293100),
    (9831 / 9770),
    (298207 / 293100),
    (75371 / 73275),
    (101587 / 97700),
    (154019 / 146550),
    (62263 / 58620),
    (26216 / 24425),
    (317869 / 293100),
    (160573 / 146550)]
  zero := by decide +kernel
  increasing := by unfold StrictMono; decide +kernel

namespace Upper

def payout : ThresholdPayoff := contract

def hedge : TwoFixingHedge (Fin 22) (Fin 21) (Fin 21) where
  cash := (66542025842627474437681 / 64547507850000000000000)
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
    (-1 / 1000000000000),
    (1 / 500000000000),
    (-2296264000001 / 1000000000000),
    (77569 / 62500),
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
    (5803380000001 / 500000000000),
    (-12661920000001 / 1000000000000),
    (-1 / 500000000000),
    0,
    0,
    (1 / 1000000000000),
    (-1 / 1000000000000),
    (1 / 1000000000000),
    0,
    0,
    (-1 / 500000000000),
    (3 / 1000000000000),
    (1055159999999 / 1000000000000),
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0]
  delta := ![
    (26379 / 25000),
    (26379 / 25000),
    (26379 / 25000),
    (26379 / 25000),
    (26379 / 25000),
    (26379 / 25000),
    (26379 / 25000),
    (26379 / 25000),
    (26379 / 25000),
    (26379 / 25000),
    (1055160000001 / 1000000000000),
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

def cost : ℚ := (66854664277864711985561 / 64547507850000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : hedge.verify firstStrip lastStrip payout firstGrid.cell lastGrid.cell cost = true := by
  decide +kernel

def certified : TwoFixingHedge.Instance 21 22 (Fin 21) (Fin 21) :=
  ⟨firstGrid, lastGrid, firstStrip, lastStrip, payout, hedge, cost, accepted⟩

theorem reported_gap :
    0 ≤ cost - (114047533739 / 110111750000) ∧ cost - (114047533739 / 110111750000) ≤ (1 / 100000 : ℚ) := by
  decide +kernel

end Upper

namespace Lower

def payout : ThresholdPayoff := contract.scale (-1)

def hedge : TwoFixingHedge (Fin 22) (Fin 21) (Fin 21) where
  cash := (-133084051685067701692783 / 129095015700000000000000)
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
    (21416943657 / 7812500000),
    (-21416943657 / 7812500000),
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
    (1558759090909 / 1000000000000),
    (-1870510909091 / 200000000000),
    0,
    (8793 / 1000),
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

def cost : ℚ := (-130682727040091218418183 / 129095015700000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : hedge.verify firstStrip lastStrip payout firstGrid.cell lastGrid.cell cost = true := by
  decide +kernel

def certified : TwoFixingHedge.Instance 21 22 (Fin 21) (Fin 21) :=
  ⟨firstGrid, lastGrid, firstStrip, lastStrip, payout, hedge, cost, accepted⟩

theorem reported_gap :
    0 ≤ cost - (-4967039322479011 / 4906692951875000) ∧ cost - (-4967039322479011 / 4906692951875000) ≤ (1 / 100000 : ℚ) := by
  decide +kernel

end Lower

end Case032

namespace Case033

private def firstFixing : Fixing := { August1545.fixing0 with forward := (3523576 / 793), discount := (793 / 800) }

private def lastFixing : Fixing := { August1545.fixing2 with forward := (14655000 / 3277), discount := (9831 / 10000) }

def contract : ThresholdPayoff := thresholdContract .autocall firstFixing lastFixing

def firstStrip : FixingPutStrip (Fin 6) where
  strike := ![
    (773175 / 880894),
    (812825 / 880894),
    (852475 / 880894),
    (892125 / 880894),
    (931775 / 880894),
    (138775 / 125842)]
  quote := ![
    ⟨some (1090 / 440447), some (160 / 62921)⟩,
    ⟨some (2260 / 440447), some (2300 / 440447)⟩,
    ⟨some (5070 / 440447), some (5130 / 440447)⟩,
    ⟨some (11770 / 440447), some (1700 / 62921)⟩,
    ⟨some (25990 / 440447), some (26580 / 440447)⟩,
    ⟨some (45030 / 440447), some (45680 / 440447)⟩]

def lastStrip : FixingPutStrip (Fin 6) where
  strike := ![
    (42601 / 48850),
    (134357 / 146550),
    (140911 / 146550),
    (9831 / 9770),
    (154019 / 146550),
    (160573 / 146550)]
  quote := ![
    ⟨some (107 / 14655), some (65 / 8793)⟩,
    ⟨some (517 / 43965), some (58 / 4885)⟩,
    ⟨some (96 / 4885), some (869 / 43965)⟩,
    ⟨some (496 / 14655), some (1499 / 43965)⟩,
    ⟨some (2618 / 43965), some (2639 / 43965)⟩,
    ⟨some (473 / 4885), some (4324 / 43965)⟩]

def firstGrid : RationalCutGrid 7 where
  cut := ![
    0,
    (773175 / 880894),
    (812825 / 880894),
    (852475 / 880894),
    (436150 / 440447),
    (892125 / 880894),
    (931775 / 880894),
    (138775 / 125842)]
  zero := by decide +kernel
  increasing := by unfold StrictMono; decide +kernel

def lastGrid : RationalCutGrid 7 where
  cut := ![
    0,
    (42601 / 48850),
    (108141 / 122125),
    (134357 / 146550),
    (140911 / 146550),
    (9831 / 9770),
    (154019 / 146550),
    (160573 / 146550)]
  zero := by decide +kernel
  increasing := by unfold StrictMono; decide +kernel

namespace Upper

def payout : ThresholdPayoff := contract

def hedge : TwoFixingHedge (Fin 8) (Fin 6) (Fin 6) where
  cash := (22180675280866081197039 / 21515835950000000000000)
  forward := 0
  first := ![
    (-1209671087027 / 1000000000000),
    (21416943657 / 31250000000),
    (-64250830971 / 31250000000),
    (21416943657 / 15625000000),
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
    (239809090909 / 200000000000),
    0,
    0,
    0,
    0,
    0,
    0,
    0]

def cost : ℚ := (22480850472605835977539 / 21515835950000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : hedge.verify firstStrip lastStrip payout firstGrid.cell lastGrid.cell cost = true := by
  decide +kernel

def certified : TwoFixingHedge.Instance 7 7 (Fin 6) (Fin 6) :=
  ⟨firstGrid, lastGrid, firstStrip, lastStrip, payout, hedge, cost, accepted⟩

theorem reported_gap :
    0 ≤ cost - (269286977260021 / 257727577250000) ∧ cost - (269286977260021 / 257727577250000) ≤ (1 / 100000 : ℚ) := by
  decide +kernel

end Upper

namespace Lower

def payout : ThresholdPayoff := contract.scale (-1)

def hedge : TwoFixingHedge (Fin 8) (Fin 6) (Fin 6) where
  cash := (-45632630899199761 / 35235760000000000)
  forward := (241096020139 / 1000000000000)
  first := ![
    0,
    0,
    (241096020139 / 1000000000000),
    0,
    0,
    0]
  last := ![
    (-1663071436081 / 500000000000),
    (2016927646677 / 500000000000),
    0,
    0,
    0,
    (241096020139 / 1000000000000)]
  delta := ![
    0,
    0,
    0,
    0,
    (241096020139 / 1000000000000),
    (241096020139 / 1000000000000),
    (241096020139 / 1000000000000),
    0]

def cost : ℚ := (-38877241109704349796467 / 38728504710000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : hedge.verify firstStrip lastStrip payout firstGrid.cell lastGrid.cell cost = true := by
  decide +kernel

def certified : TwoFixingHedge.Instance 7 7 (Fin 6) (Fin 6) :=
  ⟨firstGrid, lastGrid, firstStrip, lastStrip, payout, hedge, cost, accepted⟩

theorem reported_gap :
    0 ≤ cost - (-622412614690887304643179 / 620031354503795305500000) ∧ cost - (-622412614690887304643179 / 620031354503795305500000) ≤ (1 / 100000 : ℚ) := by
  decide +kernel

end Lower

end Case033

namespace Case034

private def firstFixing : Fixing := { August1545.fixing0 with forward := (3523576 / 793), discount := (793 / 800) }

private def lastFixing : Fixing := { August1545.fixing2 with forward := (29295345 / 6554), discount := (9831 / 10000) }

def contract : ThresholdPayoff := thresholdContract .autocall firstFixing lastFixing

def firstStrip : FixingPutStrip (Fin 11) where
  strike := ![
    (773175 / 880894),
    (396500 / 440447),
    (812825 / 880894),
    (59475 / 62921),
    (852475 / 880894),
    (436150 / 440447),
    (892125 / 880894),
    (455975 / 440447),
    (931775 / 880894),
    (475800 / 440447),
    (138775 / 125842)]
  quote := ![
    ⟨some (1090 / 440447), some (160 / 62921)⟩,
    ⟨some (1550 / 440447), some (1580 / 440447)⟩,
    ⟨some (2260 / 440447), some (2300 / 440447)⟩,
    ⟨some (3380 / 440447), some (3420 / 440447)⟩,
    ⟨some (5070 / 440447), some (5130 / 440447)⟩,
    ⟨some (7670 / 440447), some (7760 / 440447)⟩,
    ⟨some (11770 / 440447), some (1700 / 62921)⟩,
    ⟨some (17830 / 440447), some (18300 / 440447)⟩,
    ⟨some (25990 / 440447), some (26580 / 440447)⟩,
    ⟨some (35290 / 440447), some (35930 / 440447)⟩,
    ⟨some (45030 / 440447), some (45680 / 440447)⟩]

def lastStrip : FixingPutStrip (Fin 11) where
  strike := ![
    (1704040 / 1953023),
    (5243200 / 5859069),
    (5374280 / 5859069),
    (1835120 / 1953023),
    (5636440 / 5859069),
    (5767520 / 5859069),
    (1966200 / 1953023),
    (6029680 / 5859069),
    (6160760 / 5859069),
    (2097280 / 1953023),
    (6422920 / 5859069)]
  quote := ![
    ⟨some (42800 / 5859069), some (130000 / 17577207)⟩,
    ⟨some (162400 / 17577207), some (164000 / 17577207)⟩,
    ⟨some (206800 / 17577207), some (23200 / 1953023)⟩,
    ⟨some (29600 / 1953023), some (268400 / 17577207)⟩,
    ⟨some (38400 / 1953023), some (347600 / 17577207)⟩,
    ⟨some (452000 / 17577207), some (454000 / 17577207)⟩,
    ⟨some (198400 / 5859069), some (599600 / 17577207)⟩,
    ⟨some (791200 / 17577207), some (797200 / 17577207)⟩,
    ⟨some (1047200 / 17577207), some (1055600 / 17577207)⟩,
    ⟨some (1359200 / 17577207), some (1368400 / 17577207)⟩,
    ⟨some (189200 / 1953023), some (1729600 / 17577207)⟩]

def firstGrid : RationalCutGrid 11 where
  cut := ![
    0,
    (773175 / 880894),
    (396500 / 440447),
    (812825 / 880894),
    (59475 / 62921),
    (852475 / 880894),
    (436150 / 440447),
    (892125 / 880894),
    (455975 / 440447),
    (931775 / 880894),
    (475800 / 440447),
    (138775 / 125842)]
  zero := by decide +kernel
  increasing := by unfold StrictMono; decide +kernel

def lastGrid : RationalCutGrid 12 where
  cut := ![
    0,
    (1704040 / 1953023),
    (1730256 / 1953023),
    (5243200 / 5859069),
    (5374280 / 5859069),
    (1835120 / 1953023),
    (5636440 / 5859069),
    (5767520 / 5859069),
    (1966200 / 1953023),
    (6029680 / 5859069),
    (6160760 / 5859069),
    (2097280 / 1953023),
    (6422920 / 5859069)]
  zero := by decide +kernel
  increasing := by unfold StrictMono; decide +kernel

namespace Upper

def payout : ThresholdPayoff := contract

def hedge : TwoFixingHedge (Fin 12) (Fin 11) (Fin 11) where
  cash := (10309 / 10000)
  forward := 0
  first := ![
    0,
    0,
    0,
    0,
    0,
    (-16519709 / 10000000),
    (7466731 / 12500000),
    0,
    0,
    0,
    0]
  last := ![
    (474584589 / 50000000),
    (-369121347 / 25000000),
    (52731621 / 12500000),
    0,
    0,
    0,
    (52731621 / 50000000),
    0,
    0,
    0,
    0]
  delta := ![
    (52731621 / 50000000),
    (52731621 / 50000000),
    (52731621 / 50000000),
    (52731621 / 50000000),
    (52731621 / 50000000),
    (52731621 / 50000000),
    0,
    0,
    0,
    0,
    0,
    0]

def cost : ℚ := (457247086193 / 440447000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : hedge.verify firstStrip lastStrip payout firstGrid.cell lastGrid.cell cost = true := by
  decide +kernel

def certified : TwoFixingHedge.Instance 11 12 (Fin 11) (Fin 11) :=
  ⟨firstGrid, lastGrid, firstStrip, lastStrip, payout, hedge, cost, accepted⟩

theorem reported_gap :
    0 ≤ cost - (457247086193 / 440447000000) ∧ cost - (457247086193 / 440447000000) ≤ (1 / 100000 : ℚ) := by
  decide +kernel

end Upper

namespace Lower

def payout : ThresholdPayoff := contract.scale (-1)

def hedge : TwoFixingHedge (Fin 12) (Fin 11) (Fin 11) where
  cash := (-332543774148216558248281 / 322576170480375000000000)
  forward := 0
  first := ![
    0,
    0,
    0,
    0,
    (21416943657 / 15625000000),
    (-21416943657 / 15625000000),
    0,
    0,
    0,
    0,
    0]
  last := ![
    0,
    (-1302311245909 / 200000000000),
    (7510261172727 / 1000000000000),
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

def cost : ℚ := (-977165634983665183238123 / 967728511441125000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : hedge.verify firstStrip lastStrip payout firstGrid.cell lastGrid.cell cost = true := by
  decide +kernel

def certified : TwoFixingHedge.Instance 11 12 (Fin 11) (Fin 11) :=
  ⟨firstGrid, lastGrid, firstStrip, lastStrip, payout, hedge, cost, accepted⟩

theorem reported_gap :
    0 ≤ cost - (-1376260189 / 1362968750) ∧ cost - (-1376260189 / 1362968750) ≤ (1 / 100000 : ℚ) := by
  decide +kernel

end Lower

end Case034

namespace Case035

private def firstFixing : Fixing := { August1545.fixing0 with forward := (3523576 / 793), discount := (793 / 800) }

private def lastFixing : Fixing := { August1545.fixing2 with forward := (1011195 / 226), discount := (9831 / 10000) }

def contract : ThresholdPayoff := thresholdContract .autocall firstFixing lastFixing

def firstStrip : FixingPutStrip (Fin 11) where
  strike := ![
    (773175 / 880894),
    (396500 / 440447),
    (812825 / 880894),
    (59475 / 62921),
    (852475 / 880894),
    (436150 / 440447),
    (892125 / 880894),
    (455975 / 440447),
    (931775 / 880894),
    (475800 / 440447),
    (138775 / 125842)]
  quote := ![
    ⟨some (1090 / 440447), some (160 / 62921)⟩,
    ⟨some (1550 / 440447), some (1580 / 440447)⟩,
    ⟨some (2260 / 440447), some (2300 / 440447)⟩,
    ⟨some (3380 / 440447), some (3420 / 440447)⟩,
    ⟨some (5070 / 440447), some (5130 / 440447)⟩,
    ⟨some (7670 / 440447), some (7760 / 440447)⟩,
    ⟨some (11770 / 440447), some (1700 / 62921)⟩,
    ⟨some (17830 / 440447), some (18300 / 440447)⟩,
    ⟨some (25990 / 440447), some (26580 / 440447)⟩,
    ⟨some (35290 / 440447), some (35930 / 440447)⟩,
    ⟨some (45030 / 440447), some (45680 / 440447)⟩]

def lastStrip : FixingPutStrip (Fin 11) where
  strike := ![
    (58760 / 67413),
    (180800 / 202239),
    (185320 / 202239),
    (63280 / 67413),
    (194360 / 202239),
    (198880 / 202239),
    (22600 / 22471),
    (9040 / 8793),
    (212440 / 202239),
    (72320 / 67413),
    (221480 / 202239)]
  quote := ![
    ⟨some (42800 / 5864931), some (130000 / 17594793)⟩,
    ⟨some (5600 / 606717), some (164000 / 17594793)⟩,
    ⟨some (206800 / 17594793), some (800 / 67413)⟩,
    ⟨some (29600 / 1954977), some (268400 / 17594793)⟩,
    ⟨some (12800 / 651659), some (347600 / 17594793)⟩,
    ⟨some (452000 / 17594793), some (454000 / 17594793)⟩,
    ⟨some (198400 / 5864931), some (599600 / 17594793)⟩,
    ⟨some (34400 / 764991), some (797200 / 17594793)⟩,
    ⟨some (1047200 / 17594793), some (36400 / 606717)⟩,
    ⟨some (1359200 / 17594793), some (1368400 / 17594793)⟩,
    ⟨some (189200 / 1954977), some (75200 / 764991)⟩]

def firstGrid : RationalCutGrid 11 where
  cut := ![
    0,
    (773175 / 880894),
    (396500 / 440447),
    (812825 / 880894),
    (59475 / 62921),
    (852475 / 880894),
    (436150 / 440447),
    (892125 / 880894),
    (455975 / 440447),
    (931775 / 880894),
    (475800 / 440447),
    (138775 / 125842)]
  zero := by decide +kernel
  increasing := by unfold StrictMono; decide +kernel

def lastGrid : RationalCutGrid 12 where
  cut := ![
    0,
    (58760 / 67413),
    (19888 / 22471),
    (180800 / 202239),
    (185320 / 202239),
    (63280 / 67413),
    (194360 / 202239),
    (198880 / 202239),
    (22600 / 22471),
    (9040 / 8793),
    (212440 / 202239),
    (72320 / 67413),
    (221480 / 202239)]
  zero := by decide +kernel
  increasing := by unfold StrictMono; decide +kernel

namespace Upper

def payout : ThresholdPayoff := contract

def hedge : TwoFixingHedge (Fin 12) (Fin 11) (Fin 11) where
  cash := (10309 / 10000)
  forward := 0
  first := ![
    0,
    0,
    0,
    0,
    0,
    (-16994531 / 10000000),
    (8047069 / 12500000),
    0,
    0,
    0,
    0]
  last := ![
    (475059411 / 50000000),
    (-369490653 / 25000000),
    (52784379 / 12500000),
    0,
    0,
    0,
    (52784379 / 50000000),
    0,
    0,
    0,
    0]
  delta := ![
    (52784379 / 50000000),
    (52784379 / 50000000),
    (52784379 / 50000000),
    (52784379 / 50000000),
    (52784379 / 50000000),
    (52784379 / 50000000),
    0,
    0,
    0,
    0,
    0,
    0]

def cost : ℚ := (91487075899 / 88089400000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : hedge.verify firstStrip lastStrip payout firstGrid.cell lastGrid.cell cost = true := by
  decide +kernel

def certified : TwoFixingHedge.Instance 11 12 (Fin 11) (Fin 11) :=
  ⟨firstGrid, lastGrid, firstStrip, lastStrip, payout, hedge, cost, accepted⟩

theorem reported_gap :
    0 ≤ cost - (91487075899 / 88089400000) ∧ cost - (91487075899 / 88089400000) ≤ (1 / 100000 : ℚ) := by
  decide +kernel

end Upper

namespace Lower

def payout : ThresholdPayoff := contract.scale (-1)

def hedge : TwoFixingHedge (Fin 12) (Fin 11) (Fin 11) where
  cash := (-2295699891567940979599 / 2226889020825000000000)
  forward := 0
  first := ![
    0,
    0,
    0,
    0,
    (21416943657 / 15625000000),
    (-21416943657 / 15625000000),
    0,
    0,
    0,
    0,
    0]
  last := ![
    0,
    (-3259035521591 / 500000000000),
    (7517775190909 / 1000000000000),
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

def cost : ℚ := (-6745815789280343026633 / 6680667062475000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : hedge.verify firstStrip lastStrip payout firstGrid.cell lastGrid.cell cost = true := by
  decide +kernel

def certified : TwoFixingHedge.Instance 11 12 (Fin 11) (Fin 11) :=
  ⟨firstGrid, lastGrid, firstStrip, lastStrip, payout, hedge, cost, accepted⟩

theorem reported_gap :
    0 ≤ cost - (-1376260189 / 1362968750) ∧ cost - (-1376260189 / 1362968750) ≤ (1 / 100000 : ℚ) := by
  decide +kernel

end Lower

end Case035

namespace Case036

private def firstFixing : Fixing := { August1545.fixing0 with forward := (3523576 / 793), discount := (793 / 800) }

private def lastFixing : Fixing := { August1545.fixing2 with forward := (14655000 / 3277), discount := (9821169 / 10000000) }

def contract : ThresholdPayoff := thresholdContract .autocall firstFixing lastFixing

def firstStrip : FixingPutStrip (Fin 11) where
  strike := ![
    (773175 / 880894),
    (396500 / 440447),
    (812825 / 880894),
    (59475 / 62921),
    (852475 / 880894),
    (436150 / 440447),
    (892125 / 880894),
    (455975 / 440447),
    (931775 / 880894),
    (475800 / 440447),
    (138775 / 125842)]
  quote := ![
    ⟨some (1090 / 440447), some (160 / 62921)⟩,
    ⟨some (1550 / 440447), some (1580 / 440447)⟩,
    ⟨some (2260 / 440447), some (2300 / 440447)⟩,
    ⟨some (3380 / 440447), some (3420 / 440447)⟩,
    ⟨some (5070 / 440447), some (5130 / 440447)⟩,
    ⟨some (7670 / 440447), some (7760 / 440447)⟩,
    ⟨some (11770 / 440447), some (1700 / 62921)⟩,
    ⟨some (17830 / 440447), some (18300 / 440447)⟩,
    ⟨some (25990 / 440447), some (26580 / 440447)⟩,
    ⟨some (35290 / 440447), some (35930 / 440447)⟩,
    ⟨some (45030 / 440447), some (45680 / 440447)⟩]

def lastStrip : FixingPutStrip (Fin 11) where
  strike := ![
    (42601 / 48850),
    (13108 / 14655),
    (134357 / 146550),
    (22939 / 24425),
    (140911 / 146550),
    (72094 / 73275),
    (9831 / 9770),
    (75371 / 73275),
    (154019 / 146550),
    (26216 / 24425),
    (160573 / 146550)]
  quote := ![
    ⟨some (21400 / 2928069), some (65000 / 8784207)⟩,
    ⟨some (81200 / 8784207), some (82000 / 8784207)⟩,
    ⟨some (103400 / 8784207), some (11600 / 976023)⟩,
    ⟨some (400 / 26379), some (134200 / 8784207)⟩,
    ⟨some (6400 / 325341), some (173800 / 8784207)⟩,
    ⟨some (226000 / 8784207), some (227000 / 8784207)⟩,
    ⟨some (99200 / 2928069), some (299800 / 8784207)⟩,
    ⟨some (395600 / 8784207), some (398600 / 8784207)⟩,
    ⟨some (523600 / 8784207), some (527800 / 8784207)⟩,
    ⟨some (679600 / 8784207), some (684200 / 8784207)⟩,
    ⟨some (94600 / 976023), some (864800 / 8784207)⟩]

def firstGrid : RationalCutGrid 11 where
  cut := ![
    0,
    (773175 / 880894),
    (396500 / 440447),
    (812825 / 880894),
    (59475 / 62921),
    (852475 / 880894),
    (436150 / 440447),
    (892125 / 880894),
    (455975 / 440447),
    (931775 / 880894),
    (475800 / 440447),
    (138775 / 125842)]
  zero := by decide +kernel
  increasing := by unfold StrictMono; decide +kernel

def lastGrid : RationalCutGrid 12 where
  cut := ![
    0,
    (42601 / 48850),
    (108141 / 122125),
    (13108 / 14655),
    (134357 / 146550),
    (22939 / 24425),
    (140911 / 146550),
    (72094 / 73275),
    (9831 / 9770),
    (75371 / 73275),
    (154019 / 146550),
    (26216 / 24425),
    (160573 / 146550)]
  zero := by decide +kernel
  increasing := by unfold StrictMono; decide +kernel

namespace Upper

def payout : ThresholdPayoff := contract

def hedge : TwoFixingHedge (Fin 12) (Fin 11) (Fin 11) where
  cash := (10309 / 10000)
  forward := 0
  first := ![
    0,
    0,
    0,
    0,
    0,
    (-8141149 / 5000000),
    (3588281 / 6250000),
    0,
    0,
    0,
    0]
  last := ![
    (237173589 / 25000000),
    (-184468347 / 12500000),
    (26352621 / 6250000),
    0,
    0,
    0,
    (26352621 / 25000000),
    0,
    0,
    0,
    0]
  delta := ![
    (26352621 / 25000000),
    (26352621 / 25000000),
    (26352621 / 25000000),
    (26352621 / 25000000),
    (26352621 / 25000000),
    (26352621 / 25000000),
    0,
    0,
    0,
    0,
    0,
    0]

def cost : ℚ := (228576469771 / 220223500000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : hedge.verify firstStrip lastStrip payout firstGrid.cell lastGrid.cell cost = true := by
  decide +kernel

def certified : TwoFixingHedge.Instance 11 12 (Fin 11) (Fin 11) :=
  ⟨firstGrid, lastGrid, firstStrip, lastStrip, payout, hedge, cost, accepted⟩

theorem reported_gap :
    0 ≤ cost - (228576469771 / 220223500000) ∧ cost - (228576469771 / 220223500000) ≤ (1 / 100000 : ℚ) := by
  decide +kernel

end Upper

namespace Lower

def payout : ThresholdPayoff := contract.scale (-1)

def hedge : TwoFixingHedge (Fin 12) (Fin 11) (Fin 11) where
  cash := (-33271012921279519884737 / 32273753925000000000000)
  forward := 0
  first := ![
    0,
    0,
    0,
    0,
    (661753610827 / 500000000000),
    (-661753610827 / 500000000000),
    0,
    0,
    0,
    0,
    0]
  last := ![
    0,
    (-6508298822727 / 1000000000000),
    (1876626040909 / 250000000000),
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

def cost : ℚ := (-32547121827733588785503263 / 32241480171075000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : hedge.verify firstStrip lastStrip payout firstGrid.cell lastGrid.cell cost = true := by
  decide +kernel

def certified : TwoFixingHedge.Instance 11 12 (Fin 11) (Fin 11) :=
  ⟨firstGrid, lastGrid, firstStrip, lastStrip, payout, hedge, cost, accepted⟩

theorem reported_gap :
    0 ≤ cost - (-1375889373511 / 1362968750000) ∧ cost - (-1375889373511 / 1362968750000) ≤ (1 / 100000 : ℚ) := by
  decide +kernel

end Lower

end Case036

namespace Case037

private def firstFixing : Fixing := { August1545.fixing0 with forward := (3523576 / 793), discount := (793 / 800) }

private def lastFixing : Fixing := { August1545.fixing2 with forward := (14655000 / 3277), discount := (9840831 / 10000000) }

def contract : ThresholdPayoff := thresholdContract .autocall firstFixing lastFixing

def firstStrip : FixingPutStrip (Fin 11) where
  strike := ![
    (773175 / 880894),
    (396500 / 440447),
    (812825 / 880894),
    (59475 / 62921),
    (852475 / 880894),
    (436150 / 440447),
    (892125 / 880894),
    (455975 / 440447),
    (931775 / 880894),
    (475800 / 440447),
    (138775 / 125842)]
  quote := ![
    ⟨some (1090 / 440447), some (160 / 62921)⟩,
    ⟨some (1550 / 440447), some (1580 / 440447)⟩,
    ⟨some (2260 / 440447), some (2300 / 440447)⟩,
    ⟨some (3380 / 440447), some (3420 / 440447)⟩,
    ⟨some (5070 / 440447), some (5130 / 440447)⟩,
    ⟨some (7670 / 440447), some (7760 / 440447)⟩,
    ⟨some (11770 / 440447), some (1700 / 62921)⟩,
    ⟨some (17830 / 440447), some (18300 / 440447)⟩,
    ⟨some (25990 / 440447), some (26580 / 440447)⟩,
    ⟨some (35290 / 440447), some (35930 / 440447)⟩,
    ⟨some (45030 / 440447), some (45680 / 440447)⟩]

def lastStrip : FixingPutStrip (Fin 11) where
  strike := ![
    (42601 / 48850),
    (13108 / 14655),
    (134357 / 146550),
    (22939 / 24425),
    (140911 / 146550),
    (72094 / 73275),
    (9831 / 9770),
    (75371 / 73275),
    (154019 / 146550),
    (26216 / 24425),
    (160573 / 146550)]
  quote := ![
    ⟨some (21400 / 2933931), some (5000 / 677061)⟩,
    ⟨some (11600 / 1257399), some (82000 / 8801793)⟩,
    ⟨some (9400 / 800163), some (11600 / 977977)⟩,
    ⟨some (14800 / 977977), some (12200 / 800163)⟩,
    ⟨some (19200 / 977977), some (15800 / 800163)⟩,
    ⟨some (226000 / 8801793), some (227000 / 8801793)⟩,
    ⟨some (99200 / 2933931), some (299800 / 8801793)⟩,
    ⟨some (395600 / 8801793), some (398600 / 8801793)⟩,
    ⟨some (6800 / 114309), some (5800 / 96723)⟩,
    ⟨some (679600 / 8801793), some (62200 / 800163)⟩,
    ⟨some (8600 / 88907), some (864800 / 8801793)⟩]

def firstGrid : RationalCutGrid 11 where
  cut := ![
    0,
    (773175 / 880894),
    (396500 / 440447),
    (812825 / 880894),
    (59475 / 62921),
    (852475 / 880894),
    (436150 / 440447),
    (892125 / 880894),
    (455975 / 440447),
    (931775 / 880894),
    (475800 / 440447),
    (138775 / 125842)]
  zero := by decide +kernel
  increasing := by unfold StrictMono; decide +kernel

def lastGrid : RationalCutGrid 12 where
  cut := ![
    0,
    (42601 / 48850),
    (108141 / 122125),
    (13108 / 14655),
    (134357 / 146550),
    (22939 / 24425),
    (140911 / 146550),
    (72094 / 73275),
    (9831 / 9770),
    (75371 / 73275),
    (154019 / 146550),
    (26216 / 24425),
    (160573 / 146550)]
  zero := by decide +kernel
  increasing := by unfold StrictMono; decide +kernel

namespace Upper

def payout : ThresholdPayoff := contract

def hedge : TwoFixingHedge (Fin 12) (Fin 11) (Fin 11) where
  cash := (10309 / 10000)
  forward := 0
  first := ![
    0,
    0,
    0,
    0,
    0,
    (-8615971 / 5000000),
    (4168619 / 6250000),
    0,
    0,
    0,
    0]
  last := ![
    (237648411 / 25000000),
    (-184837653 / 12500000),
    (26405379 / 6250000),
    0,
    0,
    0,
    (26405379 / 25000000),
    0,
    0,
    0,
    0]
  delta := ![
    (26405379 / 25000000),
    (26405379 / 25000000),
    (26405379 / 25000000),
    (26405379 / 25000000),
    (26405379 / 25000000),
    (26405379 / 25000000),
    0,
    0,
    0,
    0,
    0,
    0]

def cost : ℚ := (32680680439 / 31460500000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : hedge.verify firstStrip lastStrip payout firstGrid.cell lastGrid.cell cost = true := by
  decide +kernel

def certified : TwoFixingHedge.Instance 11 12 (Fin 11) (Fin 11) :=
  ⟨firstGrid, lastGrid, firstStrip, lastStrip, payout, hedge, cost, accepted⟩

theorem reported_gap :
    0 ≤ cost - (32680680439 / 31460500000) ∧ cost - (32680680439 / 31460500000) ≤ (1 / 100000 : ℚ) := by
  decide +kernel

end Upper

namespace Lower

def payout : ThresholdPayoff := contract.scale (-1)

def hedge : TwoFixingHedge (Fin 12) (Fin 11) (Fin 11) where
  cash := (-18162272491999987 / 17617880000000000)
  forward := 0
  first := ![
    0,
    0,
    0,
    0,
    (708930783221 / 500000000000),
    (-708930783221 / 500000000000),
    0,
    0,
    0,
    0,
    0]
  last := ![
    0,
    (-130426569 / 20000000),
    (37607661 / 5000000),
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

def cost : ℚ := (-978696387041277181 / 968983400000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : hedge.verify firstStrip lastStrip payout firstGrid.cell lastGrid.cell cost = true := by
  decide +kernel

def certified : TwoFixingHedge.Instance 11 12 (Fin 11) (Fin 11) :=
  ⟨firstGrid, lastGrid, firstStrip, lastStrip, payout, hedge, cost, accepted⟩

theorem reported_gap :
    0 ≤ cost - (-105894692653 / 104843750000) ∧ cost - (-105894692653 / 104843750000) ≤ (1 / 100000 : ℚ) := by
  decide +kernel

end Lower

end Case037

namespace Case038

private def firstFixing : Fixing := { August1545.fixing0 with forward := (3523576 / 793), discount := (793 / 800) }

private def lastFixing : Fixing := { August1545.fixing2 with forward := (14655000 / 3277), discount := (9831 / 10000) }

def contract : ThresholdPayoff := thresholdContract .autocall firstFixing lastFixing

def firstStrip : FixingPutStrip (Fin 11) where
  strike := ![
    (773175 / 880894),
    (396500 / 440447),
    (812825 / 880894),
    (59475 / 62921),
    (852475 / 880894),
    (436150 / 440447),
    (892125 / 880894),
    (455975 / 440447),
    (931775 / 880894),
    (475800 / 440447),
    (138775 / 125842)]
  quote := ![
    ⟨some (625 / 251684), some (4465 / 1761788)⟩,
    ⟨some (6215 / 1761788), some (6305 / 1761788)⟩,
    ⟨some (2265 / 440447), some (2295 / 440447)⟩,
    ⟨some (3385 / 440447), some (3415 / 440447)⟩,
    ⟨some (10155 / 880894), some (10245 / 880894)⟩,
    ⟨some (30725 / 1761788), some (30995 / 1761788)⟩,
    ⟨some (6735 / 251684), some (47535 / 1761788)⟩,
    ⟨some (71555 / 1761788), some (72965 / 1761788)⟩,
    ⟨some (104255 / 1761788), some (106025 / 1761788)⟩,
    ⟨some (35370 / 440447), some (35850 / 440447)⟩,
    ⟨some (180445 / 1761788), some (182395 / 1761788)⟩]

def lastStrip : FixingPutStrip (Fin 11) where
  strike := ![
    (42601 / 48850),
    (13108 / 14655),
    (134357 / 146550),
    (22939 / 24425),
    (140911 / 146550),
    (72094 / 73275),
    (9831 / 9770),
    (75371 / 73275),
    (154019 / 146550),
    (26216 / 24425),
    (160573 / 146550)]
  quote := ![
    ⟨some (643 / 87930), some (649 / 87930)⟩,
    ⟨some (271 / 29310), some (91 / 9770)⟩,
    ⟨some (4141 / 351720), some (4171 / 351720)⟩,
    ⟨some (5333 / 351720), some (5363 / 351720)⟩,
    ⟨some (6917 / 351720), some (6947 / 351720)⟩,
    ⟨some (201 / 7816), some (605 / 23448)⟩,
    ⟨some (2383 / 70344), some (11981 / 351720)⟩,
    ⟨some (15839 / 351720), some (15929 / 351720)⟩,
    ⟨some (4193 / 70344), some (21091 / 351720)⟩,
    ⟨some (3023 / 39080), some (1823 / 23448)⟩,
    ⟨some (34123 / 351720), some (6905 / 70344)⟩]

def firstGrid : RationalCutGrid 11 where
  cut := ![
    0,
    (773175 / 880894),
    (396500 / 440447),
    (812825 / 880894),
    (59475 / 62921),
    (852475 / 880894),
    (436150 / 440447),
    (892125 / 880894),
    (455975 / 440447),
    (931775 / 880894),
    (475800 / 440447),
    (138775 / 125842)]
  zero := by decide +kernel
  increasing := by unfold StrictMono; decide +kernel

def lastGrid : RationalCutGrid 12 where
  cut := ![
    0,
    (42601 / 48850),
    (108141 / 122125),
    (13108 / 14655),
    (134357 / 146550),
    (22939 / 24425),
    (140911 / 146550),
    (72094 / 73275),
    (9831 / 9770),
    (75371 / 73275),
    (154019 / 146550),
    (26216 / 24425),
    (160573 / 146550)]
  zero := by decide +kernel
  increasing := by unfold StrictMono; decide +kernel

namespace Upper

def payout : ThresholdPayoff := contract

def hedge : TwoFixingHedge (Fin 12) (Fin 11) (Fin 11) where
  cash := (10309 / 10000)
  forward := 0
  first := ![
    0,
    0,
    0,
    0,
    0,
    (-26183 / 15625),
    (77569 / 125000),
    0,
    0,
    0,
    0]
  last := ![
    (237411 / 25000),
    (-184653 / 12500),
    (26379 / 6250),
    0,
    0,
    0,
    (26379 / 25000),
    0,
    0,
    0,
    0]
  delta := ![
    (26379 / 25000),
    (26379 / 25000),
    (26379 / 25000),
    (26379 / 25000),
    (26379 / 25000),
    (26379 / 25000),
    0,
    0,
    0,
    0,
    0,
    0]

def cost : ℚ := (457149772171 / 440447000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : hedge.verify firstStrip lastStrip payout firstGrid.cell lastGrid.cell cost = true := by
  decide +kernel

def certified : TwoFixingHedge.Instance 11 12 (Fin 11) (Fin 11) :=
  ⟨firstGrid, lastGrid, firstStrip, lastStrip, payout, hedge, cost, accepted⟩

theorem reported_gap :
    0 ≤ cost - (457149772171 / 440447000000) ∧ cost - (457149772171 / 440447000000) ≤ (1 / 100000 : ℚ) := by
  decide +kernel

end Upper

namespace Lower

def payout : ThresholdPayoff := contract.scale (-1)

def hedge : TwoFixingHedge (Fin 12) (Fin 11) (Fin 11) where
  cash := (-33271012921266564586991 / 32273753925000000000000)
  forward := 0
  first := ![
    0,
    0,
    0,
    0,
    (21416943657 / 15625000000),
    (-21416943657 / 15625000000),
    0,
    0,
    0,
    0,
    0]
  last := ![
    0,
    (-1628703409091 / 250000000000),
    (3757009090909 / 500000000000),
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

def cost : ℚ := (-391154446573785413679767 / 387285047100000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : hedge.verify firstStrip lastStrip payout firstGrid.cell lastGrid.cell cost = true := by
  decide +kernel

def certified : TwoFixingHedge.Instance 11 12 (Fin 11) (Fin 11) :=
  ⟨firstGrid, lastGrid, firstStrip, lastStrip, payout, hedge, cost, accepted⟩

theorem reported_gap :
    0 ≤ cost - (-22025380679 / 21807500000) ∧ cost - (-22025380679 / 21807500000) ≤ (1 / 100000 : ℚ) := by
  decide +kernel

end Lower

end Case038

namespace Case039

private def firstFixing : Fixing := { August1545.fixing0 with forward := (3523576 / 793), discount := (793 / 800) }

private def lastFixing : Fixing := { August1545.fixing2 with forward := (14655000 / 3277), discount := (9831 / 10000) }

def contract : ThresholdPayoff := thresholdContract .autocall firstFixing lastFixing

def firstStrip : FixingPutStrip (Fin 11) where
  strike := ![
    (773175 / 880894),
    (396500 / 440447),
    (812825 / 880894),
    (59475 / 62921),
    (852475 / 880894),
    (436150 / 440447),
    (892125 / 880894),
    (455975 / 440447),
    (931775 / 880894),
    (475800 / 440447),
    (138775 / 125842)]
  quote := ![
    ⟨some (2165 / 880894), some (2255 / 880894)⟩,
    ⟨some (3085 / 880894), some (3175 / 880894)⟩,
    ⟨some (2250 / 440447), some (330 / 62921)⟩,
    ⟨some (3370 / 440447), some (490 / 62921)⟩,
    ⟨some (5055 / 440447), some (735 / 62921)⟩,
    ⟨some (2185 / 125842), some (15565 / 880894)⟩,
    ⟨some (23475 / 880894), some (23865 / 880894)⟩,
    ⟨some (35425 / 880894), some (36835 / 880894)⟩,
    ⟨some (51685 / 880894), some (53455 / 880894)⟩,
    ⟨some (35130 / 440447), some (36090 / 440447)⟩,
    ⟨some (89735 / 880894), some (91685 / 880894)⟩]

def lastStrip : FixingPutStrip (Fin 11) where
  strike := ![
    (42601 / 48850),
    (13108 / 14655),
    (134357 / 146550),
    (22939 / 24425),
    (140911 / 146550),
    (72094 / 73275),
    (9831 / 9770),
    (75371 / 73275),
    (154019 / 146550),
    (26216 / 24425),
    (160573 / 146550)]
  quote := ![
    ⟨some (64 / 8793), some (326 / 43965)⟩,
    ⟨some (9 / 977), some (137 / 14655)⟩,
    ⟨some (2063 / 175860), some (2093 / 175860)⟩,
    ⟨some (2659 / 175860), some (2689 / 175860)⟩,
    ⟨some (3451 / 175860), some (3481 / 175860)⟩,
    ⟨some (301 / 11724), some (101 / 3908)⟩,
    ⟨some (5941 / 175860), some (6007 / 175860)⟩,
    ⟨some (7897 / 175860), some (7987 / 175860)⟩,
    ⟨some (10451 / 175860), some (10577 / 175860)⟩,
    ⟨some (4523 / 58620), some (1523 / 19540)⟩,
    ⟨some (16961 / 175860), some (17363 / 175860)⟩]

def firstGrid : RationalCutGrid 11 where
  cut := ![
    0,
    (773175 / 880894),
    (396500 / 440447),
    (812825 / 880894),
    (59475 / 62921),
    (852475 / 880894),
    (436150 / 440447),
    (892125 / 880894),
    (455975 / 440447),
    (931775 / 880894),
    (475800 / 440447),
    (138775 / 125842)]
  zero := by decide +kernel
  increasing := by unfold StrictMono; decide +kernel

def lastGrid : RationalCutGrid 12 where
  cut := ![
    0,
    (42601 / 48850),
    (108141 / 122125),
    (13108 / 14655),
    (134357 / 146550),
    (22939 / 24425),
    (140911 / 146550),
    (72094 / 73275),
    (9831 / 9770),
    (75371 / 73275),
    (154019 / 146550),
    (26216 / 24425),
    (160573 / 146550)]
  zero := by decide +kernel
  increasing := by unfold StrictMono; decide +kernel

namespace Upper

def payout : ThresholdPayoff := contract

def hedge : TwoFixingHedge (Fin 12) (Fin 11) (Fin 11) where
  cash := (10309 / 10000)
  forward := 0
  first := ![
    0,
    0,
    0,
    0,
    0,
    (-26183 / 15625),
    (77569 / 125000),
    0,
    0,
    0,
    0]
  last := ![
    (237411 / 25000),
    (-184653 / 12500),
    (26379 / 6250),
    0,
    0,
    0,
    (26379 / 25000),
    0,
    0,
    0,
    0]
  delta := ![
    (26379 / 25000),
    (26379 / 25000),
    (26379 / 25000),
    (26379 / 25000),
    (26379 / 25000),
    (26379 / 25000),
    0,
    0,
    0,
    0,
    0,
    0]

def cost : ℚ := (45772415419 / 44044700000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : hedge.verify firstStrip lastStrip payout firstGrid.cell lastGrid.cell cost = true := by
  decide +kernel

def certified : TwoFixingHedge.Instance 11 12 (Fin 11) (Fin 11) :=
  ⟨firstGrid, lastGrid, firstStrip, lastStrip, payout, hedge, cost, accepted⟩

theorem reported_gap :
    0 ≤ cost - (45772415419 / 44044700000) ∧ cost - (45772415419 / 44044700000) ≤ (1 / 100000 : ℚ) := by
  decide +kernel

end Upper

namespace Lower

def payout : ThresholdPayoff := contract.scale (-1)

def hedge : TwoFixingHedge (Fin 12) (Fin 11) (Fin 11) where
  cash := (-33271012921266564586991 / 32273753925000000000000)
  forward := 0
  first := ![
    0,
    0,
    0,
    0,
    (21416943657 / 15625000000),
    (-21416943657 / 15625000000),
    0,
    0,
    0,
    0,
    0]
  last := ![
    0,
    (-1628703409091 / 250000000000),
    (3757009090909 / 500000000000),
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

def cost : ℚ := (-195438230754798707577151 / 193642523550000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : hedge.verify firstStrip lastStrip payout firstGrid.cell lastGrid.cell cost = true := by
  decide +kernel

def certified : TwoFixingHedge.Instance 11 12 (Fin 11) (Fin 11) :=
  ⟨firstGrid, lastGrid, firstStrip, lastStrip, payout, hedge, cost, accepted⟩

theorem reported_gap :
    0 ≤ cost - (-846527989 / 838750000) ∧ cost - (-846527989 / 838750000) ≤ (1 / 100000 : ℚ) := by
  decide +kernel

end Lower

end Case039

end DufetelleMath.Examples.ArchivedSPXPrimal.SemiStatic.August1545
