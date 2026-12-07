import Examples.ArchivedSPXDual.Common
import Examples.ArchivedSPXPrimal.September1330
import DufetelleMath.MathematicalFinance.TwoFixingHedgeCertificate
import Mathlib.Data.Fin.VecNotation

/-! Generated from the exact V13 portfolio data at the September1330 snapshot. -/

namespace DufetelleMath.Examples.ArchivedSPXPrimal.SemiStatic.September1330

open MathematicalFinance DufetelleMath.MeasureTheory DufetelleMath.Optimization
open scoped BigOperators

namespace Case074

private def firstFixing : Fixing := { September1330.fixing0 with forward := (14520350 / 3317), discount := (9951 / 10000) }

private def lastFixing : Fixing := { September1330.fixing1 with forward := (87013800 / 19817), discount := (19817 / 20000) }

def contract : ThresholdPayoff := thresholdContract .autocall firstFixing lastFixing

def firstStrip : FixingPutStrip (Fin 11) where
  strike := ![
    (19902 / 22339),
    (265360 / 290407),
    (271994 / 290407),
    (278628 / 290407),
    (285262 / 290407),
    (291896 / 290407),
    (298530 / 290407),
    (305164 / 290407),
    (311798 / 290407),
    (318432 / 290407),
    (325066 / 290407)]
  quote := ![
    ⟨some (940 / 871221), some (980 / 871221)⟩,
    ⟨some (480 / 290407), some (1480 / 871221)⟩,
    ⟨some (800 / 290407), some (2440 / 871221)⟩,
    ⟨some (4360 / 871221), some (340 / 67017)⟩,
    ⟨some (2740 / 290407), some (8300 / 871221)⟩,
    ⟨some (15320 / 871221), some (5160 / 290407)⟩,
    ⟨some (9140 / 290407), some (27880 / 871221)⟩,
    ⟨some (44620 / 871221), some (45140 / 871221)⟩,
    ⟨some (63400 / 871221), some (21660 / 290407)⟩,
    ⟨some (83180 / 871221), some (84860 / 871221)⟩,
    ⟨some (103160 / 871221), some (104720 / 871221)⟩]

def lastStrip : FixingPutStrip (Fin 11) where
  strike := ![
    (257621 / 290046),
    (396340 / 435069),
    (812497 / 870138),
    (138719 / 145023),
    (852131 / 870138),
    (435974 / 435069),
    (99085 / 96682),
    (455791 / 435069),
    (931399 / 870138),
    (158536 / 145023),
    (971033 / 870138)]
  quote := ![
    ⟨some (1330 / 435069), some (150 / 48341)⟩,
    ⟨some (210 / 48341), some (640 / 145023)⟩,
    ⟨some (310 / 48341), some (2830 / 435069)⟩,
    ⟨some (4210 / 435069), some (4270 / 435069)⟩,
    ⟨some (6430 / 435069), some (2170 / 145023)⟩,
    ⟨some (3280 / 145023), some (9920 / 435069)⟩,
    ⟨some (14980 / 435069), some (15100 / 435069)⟩,
    ⟨some (22160 / 435069), some (22400 / 435069)⟩,
    ⟨some (31000 / 435069), some (10420 / 145023)⟩,
    ⟨some (40580 / 435069), some (40840 / 435069)⟩,
    ⟨some (50080 / 435069), some (50900 / 435069)⟩]

def firstGrid : RationalCutGrid 11 where
  cut := ![
    0,
    (19902 / 22339),
    (265360 / 290407),
    (271994 / 290407),
    (278628 / 290407),
    (285262 / 290407),
    (291896 / 290407),
    (298530 / 290407),
    (305164 / 290407),
    (311798 / 290407),
    (318432 / 290407),
    (325066 / 290407)]
  zero := by decide +kernel
  increasing := by unfold StrictMono; decide +kernel

def lastGrid : RationalCutGrid 12 where
  cut := ![
    0,
    (257621 / 290046),
    (217987 / 241705),
    (396340 / 435069),
    (812497 / 870138),
    (138719 / 145023),
    (852131 / 870138),
    (435974 / 435069),
    (99085 / 96682),
    (455791 / 435069),
    (931399 / 870138),
    (158536 / 145023),
    (971033 / 870138)]
  zero := by decide +kernel
  increasing := by unfold StrictMono; decide +kernel

namespace Upper

def payout : ThresholdPayoff := contract

def hedge : TwoFixingHedge (Fin 12) (Fin 11) (Fin 11) where
  cash := (129363 / 125000)
  forward := 0
  first := ![
    0,
    0,
    0,
    0,
    0,
    (-1683959999999 / 1000000000000),
    (799743 / 1250000),
    0,
    0,
    0,
    0]
  last := ![
    (11746863 / 1250000),
    (-9136449 / 625000),
    (1305207 / 312500),
    0,
    0,
    0,
    (1305207 / 1250000),
    0,
    0,
    0,
    0]
  delta := ![
    (1305207 / 1250000),
    (1305207 / 1250000),
    (1305207 / 1250000),
    (1305207 / 1250000),
    (1305207 / 1250000),
    (1305207 / 1250000),
    0,
    0,
    0,
    0,
    0,
    0]

def cost : ℚ := (22974761640000383 / 21780525000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : hedge.verify firstStrip lastStrip payout firstGrid.cell lastGrid.cell cost = true := by
  decide +kernel

def certified : TwoFixingHedge.Instance 11 12 (Fin 11) (Fin 11) :=
  ⟨firstGrid, lastGrid, firstStrip, lastStrip, payout, hedge, cost, accepted⟩

theorem witness_gap :
    0 ≤ cost - (September1330.Fixings01Autocall.highLaw.price September1330.Fixings01Autocall.contract) ∧ cost - (September1330.Fixings01Autocall.highLaw.price September1330.Fixings01Autocall.contract) ≤ (1 / 100000 : ℚ) := by
  rw [September1330.Fixings01Autocall.high_price]
  decide +kernel

end Upper

namespace Lower

def payout : ThresholdPayoff := contract.scale (-1)

def hedge : TwoFixingHedge (Fin 12) (Fin 11) (Fin 11) where
  cash := (-10460568133672605561307 / 10107766646640000000000)
  forward := 0
  first := ![
    0,
    0,
    0,
    0,
    (1541512224601 / 1000000000000),
    (-1541512224601 / 1000000000000),
    0,
    0,
    0,
    0,
    0]
  last := ![
    0,
    (-1289386309091 / 200000000000),
    (7435724727273 / 1000000000000),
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

def cost : ℚ := (-51901565753735294371727 / 50538833233200000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : hedge.verify firstStrip lastStrip payout firstGrid.cell lastGrid.cell cost = true := by
  decide +kernel

def certified : TwoFixingHedge.Instance 11 12 (Fin 11) (Fin 11) :=
  ⟨firstGrid, lastGrid, firstStrip, lastStrip, payout, hedge, cost, accepted⟩

theorem witness_gap :
    0 ≤ cost - (-(September1330.Fixings01Autocall.lowLaw.price September1330.Fixings01Autocall.contract)) ∧ cost - (-(September1330.Fixings01Autocall.lowLaw.price September1330.Fixings01Autocall.contract)) ≤ (1 / 100000 : ℚ) := by
  rw [September1330.Fixings01Autocall.low_price]
  decide +kernel

end Lower

end Case074

namespace Case075

private def firstFixing : Fixing := { September1330.fixing0 with forward := (14520350 / 3317), discount := (9951 / 10000) }

private def lastFixing : Fixing := { September1330.fixing1 with forward := (87013800 / 19817), discount := (19817 / 20000) }

def contract : ThresholdPayoff := thresholdContract .memory firstFixing lastFixing

def firstStrip : FixingPutStrip (Fin 11) where
  strike := ![
    (19902 / 22339),
    (265360 / 290407),
    (271994 / 290407),
    (278628 / 290407),
    (285262 / 290407),
    (291896 / 290407),
    (298530 / 290407),
    (305164 / 290407),
    (311798 / 290407),
    (318432 / 290407),
    (325066 / 290407)]
  quote := ![
    ⟨some (940 / 871221), some (980 / 871221)⟩,
    ⟨some (480 / 290407), some (1480 / 871221)⟩,
    ⟨some (800 / 290407), some (2440 / 871221)⟩,
    ⟨some (4360 / 871221), some (340 / 67017)⟩,
    ⟨some (2740 / 290407), some (8300 / 871221)⟩,
    ⟨some (15320 / 871221), some (5160 / 290407)⟩,
    ⟨some (9140 / 290407), some (27880 / 871221)⟩,
    ⟨some (44620 / 871221), some (45140 / 871221)⟩,
    ⟨some (63400 / 871221), some (21660 / 290407)⟩,
    ⟨some (83180 / 871221), some (84860 / 871221)⟩,
    ⟨some (103160 / 871221), some (104720 / 871221)⟩]

def lastStrip : FixingPutStrip (Fin 11) where
  strike := ![
    (257621 / 290046),
    (396340 / 435069),
    (812497 / 870138),
    (138719 / 145023),
    (852131 / 870138),
    (435974 / 435069),
    (99085 / 96682),
    (455791 / 435069),
    (931399 / 870138),
    (158536 / 145023),
    (971033 / 870138)]
  quote := ![
    ⟨some (1330 / 435069), some (150 / 48341)⟩,
    ⟨some (210 / 48341), some (640 / 145023)⟩,
    ⟨some (310 / 48341), some (2830 / 435069)⟩,
    ⟨some (4210 / 435069), some (4270 / 435069)⟩,
    ⟨some (6430 / 435069), some (2170 / 145023)⟩,
    ⟨some (3280 / 145023), some (9920 / 435069)⟩,
    ⟨some (14980 / 435069), some (15100 / 435069)⟩,
    ⟨some (22160 / 435069), some (22400 / 435069)⟩,
    ⟨some (31000 / 435069), some (10420 / 145023)⟩,
    ⟨some (40580 / 435069), some (40840 / 435069)⟩,
    ⟨some (50080 / 435069), some (50900 / 435069)⟩]

def firstGrid : RationalCutGrid 12 where
  cut := ![
    0,
    (19902 / 22339),
    (265360 / 290407),
    (271994 / 290407),
    (1386506 / 1452035),
    (278628 / 290407),
    (285262 / 290407),
    (291896 / 290407),
    (298530 / 290407),
    (305164 / 290407),
    (311798 / 290407),
    (318432 / 290407),
    (325066 / 290407)]
  zero := by decide +kernel
  increasing := by unfold StrictMono; decide +kernel

def lastGrid : RationalCutGrid 13 where
  cut := ![
    0,
    (257621 / 290046),
    (217987 / 241705),
    (396340 / 435069),
    (812497 / 870138),
    (4141753 / 4350690),
    (138719 / 145023),
    (852131 / 870138),
    (435974 / 435069),
    (99085 / 96682),
    (455791 / 435069),
    (931399 / 870138),
    (158536 / 145023),
    (971033 / 870138)]
  zero := by decide +kernel
  increasing := by unfold StrictMono; decide +kernel

namespace Upper

def payout : ThresholdPayoff := contract

def hedge : TwoFixingHedge (Fin 13) (Fin 11) (Fin 11) where
  cash := (891850553514019817 / 870138000000000000)
  forward := 0
  first := ![
    0,
    0,
    0,
    (-675932212611 / 1000000000000),
    (1760240137 / 15625000000),
    (-591717278227 / 500000000000),
    (170823394759 / 250000000000),
    0,
    0,
    0,
    0]
  last := ![
    (1162961898383 / 500000000000),
    (-1978245341929 / 500000000000),
    (1422216044553 / 500000000000),
    (-424561071773 / 200000000000),
    (408799179433 / 1000000000000),
    0,
    (250070488709 / 500000000000),
    0,
    0,
    0,
    0]
  delta := ![
    (1063417821261 / 1000000000000),
    (1063417821261 / 1000000000000),
    (1063417821261 / 1000000000000),
    (1063417821261 / 1000000000000),
    (250070488709 / 500000000000),
    (250070488709 / 500000000000),
    (250070488709 / 500000000000),
    0,
    0,
    0,
    0,
    0,
    0]

def cost : ℚ := (261580225551240615694319 / 252694166166000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : hedge.verify firstStrip lastStrip payout firstGrid.cell lastGrid.cell cost = true := by
  decide +kernel

def certified : TwoFixingHedge.Instance 12 13 (Fin 11) (Fin 11) :=
  ⟨firstGrid, lastGrid, firstStrip, lastStrip, payout, hedge, cost, accepted⟩

theorem witness_gap :
    0 ≤ cost - (September1330.Fixings01Memory.highLaw.price September1330.Fixings01Memory.contract) ∧ cost - (September1330.Fixings01Memory.highLaw.price September1330.Fixings01Memory.contract) ≤ (1 / 100000 : ℚ) := by
  rw [September1330.Fixings01Memory.high_price]
  decide +kernel

end Upper

namespace Lower

def payout : ThresholdPayoff := contract.scale (-1)

def hedge : TwoFixingHedge (Fin 13) (Fin 11) (Fin 11) where
  cash := (-301922274758896693406929 / 252694166166000000000000)
  forward := (77690892857 / 500000000000)
  first := ![
    (-157293970229 / 1000000000000),
    0,
    0,
    (-379939776611 / 500000000000),
    (2030465367953 / 1000000000000),
    (-1115204029017 / 1000000000000),
    0,
    0,
    0,
    0,
    0]
  last := ![
    0,
    (-549769009091 / 200000000000),
    (3893020012987 / 1000000000000),
    (-1833505071429 / 1000000000000),
    (839061642857 / 500000000000),
    0,
    0,
    0,
    0,
    (77690892857 / 500000000000),
    0]
  delta := ![
    (77690892857 / 500000000000),
    0,
    0,
    0,
    0,
    (77690892857 / 500000000000),
    (77690892857 / 500000000000),
    (77690892857 / 500000000000),
    (77690892857 / 500000000000),
    (77690892857 / 500000000000),
    (77690892857 / 500000000000),
    0,
    0]

def cost : ℚ := (-5662229880744075829301 / 5615425914800000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : hedge.verify firstStrip lastStrip payout firstGrid.cell lastGrid.cell cost = true := by
  decide +kernel

def certified : TwoFixingHedge.Instance 12 13 (Fin 11) (Fin 11) :=
  ⟨firstGrid, lastGrid, firstStrip, lastStrip, payout, hedge, cost, accepted⟩

theorem witness_gap :
    0 ≤ cost - (-(September1330.Fixings01Memory.lowLaw.price September1330.Fixings01Memory.contract)) ∧ cost - (-(September1330.Fixings01Memory.lowLaw.price September1330.Fixings01Memory.contract)) ≤ (1 / 100000 : ℚ) := by
  rw [September1330.Fixings01Memory.low_price]
  decide +kernel

end Lower

end Case075

namespace Case076

private def firstFixing : Fixing := { September1330.fixing0 with forward := (14520350 / 3317), discount := (9951 / 10000) }

private def lastFixing : Fixing := { September1330.fixing2 with forward := (28987800 / 6581), discount := (19743 / 20000) }

def contract : ThresholdPayoff := thresholdContract .autocall firstFixing lastFixing

def firstStrip : FixingPutStrip (Fin 11) where
  strike := ![
    (19902 / 22339),
    (265360 / 290407),
    (271994 / 290407),
    (278628 / 290407),
    (285262 / 290407),
    (291896 / 290407),
    (298530 / 290407),
    (305164 / 290407),
    (311798 / 290407),
    (318432 / 290407),
    (325066 / 290407)]
  quote := ![
    ⟨some (940 / 871221), some (980 / 871221)⟩,
    ⟨some (480 / 290407), some (1480 / 871221)⟩,
    ⟨some (800 / 290407), some (2440 / 871221)⟩,
    ⟨some (4360 / 871221), some (340 / 67017)⟩,
    ⟨some (2740 / 290407), some (8300 / 871221)⟩,
    ⟨some (15320 / 871221), some (5160 / 290407)⟩,
    ⟨some (9140 / 290407), some (27880 / 871221)⟩,
    ⟨some (44620 / 871221), some (45140 / 871221)⟩,
    ⟨some (63400 / 871221), some (21660 / 290407)⟩,
    ⟨some (83180 / 871221), some (84860 / 871221)⟩,
    ⟨some (103160 / 871221), some (104720 / 871221)⟩]

def lastStrip : FixingPutStrip (Fin 11) where
  strike := ![
    (85553 / 96626),
    (131620 / 144939),
    (269821 / 289878),
    (46067 / 48313),
    (282983 / 289878),
    (144782 / 144939),
    (98715 / 96626),
    (151363 / 144939),
    (309307 / 289878),
    (52648 / 48313),
    (322469 / 289878)]
  quote := ![
    ⟨some (2320 / 434817), some (2350 / 434817)⟩,
    ⟨some (3110 / 434817), some (350 / 48313)⟩,
    ⟨some (4250 / 434817), some (4300 / 434817)⟩,
    ⟨some (1960 / 144939), some (660 / 48313)⟩,
    ⟨some (8210 / 434817), some (8270 / 434817)⟩,
    ⟨some (11480 / 434817), some (11560 / 434817)⟩,
    ⟨some (1790 / 48313), some (16220 / 434817)⟩,
    ⟨some (7490 / 144939), some (2510 / 48313)⟩,
    ⟨some (30350 / 434817), some (10210 / 144939)⟩,
    ⟨some (39400 / 434817), some (39700 / 434817)⟩,
    ⟨some (48950 / 434817), some (49250 / 434817)⟩]

def firstGrid : RationalCutGrid 11 where
  cut := ![
    0,
    (19902 / 22339),
    (265360 / 290407),
    (271994 / 290407),
    (278628 / 290407),
    (285262 / 290407),
    (291896 / 290407),
    (298530 / 290407),
    (305164 / 290407),
    (311798 / 290407),
    (318432 / 290407),
    (325066 / 290407)]
  zero := by decide +kernel
  increasing := by unfold StrictMono; decide +kernel

def lastGrid : RationalCutGrid 12 where
  cut := ![
    0,
    (85553 / 96626),
    (217173 / 241565),
    (131620 / 144939),
    (269821 / 289878),
    (46067 / 48313),
    (282983 / 289878),
    (144782 / 144939),
    (98715 / 96626),
    (151363 / 144939),
    (309307 / 289878),
    (52648 / 48313),
    (322469 / 289878)]
  zero := by decide +kernel
  increasing := by unfold StrictMono; decide +kernel

namespace Upper

def payout : ThresholdPayoff := contract

def hedge : TwoFixingHedge (Fin 12) (Fin 11) (Fin 11) where
  cash := (87120909828490257236749 / 84182600346000000000000)
  forward := 0
  first := ![
    0,
    0,
    0,
    0,
    0,
    (-514812409091 / 500000000000),
    0,
    0,
    0,
    0,
    0]
  last := ![
    (5155911 / 500000),
    (-3175605109091 / 200000000000),
    (4536578727273 / 1000000000000),
    0,
    0,
    0,
    (100626409091 / 250000000000),
    (313559590909 / 500000000000),
    0,
    0,
    0]
  delta := ![
    (514812409091 / 500000000000),
    (514812409091 / 500000000000),
    (514812409091 / 500000000000),
    (514812409091 / 500000000000),
    (514812409091 / 500000000000),
    (514812409091 / 500000000000),
    0,
    0,
    0,
    0,
    0,
    0]

def cost : ℚ := (265534202479882137257227 / 252547801038000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : hedge.verify firstStrip lastStrip payout firstGrid.cell lastGrid.cell cost = true := by
  decide +kernel

def certified : TwoFixingHedge.Instance 11 12 (Fin 11) (Fin 11) :=
  ⟨firstGrid, lastGrid, firstStrip, lastStrip, payout, hedge, cost, accepted⟩

theorem witness_gap :
    0 ≤ cost - (September1330.Fixings02Autocall.highLaw.price September1330.Fixings02Autocall.contract) ∧ cost - (September1330.Fixings02Autocall.highLaw.price September1330.Fixings02Autocall.contract) ≤ (1 / 100000 : ℚ) := by
  rw [September1330.Fixings02Autocall.high_price]
  decide +kernel

end Upper

namespace Lower

def payout : ThresholdPayoff := contract.scale (-1)

def hedge : TwoFixingHedge (Fin 12) (Fin 11) (Fin 11) where
  cash := (-75135841481999147 / 72601750000000000)
  forward := 0
  first := ![
    0,
    0,
    0,
    0,
    (683292563009 / 500000000000),
    (-683292563009 / 500000000000),
    0,
    0,
    0,
    0,
    0]
  last := ![
    0,
    (-1610799340909 / 250000000000),
    (3715708909091 / 500000000000),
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

def cost : ℚ := (-32152779526999618699489 / 31568475129750000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : hedge.verify firstStrip lastStrip payout firstGrid.cell lastGrid.cell cost = true := by
  decide +kernel

def certified : TwoFixingHedge.Instance 11 12 (Fin 11) (Fin 11) :=
  ⟨firstGrid, lastGrid, firstStrip, lastStrip, payout, hedge, cost, accepted⟩

theorem witness_gap :
    0 ≤ cost - (-(September1330.Fixings02Autocall.lowLaw.price September1330.Fixings02Autocall.contract)) ∧ cost - (-(September1330.Fixings02Autocall.lowLaw.price September1330.Fixings02Autocall.contract)) ≤ (1 / 100000 : ℚ) := by
  rw [September1330.Fixings02Autocall.low_price]
  decide +kernel

end Lower

end Case076

namespace Case077

private def firstFixing : Fixing := { September1330.fixing0 with forward := (14520350 / 3317), discount := (9951 / 10000) }

private def lastFixing : Fixing := { September1330.fixing2 with forward := (28987800 / 6581), discount := (19743 / 20000) }

def contract : ThresholdPayoff := thresholdContract .memory firstFixing lastFixing

def firstStrip : FixingPutStrip (Fin 11) where
  strike := ![
    (19902 / 22339),
    (265360 / 290407),
    (271994 / 290407),
    (278628 / 290407),
    (285262 / 290407),
    (291896 / 290407),
    (298530 / 290407),
    (305164 / 290407),
    (311798 / 290407),
    (318432 / 290407),
    (325066 / 290407)]
  quote := ![
    ⟨some (940 / 871221), some (980 / 871221)⟩,
    ⟨some (480 / 290407), some (1480 / 871221)⟩,
    ⟨some (800 / 290407), some (2440 / 871221)⟩,
    ⟨some (4360 / 871221), some (340 / 67017)⟩,
    ⟨some (2740 / 290407), some (8300 / 871221)⟩,
    ⟨some (15320 / 871221), some (5160 / 290407)⟩,
    ⟨some (9140 / 290407), some (27880 / 871221)⟩,
    ⟨some (44620 / 871221), some (45140 / 871221)⟩,
    ⟨some (63400 / 871221), some (21660 / 290407)⟩,
    ⟨some (83180 / 871221), some (84860 / 871221)⟩,
    ⟨some (103160 / 871221), some (104720 / 871221)⟩]

def lastStrip : FixingPutStrip (Fin 11) where
  strike := ![
    (85553 / 96626),
    (131620 / 144939),
    (269821 / 289878),
    (46067 / 48313),
    (282983 / 289878),
    (144782 / 144939),
    (98715 / 96626),
    (151363 / 144939),
    (309307 / 289878),
    (52648 / 48313),
    (322469 / 289878)]
  quote := ![
    ⟨some (2320 / 434817), some (2350 / 434817)⟩,
    ⟨some (3110 / 434817), some (350 / 48313)⟩,
    ⟨some (4250 / 434817), some (4300 / 434817)⟩,
    ⟨some (1960 / 144939), some (660 / 48313)⟩,
    ⟨some (8210 / 434817), some (8270 / 434817)⟩,
    ⟨some (11480 / 434817), some (11560 / 434817)⟩,
    ⟨some (1790 / 48313), some (16220 / 434817)⟩,
    ⟨some (7490 / 144939), some (2510 / 48313)⟩,
    ⟨some (30350 / 434817), some (10210 / 144939)⟩,
    ⟨some (39400 / 434817), some (39700 / 434817)⟩,
    ⟨some (48950 / 434817), some (49250 / 434817)⟩]

def firstGrid : RationalCutGrid 12 where
  cut := ![
    0,
    (19902 / 22339),
    (265360 / 290407),
    (271994 / 290407),
    (1386506 / 1452035),
    (278628 / 290407),
    (285262 / 290407),
    (291896 / 290407),
    (298530 / 290407),
    (305164 / 290407),
    (311798 / 290407),
    (318432 / 290407),
    (325066 / 290407)]
  zero := by decide +kernel
  increasing := by unfold StrictMono; decide +kernel

def lastGrid : RationalCutGrid 13 where
  cut := ![
    0,
    (85553 / 96626),
    (217173 / 241565),
    (131620 / 144939),
    (269821 / 289878),
    (1375429 / 1449390),
    (46067 / 48313),
    (282983 / 289878),
    (144782 / 144939),
    (98715 / 96626),
    (151363 / 144939),
    (309307 / 289878),
    (52648 / 48313),
    (322469 / 289878)]
  zero := by decide +kernel
  increasing := by unfold StrictMono; decide +kernel

namespace Upper

def payout : ThresholdPayoff := contract

def hedge : TwoFixingHedge (Fin 13) (Fin 11) (Fin 11) where
  cash := (86283208772470264080203 / 84182600346000000000000)
  forward := 0
  first := ![
    (1 / 500000000000),
    (-3 / 1000000000000),
    0,
    (-160368327203 / 250000000000),
    (13364027267 / 125000000000),
    (-29043964747 / 50000000000),
    (8431836299 / 125000000000),
    0,
    0,
    0,
    0]
  last := ![
    (165122205759 / 50000000000),
    (-5342216207619 / 1000000000000),
    (331743198853 / 100000000000),
    (-1138859000639 / 500000000000),
    (486633500639 / 1000000000000),
    0,
    0,
    (128356151137 / 250000000000),
    0,
    0,
    0]
  delta := ![
    (41919427809 / 40000000000),
    (41919427809 / 40000000000),
    (41919427809 / 40000000000),
    (130998211903 / 125000000000),
    (128356151137 / 250000000000),
    (128356151137 / 250000000000),
    (128356151137 / 250000000000),
    0,
    0,
    0,
    0,
    0,
    0]

def cost : ℚ := (260699714146855750240129 / 252547801038000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : hedge.verify firstStrip lastStrip payout firstGrid.cell lastGrid.cell cost = true := by
  decide +kernel

def certified : TwoFixingHedge.Instance 12 13 (Fin 11) (Fin 11) :=
  ⟨firstGrid, lastGrid, firstStrip, lastStrip, payout, hedge, cost, accepted⟩

theorem witness_gap :
    0 ≤ cost - (September1330.Fixings02Memory.highLaw.price September1330.Fixings02Memory.contract) ∧ cost - (September1330.Fixings02Memory.highLaw.price September1330.Fixings02Memory.contract) ≤ (1 / 100000 : ℚ) := by
  rw [September1330.Fixings02Memory.high_price]
  decide +kernel

end Upper

namespace Lower

def payout : ThresholdPayoff := contract.scale (-1)

def hedge : TwoFixingHedge (Fin 13) (Fin 11) (Fin 11) where
  cash := (-1179326457447 / 1000000000000)
  forward := (138771382979 / 1000000000000)
  first := ![
    (-140035692413 / 1000000000000),
    0,
    0,
    (-100131754503 / 125000000000),
    (1888200826223 / 1000000000000),
    (-47418770361 / 50000000000),
    0,
    0,
    0,
    0,
    0]
  last := ![
    0,
    (-2770381427467 / 1000000000000),
    (3897373264991 / 1000000000000),
    (-1776273702127 / 1000000000000),
    (1637502319149 / 1000000000000),
    0,
    0,
    0,
    0,
    0,
    (138771382979 / 1000000000000)]
  delta := ![
    (138771382979 / 1000000000000),
    0,
    0,
    0,
    0,
    (138771382979 / 1000000000000),
    (138771382979 / 1000000000000),
    (138771382979 / 1000000000000),
    (138771382979 / 1000000000000),
    (138771382979 / 1000000000000),
    (138771382979 / 1000000000000),
    (138771382979 / 1000000000000),
    0]

def cost : ℚ := (-63252742563460726391941 / 63136950259500000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : hedge.verify firstStrip lastStrip payout firstGrid.cell lastGrid.cell cost = true := by
  decide +kernel

def certified : TwoFixingHedge.Instance 12 13 (Fin 11) (Fin 11) :=
  ⟨firstGrid, lastGrid, firstStrip, lastStrip, payout, hedge, cost, accepted⟩

theorem witness_gap :
    0 ≤ cost - (-(September1330.Fixings02Memory.lowLaw.price September1330.Fixings02Memory.contract)) ∧ cost - (-(September1330.Fixings02Memory.lowLaw.price September1330.Fixings02Memory.contract)) ≤ (1 / 100000 : ℚ) := by
  rw [September1330.Fixings02Memory.low_price]
  decide +kernel

end Lower

end Case077

namespace Case078

private def firstFixing : Fixing := { September1330.fixing0 with forward := (14520350 / 3317), discount := (9951 / 10000) }

private def lastFixing : Fixing := { September1330.fixing3 with forward := (43408500 / 9773), discount := (9773 / 10000) }

def contract : ThresholdPayoff := thresholdContract .autocall firstFixing lastFixing

def firstStrip : FixingPutStrip (Fin 11) where
  strike := ![
    (19902 / 22339),
    (265360 / 290407),
    (271994 / 290407),
    (278628 / 290407),
    (285262 / 290407),
    (291896 / 290407),
    (298530 / 290407),
    (305164 / 290407),
    (311798 / 290407),
    (318432 / 290407),
    (325066 / 290407)]
  quote := ![
    ⟨some (940 / 871221), some (980 / 871221)⟩,
    ⟨some (480 / 290407), some (1480 / 871221)⟩,
    ⟨some (800 / 290407), some (2440 / 871221)⟩,
    ⟨some (4360 / 871221), some (340 / 67017)⟩,
    ⟨some (2740 / 290407), some (8300 / 871221)⟩,
    ⟨some (15320 / 871221), some (5160 / 290407)⟩,
    ⟨some (9140 / 290407), some (27880 / 871221)⟩,
    ⟨some (44620 / 871221), some (45140 / 871221)⟩,
    ⟨some (63400 / 871221), some (21660 / 290407)⟩,
    ⟨some (83180 / 871221), some (84860 / 871221)⟩,
    ⟨some (103160 / 871221), some (104720 / 871221)⟩]

def lastStrip : FixingPutStrip (Fin 11) where
  strike := ![
    (127049 / 144695),
    (78184 / 86817),
    (400693 / 434085),
    (136822 / 144695),
    (9773 / 10095),
    (430012 / 434085),
    (29319 / 28939),
    (449558 / 434085),
    (459331 / 434085),
    (156368 / 144695),
    (478877 / 434085)]
  quote := ![
    ⟨some (298 / 28939), some (904 / 86817)⟩,
    ⟨some (1114 / 86817), some (1126 / 86817)⟩,
    ⟨some (466 / 28939), some (1412 / 86817)⟩,
    ⟨some (1766 / 86817), some (1784 / 86817)⟩,
    ⟨some (748 / 28939), some (2264 / 86817)⟩,
    ⟨some (2860 / 86817), some (2884 / 86817)⟩,
    ⟨some (1216 / 28939), some (3680 / 86817)⟩,
    ⟨some (4660 / 86817), some (4712 / 86817)⟩,
    ⟨some (5938 / 86817), some (5990 / 86817)⟩,
    ⟨some (7450 / 86817), some (7520 / 86817)⟩,
    ⟨some (3054 / 28939), some (3078 / 28939)⟩]

def firstGrid : RationalCutGrid 11 where
  cut := ![
    0,
    (19902 / 22339),
    (265360 / 290407),
    (271994 / 290407),
    (278628 / 290407),
    (285262 / 290407),
    (291896 / 290407),
    (298530 / 290407),
    (305164 / 290407),
    (311798 / 290407),
    (318432 / 290407),
    (325066 / 290407)]
  zero := by decide +kernel
  increasing := by unfold StrictMono; decide +kernel

def lastGrid : RationalCutGrid 12 where
  cut := ![
    0,
    (127049 / 144695),
    (645018 / 723475),
    (78184 / 86817),
    (400693 / 434085),
    (136822 / 144695),
    (9773 / 10095),
    (430012 / 434085),
    (29319 / 28939),
    (449558 / 434085),
    (459331 / 434085),
    (156368 / 144695),
    (478877 / 434085)]
  zero := by decide +kernel
  increasing := by unfold StrictMono; decide +kernel

namespace Upper

def payout : ThresholdPayoff := contract

def hedge : TwoFixingHedge (Fin 12) (Fin 11) (Fin 11) where
  cash := (27179451458104147014387 / 26262775540625000000000)
  forward := 0
  first := ![
    (-200405562607 / 500000000000),
    0,
    0,
    0,
    0,
    (-337180205871 / 500000000000),
    0,
    0,
    0,
    0,
    0]
  last := ![
    (7193177725253 / 1000000000000),
    (-11014553391793 / 1000000000000),
    (1573507627399 / 500000000000),
    0,
    0,
    0,
    0,
    (337180205871 / 500000000000),
    0,
    0,
    0]
  delta := ![
    (537440320263 / 500000000000),
    (337180205871 / 500000000000),
    (337180205871 / 500000000000),
    (337180205871 / 500000000000),
    (337180205871 / 500000000000),
    (337180205871 / 500000000000),
    0,
    0,
    0,
    0,
    0,
    0]

def cost : ℚ := (109669548825788795896423 / 105051102162500000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : hedge.verify firstStrip lastStrip payout firstGrid.cell lastGrid.cell cost = true := by
  decide +kernel

def certified : TwoFixingHedge.Instance 11 12 (Fin 11) (Fin 11) :=
  ⟨firstGrid, lastGrid, firstStrip, lastStrip, payout, hedge, cost, accepted⟩

theorem witness_gap :
    0 ≤ cost - (September1330.Fixings03Autocall.highLaw.price September1330.Fixings03Autocall.contract) ∧ cost - (September1330.Fixings03Autocall.highLaw.price September1330.Fixings03Autocall.contract) ≤ (1 / 100000 : ℚ) := by
  rw [September1330.Fixings03Autocall.high_price]
  decide +kernel

end Upper

namespace Lower

def payout : ThresholdPayoff := contract.scale (-1)

def hedge : TwoFixingHedge (Fin 12) (Fin 11) (Fin 11) where
  cash := (-652306834994274560720539 / 630306612975000000000000)
  forward := 0
  first := ![
    0,
    0,
    0,
    0,
    (900900823033 / 1000000000000),
    (-900900823033 / 1000000000000),
    0,
    0,
    0,
    0,
    0]
  last := ![
    0,
    (-1286470090909 / 200000000000),
    (7418907272727 / 1000000000000),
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

def cost : ℚ := (-210950724007557725568363 / 210102204325000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : hedge.verify firstStrip lastStrip payout firstGrid.cell lastGrid.cell cost = true := by
  decide +kernel

def certified : TwoFixingHedge.Instance 11 12 (Fin 11) (Fin 11) :=
  ⟨firstGrid, lastGrid, firstStrip, lastStrip, payout, hedge, cost, accepted⟩

theorem witness_gap :
    0 ≤ cost - (-(September1330.Fixings03Autocall.lowLaw.price September1330.Fixings03Autocall.contract)) ∧ cost - (-(September1330.Fixings03Autocall.lowLaw.price September1330.Fixings03Autocall.contract)) ≤ (1 / 100000 : ℚ) := by
  rw [September1330.Fixings03Autocall.low_price]
  decide +kernel

end Lower

end Case078

namespace Case079

private def firstFixing : Fixing := { September1330.fixing0 with forward := (14520350 / 3317), discount := (9951 / 10000) }

private def lastFixing : Fixing := { September1330.fixing3 with forward := (43408500 / 9773), discount := (9773 / 10000) }

def contract : ThresholdPayoff := thresholdContract .memory firstFixing lastFixing

def firstStrip : FixingPutStrip (Fin 11) where
  strike := ![
    (19902 / 22339),
    (265360 / 290407),
    (271994 / 290407),
    (278628 / 290407),
    (285262 / 290407),
    (291896 / 290407),
    (298530 / 290407),
    (305164 / 290407),
    (311798 / 290407),
    (318432 / 290407),
    (325066 / 290407)]
  quote := ![
    ⟨some (940 / 871221), some (980 / 871221)⟩,
    ⟨some (480 / 290407), some (1480 / 871221)⟩,
    ⟨some (800 / 290407), some (2440 / 871221)⟩,
    ⟨some (4360 / 871221), some (340 / 67017)⟩,
    ⟨some (2740 / 290407), some (8300 / 871221)⟩,
    ⟨some (15320 / 871221), some (5160 / 290407)⟩,
    ⟨some (9140 / 290407), some (27880 / 871221)⟩,
    ⟨some (44620 / 871221), some (45140 / 871221)⟩,
    ⟨some (63400 / 871221), some (21660 / 290407)⟩,
    ⟨some (83180 / 871221), some (84860 / 871221)⟩,
    ⟨some (103160 / 871221), some (104720 / 871221)⟩]

def lastStrip : FixingPutStrip (Fin 11) where
  strike := ![
    (127049 / 144695),
    (78184 / 86817),
    (400693 / 434085),
    (136822 / 144695),
    (9773 / 10095),
    (430012 / 434085),
    (29319 / 28939),
    (449558 / 434085),
    (459331 / 434085),
    (156368 / 144695),
    (478877 / 434085)]
  quote := ![
    ⟨some (298 / 28939), some (904 / 86817)⟩,
    ⟨some (1114 / 86817), some (1126 / 86817)⟩,
    ⟨some (466 / 28939), some (1412 / 86817)⟩,
    ⟨some (1766 / 86817), some (1784 / 86817)⟩,
    ⟨some (748 / 28939), some (2264 / 86817)⟩,
    ⟨some (2860 / 86817), some (2884 / 86817)⟩,
    ⟨some (1216 / 28939), some (3680 / 86817)⟩,
    ⟨some (4660 / 86817), some (4712 / 86817)⟩,
    ⟨some (5938 / 86817), some (5990 / 86817)⟩,
    ⟨some (7450 / 86817), some (7520 / 86817)⟩,
    ⟨some (3054 / 28939), some (3078 / 28939)⟩]

def firstGrid : RationalCutGrid 12 where
  cut := ![
    0,
    (19902 / 22339),
    (265360 / 290407),
    (271994 / 290407),
    (1386506 / 1452035),
    (278628 / 290407),
    (285262 / 290407),
    (291896 / 290407),
    (298530 / 290407),
    (305164 / 290407),
    (311798 / 290407),
    (318432 / 290407),
    (325066 / 290407)]
  zero := by decide +kernel
  increasing := by unfold StrictMono; decide +kernel

def lastGrid : RationalCutGrid 13 where
  cut := ![
    0,
    (127049 / 144695),
    (645018 / 723475),
    (78184 / 86817),
    (400693 / 434085),
    (2042557 / 2170425),
    (136822 / 144695),
    (9773 / 10095),
    (430012 / 434085),
    (29319 / 28939),
    (449558 / 434085),
    (459331 / 434085),
    (156368 / 144695),
    (478877 / 434085)]
  zero := by decide +kernel
  increasing := by unfold StrictMono; decide +kernel

namespace Upper

def payout : ThresholdPayoff := contract

def hedge : TwoFixingHedge (Fin 13) (Fin 11) (Fin 11) where
  cash := (43068976925905736374303 / 42020440865000000000000)
  forward := 0
  first := ![
    (-49371479159 / 500000000000),
    (108739369903 / 1000000000000),
    (-132386988577 / 200000000000),
    (-46486221511 / 1000000000000),
    (242115737 / 31250000000),
    (-47181472199 / 125000000000),
    0,
    0,
    0,
    0,
    0]
  last := ![
    (927863647163 / 500000000000),
    (-3126450700687 / 1000000000000),
    (252109037877 / 100000000000),
    (-1953382500003 / 1000000000000),
    (162781875001 / 500000000000),
    (-1 / 500000000000),
    (1 / 500000000000),
    (188725888797 / 500000000000),
    (-1 / 1000000000000),
    0,
    0]
  delta := ![
    (1068057162207 / 1000000000000),
    (484692934251 / 500000000000),
    (484692934251 / 500000000000),
    (2601189347 / 6250000000),
    (377451777593 / 1000000000000),
    (377451777593 / 1000000000000),
    (188725888797 / 500000000000),
    0,
    0,
    0,
    0,
    0,
    0]

def cost : ℚ := (129321505467634151509319 / 126061322595000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : hedge.verify firstStrip lastStrip payout firstGrid.cell lastGrid.cell cost = true := by
  decide +kernel

def certified : TwoFixingHedge.Instance 12 13 (Fin 11) (Fin 11) :=
  ⟨firstGrid, lastGrid, firstStrip, lastStrip, payout, hedge, cost, accepted⟩

theorem witness_gap :
    0 ≤ cost - (September1330.Fixings03Memory.highLaw.price September1330.Fixings03Memory.contract) ∧ cost - (September1330.Fixings03Memory.highLaw.price September1330.Fixings03Memory.contract) ≤ (1 / 100000 : ℚ) := by
  rw [September1330.Fixings03Memory.high_price]
  decide +kernel

end Upper

namespace Lower

def payout : ThresholdPayoff := contract.scale (-1)

def hedge : TwoFixingHedge (Fin 13) (Fin 11) (Fin 11) where
  cash := (-169186642495107200876891 / 126061322595000000000000)
  forward := (290592411469 / 1000000000000)
  first := ![
    (-138115478377 / 1000000000000),
    0,
    0,
    (-94296198311 / 125000000000),
    (446242532433 / 500000000000),
    (152476933089 / 1000000000000),
    0,
    (1 / 1000000000000),
    0,
    0,
    0]
  last := ![
    (6615838739 / 1000000000000),
    (-693892739763 / 250000000000),
    (486703427109 / 125000000000),
    (-506716232141 / 500000000000),
    (144568010563 / 200000000000),
    0,
    0,
    (-1 / 1000000000000),
    (-1 / 1000000000000),
    (152476933091 / 1000000000000),
    (69057739189 / 500000000000)]
  delta := ![
    (69057739189 / 500000000000),
    (1 / 500000000000),
    0,
    0,
    0,
    (69057739189 / 500000000000),
    (69057739189 / 500000000000),
    (290592411467 / 1000000000000),
    (290592411469 / 1000000000000),
    (290592411469 / 1000000000000),
    (290592411469 / 1000000000000),
    0,
    0]

def cost : ℚ := (-62419573231630252147423 / 63030661297500000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : hedge.verify firstStrip lastStrip payout firstGrid.cell lastGrid.cell cost = true := by
  decide +kernel

def certified : TwoFixingHedge.Instance 12 13 (Fin 11) (Fin 11) :=
  ⟨firstGrid, lastGrid, firstStrip, lastStrip, payout, hedge, cost, accepted⟩

theorem witness_gap :
    0 ≤ cost - (-(September1330.Fixings03Memory.lowLaw.price September1330.Fixings03Memory.contract)) ∧ cost - (-(September1330.Fixings03Memory.lowLaw.price September1330.Fixings03Memory.contract)) ≤ (1 / 100000 : ℚ) := by
  rw [September1330.Fixings03Memory.low_price]
  decide +kernel

end Lower

end Case079

namespace Case080

private def firstFixing : Fixing := { September1330.fixing1 with forward := (87013800 / 19817), discount := (19817 / 20000) }

private def lastFixing : Fixing := { September1330.fixing2 with forward := (28987800 / 6581), discount := (19743 / 20000) }

def contract : ThresholdPayoff := thresholdContract .autocall firstFixing lastFixing

def firstStrip : FixingPutStrip (Fin 11) where
  strike := ![
    (257621 / 290046),
    (396340 / 435069),
    (812497 / 870138),
    (138719 / 145023),
    (852131 / 870138),
    (435974 / 435069),
    (99085 / 96682),
    (455791 / 435069),
    (931399 / 870138),
    (158536 / 145023),
    (971033 / 870138)]
  quote := ![
    ⟨some (1330 / 435069), some (150 / 48341)⟩,
    ⟨some (210 / 48341), some (640 / 145023)⟩,
    ⟨some (310 / 48341), some (2830 / 435069)⟩,
    ⟨some (4210 / 435069), some (4270 / 435069)⟩,
    ⟨some (6430 / 435069), some (2170 / 145023)⟩,
    ⟨some (3280 / 145023), some (9920 / 435069)⟩,
    ⟨some (14980 / 435069), some (15100 / 435069)⟩,
    ⟨some (22160 / 435069), some (22400 / 435069)⟩,
    ⟨some (31000 / 435069), some (10420 / 145023)⟩,
    ⟨some (40580 / 435069), some (40840 / 435069)⟩,
    ⟨some (50080 / 435069), some (50900 / 435069)⟩]

def lastStrip : FixingPutStrip (Fin 11) where
  strike := ![
    (85553 / 96626),
    (131620 / 144939),
    (269821 / 289878),
    (46067 / 48313),
    (282983 / 289878),
    (144782 / 144939),
    (98715 / 96626),
    (151363 / 144939),
    (309307 / 289878),
    (52648 / 48313),
    (322469 / 289878)]
  quote := ![
    ⟨some (2320 / 434817), some (2350 / 434817)⟩,
    ⟨some (3110 / 434817), some (350 / 48313)⟩,
    ⟨some (4250 / 434817), some (4300 / 434817)⟩,
    ⟨some (1960 / 144939), some (660 / 48313)⟩,
    ⟨some (8210 / 434817), some (8270 / 434817)⟩,
    ⟨some (11480 / 434817), some (11560 / 434817)⟩,
    ⟨some (1790 / 48313), some (16220 / 434817)⟩,
    ⟨some (7490 / 144939), some (2510 / 48313)⟩,
    ⟨some (30350 / 434817), some (10210 / 144939)⟩,
    ⟨some (39400 / 434817), some (39700 / 434817)⟩,
    ⟨some (48950 / 434817), some (49250 / 434817)⟩]

def firstGrid : RationalCutGrid 11 where
  cut := ![
    0,
    (257621 / 290046),
    (396340 / 435069),
    (812497 / 870138),
    (138719 / 145023),
    (852131 / 870138),
    (435974 / 435069),
    (99085 / 96682),
    (455791 / 435069),
    (931399 / 870138),
    (158536 / 145023),
    (971033 / 870138)]
  zero := by decide +kernel
  increasing := by unfold StrictMono; decide +kernel

def lastGrid : RationalCutGrid 12 where
  cut := ![
    0,
    (85553 / 96626),
    (217173 / 241565),
    (131620 / 144939),
    (269821 / 289878),
    (46067 / 48313),
    (282983 / 289878),
    (144782 / 144939),
    (98715 / 96626),
    (151363 / 144939),
    (309307 / 289878),
    (52648 / 48313),
    (322469 / 289878)]
  zero := by decide +kernel
  increasing := by unfold StrictMono; decide +kernel

namespace Upper

def payout : ThresholdPayoff := contract

def hedge : TwoFixingHedge (Fin 12) (Fin 11) (Fin 11) where
  cash := (601673519094473771153 / 583874683250000000000)
  forward := 0
  first := ![
    0,
    0,
    0,
    0,
    0,
    (-1764158920619 / 1000000000000),
    (72177175033 / 200000000000),
    0,
    0,
    0,
    0]
  last := ![
    (1304451 / 100000),
    (-4911455659091 / 250000000000),
    (2806546090909 / 500000000000),
    0,
    0,
    0,
    (280654609091 / 200000000000),
    0,
    0,
    0,
    0]
  delta := ![
    (280654609091 / 200000000000),
    (280654609091 / 200000000000),
    (280654609091 / 200000000000),
    (280654609091 / 200000000000),
    (280654609091 / 200000000000),
    (280654609091 / 200000000000),
    0,
    0,
    0,
    0,
    0,
    0]

def cost : ℚ := (5470054715853406273097 / 5254872149250000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : hedge.verify firstStrip lastStrip payout firstGrid.cell lastGrid.cell cost = true := by
  decide +kernel

def certified : TwoFixingHedge.Instance 11 12 (Fin 11) (Fin 11) :=
  ⟨firstGrid, lastGrid, firstStrip, lastStrip, payout, hedge, cost, accepted⟩

theorem witness_gap :
    0 ≤ cost - (September1330.Fixings12Autocall.highLaw.price September1330.Fixings12Autocall.contract) ∧ cost - (September1330.Fixings12Autocall.highLaw.price September1330.Fixings12Autocall.contract) ≤ (1 / 100000 : ℚ) := by
  rw [September1330.Fixings12Autocall.high_price]
  decide +kernel

end Upper

namespace Lower

def payout : ThresholdPayoff := contract.scale (-1)

def hedge : TwoFixingHedge (Fin 12) (Fin 11) (Fin 11) where
  cash := (-179332657358398147 / 174027600000000000)
  forward := 0
  first := ![
    0,
    0,
    0,
    0,
    (312963395509 / 200000000000),
    (-312963395509 / 200000000000),
    0,
    0,
    0,
    0,
    0]
  last := ![
    0,
    (-1610799340909 / 250000000000),
    (3715708909091 / 500000000000),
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

def cost : ℚ := (-189652713584259279963 / 186839898640000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : hedge.verify firstStrip lastStrip payout firstGrid.cell lastGrid.cell cost = true := by
  decide +kernel

def certified : TwoFixingHedge.Instance 11 12 (Fin 11) (Fin 11) :=
  ⟨firstGrid, lastGrid, firstStrip, lastStrip, payout, hedge, cost, accepted⟩

theorem witness_gap :
    0 ≤ cost - (-(September1330.Fixings12Autocall.lowLaw.price September1330.Fixings12Autocall.contract)) ∧ cost - (-(September1330.Fixings12Autocall.lowLaw.price September1330.Fixings12Autocall.contract)) ≤ (1 / 100000 : ℚ) := by
  rw [September1330.Fixings12Autocall.low_price]
  decide +kernel

end Lower

end Case080

namespace Case081

private def firstFixing : Fixing := { September1330.fixing1 with forward := (87013800 / 19817), discount := (19817 / 20000) }

private def lastFixing : Fixing := { September1330.fixing2 with forward := (28987800 / 6581), discount := (19743 / 20000) }

def contract : ThresholdPayoff := thresholdContract .memory firstFixing lastFixing

def firstStrip : FixingPutStrip (Fin 11) where
  strike := ![
    (257621 / 290046),
    (396340 / 435069),
    (812497 / 870138),
    (138719 / 145023),
    (852131 / 870138),
    (435974 / 435069),
    (99085 / 96682),
    (455791 / 435069),
    (931399 / 870138),
    (158536 / 145023),
    (971033 / 870138)]
  quote := ![
    ⟨some (1330 / 435069), some (150 / 48341)⟩,
    ⟨some (210 / 48341), some (640 / 145023)⟩,
    ⟨some (310 / 48341), some (2830 / 435069)⟩,
    ⟨some (4210 / 435069), some (4270 / 435069)⟩,
    ⟨some (6430 / 435069), some (2170 / 145023)⟩,
    ⟨some (3280 / 145023), some (9920 / 435069)⟩,
    ⟨some (14980 / 435069), some (15100 / 435069)⟩,
    ⟨some (22160 / 435069), some (22400 / 435069)⟩,
    ⟨some (31000 / 435069), some (10420 / 145023)⟩,
    ⟨some (40580 / 435069), some (40840 / 435069)⟩,
    ⟨some (50080 / 435069), some (50900 / 435069)⟩]

def lastStrip : FixingPutStrip (Fin 11) where
  strike := ![
    (85553 / 96626),
    (131620 / 144939),
    (269821 / 289878),
    (46067 / 48313),
    (282983 / 289878),
    (144782 / 144939),
    (98715 / 96626),
    (151363 / 144939),
    (309307 / 289878),
    (52648 / 48313),
    (322469 / 289878)]
  quote := ![
    ⟨some (2320 / 434817), some (2350 / 434817)⟩,
    ⟨some (3110 / 434817), some (350 / 48313)⟩,
    ⟨some (4250 / 434817), some (4300 / 434817)⟩,
    ⟨some (1960 / 144939), some (660 / 48313)⟩,
    ⟨some (8210 / 434817), some (8270 / 434817)⟩,
    ⟨some (11480 / 434817), some (11560 / 434817)⟩,
    ⟨some (1790 / 48313), some (16220 / 434817)⟩,
    ⟨some (7490 / 144939), some (2510 / 48313)⟩,
    ⟨some (30350 / 434817), some (10210 / 144939)⟩,
    ⟨some (39400 / 434817), some (39700 / 434817)⟩,
    ⟨some (48950 / 434817), some (49250 / 434817)⟩]

def firstGrid : RationalCutGrid 12 where
  cut := ![
    0,
    (257621 / 290046),
    (396340 / 435069),
    (812497 / 870138),
    (4141753 / 4350690),
    (138719 / 145023),
    (852131 / 870138),
    (435974 / 435069),
    (99085 / 96682),
    (455791 / 435069),
    (931399 / 870138),
    (158536 / 145023),
    (971033 / 870138)]
  zero := by decide +kernel
  increasing := by unfold StrictMono; decide +kernel

def lastGrid : RationalCutGrid 13 where
  cut := ![
    0,
    (85553 / 96626),
    (217173 / 241565),
    (131620 / 144939),
    (269821 / 289878),
    (1375429 / 1449390),
    (46067 / 48313),
    (282983 / 289878),
    (144782 / 144939),
    (98715 / 96626),
    (151363 / 144939),
    (309307 / 289878),
    (52648 / 48313),
    (322469 / 289878)]
  zero := by decide +kernel
  increasing := by unfold StrictMono; decide +kernel

namespace Upper

def payout : ThresholdPayoff := contract

def hedge : TwoFixingHedge (Fin 13) (Fin 11) (Fin 11) where
  cash := (2383552787183050041847 / 2335498733000000000000)
  forward := 0
  first := ![
    0,
    0,
    0,
    (-84206599209 / 125000000000),
    (28068866403 / 250000000000),
    (-1277765106567 / 1000000000000),
    (146488646959 / 500000000000),
    0,
    0,
    0,
    0]
  last := ![
    (144939 / 20000),
    (-268582759427 / 25000000000),
    (478685709843 / 100000000000),
    (-266278586959 / 125000000000),
    (103222211959 / 250000000000),
    0,
    (984787812649 / 1000000000000),
    0,
    0,
    0,
    0]
  delta := ![
    (386541285177 / 250000000000),
    (386541285177 / 250000000000),
    (386541285177 / 250000000000),
    (386541285177 / 250000000000),
    (984787812649 / 1000000000000),
    (984787812649 / 1000000000000),
    (984787812649 / 1000000000000),
    0,
    0,
    0,
    0,
    0,
    0]

def cost : ℚ := (21491409263590523565323 / 21019488597000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : hedge.verify firstStrip lastStrip payout firstGrid.cell lastGrid.cell cost = true := by
  decide +kernel

def certified : TwoFixingHedge.Instance 12 13 (Fin 11) (Fin 11) :=
  ⟨firstGrid, lastGrid, firstStrip, lastStrip, payout, hedge, cost, accepted⟩

theorem witness_gap :
    0 ≤ cost - (September1330.Fixings12Memory.highLaw.price September1330.Fixings12Memory.contract) ∧ cost - (September1330.Fixings12Memory.highLaw.price September1330.Fixings12Memory.contract) ≤ (1 / 100000 : ℚ) := by
  rw [September1330.Fixings12Memory.high_price]
  decide +kernel

end Upper

namespace Lower

def payout : ThresholdPayoff := contract.scale (-1)

def hedge : TwoFixingHedge (Fin 13) (Fin 11) (Fin 11) where
  cash := (-59987343708570806729961 / 51380972126000000000000)
  forward := (33019074447 / 250000000000)
  first := ![
    (-16509537223 / 125000000000),
    (-3 / 500000000000),
    (1 / 1000000000000),
    (-97112726107 / 125000000000),
    (2046849187079 / 1000000000000),
    (-227574216087 / 200000000000),
    0,
    0,
    0,
    0,
    0]
  last := ![
    (104889667997 / 1000000000000),
    (-292660008193 / 100000000000),
    (394200716627 / 100000000000),
    (-72657768531 / 40000000000),
    (421091978871 / 250000000000),
    (1 / 1000000000000),
    0,
    0,
    0,
    0,
    (33019074447 / 250000000000)]
  delta := ![
    (132076297789 / 1000000000000),
    (1 / 125000000000),
    (1 / 500000000000),
    0,
    0,
    (33019074447 / 250000000000),
    (33019074447 / 250000000000),
    (33019074447 / 250000000000),
    (33019074447 / 250000000000),
    (33019074447 / 250000000000),
    (33019074447 / 250000000000),
    (33019074447 / 250000000000),
    0]

def cost : ℚ := (-153742847961737807805959 / 154142916378000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : hedge.verify firstStrip lastStrip payout firstGrid.cell lastGrid.cell cost = true := by
  decide +kernel

def certified : TwoFixingHedge.Instance 12 13 (Fin 11) (Fin 11) :=
  ⟨firstGrid, lastGrid, firstStrip, lastStrip, payout, hedge, cost, accepted⟩

theorem witness_gap :
    0 ≤ cost - (-(September1330.Fixings12Memory.lowLaw.price September1330.Fixings12Memory.contract)) ∧ cost - (-(September1330.Fixings12Memory.lowLaw.price September1330.Fixings12Memory.contract)) ≤ (1 / 100000 : ℚ) := by
  rw [September1330.Fixings12Memory.low_price]
  decide +kernel

end Lower

end Case081

namespace Case082

private def firstFixing : Fixing := { September1330.fixing1 with forward := (87013800 / 19817), discount := (19817 / 20000) }

private def lastFixing : Fixing := { September1330.fixing3 with forward := (43408500 / 9773), discount := (9773 / 10000) }

def contract : ThresholdPayoff := thresholdContract .autocall firstFixing lastFixing

def firstStrip : FixingPutStrip (Fin 11) where
  strike := ![
    (257621 / 290046),
    (396340 / 435069),
    (812497 / 870138),
    (138719 / 145023),
    (852131 / 870138),
    (435974 / 435069),
    (99085 / 96682),
    (455791 / 435069),
    (931399 / 870138),
    (158536 / 145023),
    (971033 / 870138)]
  quote := ![
    ⟨some (1330 / 435069), some (150 / 48341)⟩,
    ⟨some (210 / 48341), some (640 / 145023)⟩,
    ⟨some (310 / 48341), some (2830 / 435069)⟩,
    ⟨some (4210 / 435069), some (4270 / 435069)⟩,
    ⟨some (6430 / 435069), some (2170 / 145023)⟩,
    ⟨some (3280 / 145023), some (9920 / 435069)⟩,
    ⟨some (14980 / 435069), some (15100 / 435069)⟩,
    ⟨some (22160 / 435069), some (22400 / 435069)⟩,
    ⟨some (31000 / 435069), some (10420 / 145023)⟩,
    ⟨some (40580 / 435069), some (40840 / 435069)⟩,
    ⟨some (50080 / 435069), some (50900 / 435069)⟩]

def lastStrip : FixingPutStrip (Fin 11) where
  strike := ![
    (127049 / 144695),
    (78184 / 86817),
    (400693 / 434085),
    (136822 / 144695),
    (9773 / 10095),
    (430012 / 434085),
    (29319 / 28939),
    (449558 / 434085),
    (459331 / 434085),
    (156368 / 144695),
    (478877 / 434085)]
  quote := ![
    ⟨some (298 / 28939), some (904 / 86817)⟩,
    ⟨some (1114 / 86817), some (1126 / 86817)⟩,
    ⟨some (466 / 28939), some (1412 / 86817)⟩,
    ⟨some (1766 / 86817), some (1784 / 86817)⟩,
    ⟨some (748 / 28939), some (2264 / 86817)⟩,
    ⟨some (2860 / 86817), some (2884 / 86817)⟩,
    ⟨some (1216 / 28939), some (3680 / 86817)⟩,
    ⟨some (4660 / 86817), some (4712 / 86817)⟩,
    ⟨some (5938 / 86817), some (5990 / 86817)⟩,
    ⟨some (7450 / 86817), some (7520 / 86817)⟩,
    ⟨some (3054 / 28939), some (3078 / 28939)⟩]

def firstGrid : RationalCutGrid 11 where
  cut := ![
    0,
    (257621 / 290046),
    (396340 / 435069),
    (812497 / 870138),
    (138719 / 145023),
    (852131 / 870138),
    (435974 / 435069),
    (99085 / 96682),
    (455791 / 435069),
    (931399 / 870138),
    (158536 / 145023),
    (971033 / 870138)]
  zero := by decide +kernel
  increasing := by unfold StrictMono; decide +kernel

def lastGrid : RationalCutGrid 12 where
  cut := ![
    0,
    (127049 / 144695),
    (645018 / 723475),
    (78184 / 86817),
    (400693 / 434085),
    (136822 / 144695),
    (9773 / 10095),
    (430012 / 434085),
    (29319 / 28939),
    (449558 / 434085),
    (459331 / 434085),
    (156368 / 144695),
    (478877 / 434085)]
  zero := by decide +kernel
  increasing := by unfold StrictMono; decide +kernel

namespace Upper

def payout : ThresholdPayoff := contract

def hedge : TwoFixingHedge (Fin 12) (Fin 11) (Fin 11) where
  cash := (224165821698019817 / 217534500000000000)
  forward := 0
  first := ![
    0,
    0,
    0,
    0,
    0,
    (-1028344909091 / 1000000000000),
    0,
    0,
    0,
    0,
    0]
  last := ![
    (1283067 / 125000),
    (-15810033272727 / 1000000000000),
    (1129288090909 / 250000000000),
    0,
    0,
    0,
    (211342909091 / 500000000000),
    (605659090909 / 1000000000000),
    0,
    0,
    0]
  delta := ![
    (1028344909091 / 1000000000000),
    (1028344909091 / 1000000000000),
    (1028344909091 / 1000000000000),
    (1028344909091 / 1000000000000),
    (1028344909091 / 1000000000000),
    (1028344909091 / 1000000000000),
    0,
    0,
    0,
    0,
    0,
    0]

def cost : ℚ := (3259343194371821397493 / 3147615447750000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : hedge.verify firstStrip lastStrip payout firstGrid.cell lastGrid.cell cost = true := by
  decide +kernel

def certified : TwoFixingHedge.Instance 11 12 (Fin 11) (Fin 11) :=
  ⟨firstGrid, lastGrid, firstStrip, lastStrip, payout, hedge, cost, accepted⟩

theorem witness_gap :
    0 ≤ cost - (September1330.Fixings13Autocall.highLaw.price September1330.Fixings13Autocall.contract) ∧ cost - (September1330.Fixings13Autocall.highLaw.price September1330.Fixings13Autocall.contract) ≤ (1 / 100000 : ℚ) := by
  rw [September1330.Fixings13Autocall.high_price]
  decide +kernel

end Upper

namespace Lower

def payout : ThresholdPayoff := contract.scale (-1)

def hedge : TwoFixingHedge (Fin 12) (Fin 11) (Fin 11) where
  cash := (-162178367852958499660723 / 157380772387500000000000)
  forward := 0
  first := ![
    0,
    0,
    0,
    0,
    (548858303477 / 500000000000),
    (-548858303477 / 500000000000),
    0,
    0,
    0,
    0,
    0]
  last := ![
    0,
    (-1286470090909 / 200000000000),
    (7418907272727 / 1000000000000),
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

def cost : ℚ := (-78750295680944639542349 / 78690386193750000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : hedge.verify firstStrip lastStrip payout firstGrid.cell lastGrid.cell cost = true := by
  decide +kernel

def certified : TwoFixingHedge.Instance 11 12 (Fin 11) (Fin 11) :=
  ⟨firstGrid, lastGrid, firstStrip, lastStrip, payout, hedge, cost, accepted⟩

theorem witness_gap :
    0 ≤ cost - (-(September1330.Fixings13Autocall.lowLaw.price September1330.Fixings13Autocall.contract)) ∧ cost - (-(September1330.Fixings13Autocall.lowLaw.price September1330.Fixings13Autocall.contract)) ≤ (1 / 100000 : ℚ) := by
  rw [September1330.Fixings13Autocall.low_price]
  decide +kernel

end Lower

end Case082

namespace Case083

private def firstFixing : Fixing := { September1330.fixing1 with forward := (87013800 / 19817), discount := (19817 / 20000) }

private def lastFixing : Fixing := { September1330.fixing3 with forward := (43408500 / 9773), discount := (9773 / 10000) }

def contract : ThresholdPayoff := thresholdContract .memory firstFixing lastFixing

def firstStrip : FixingPutStrip (Fin 11) where
  strike := ![
    (257621 / 290046),
    (396340 / 435069),
    (812497 / 870138),
    (138719 / 145023),
    (852131 / 870138),
    (435974 / 435069),
    (99085 / 96682),
    (455791 / 435069),
    (931399 / 870138),
    (158536 / 145023),
    (971033 / 870138)]
  quote := ![
    ⟨some (1330 / 435069), some (150 / 48341)⟩,
    ⟨some (210 / 48341), some (640 / 145023)⟩,
    ⟨some (310 / 48341), some (2830 / 435069)⟩,
    ⟨some (4210 / 435069), some (4270 / 435069)⟩,
    ⟨some (6430 / 435069), some (2170 / 145023)⟩,
    ⟨some (3280 / 145023), some (9920 / 435069)⟩,
    ⟨some (14980 / 435069), some (15100 / 435069)⟩,
    ⟨some (22160 / 435069), some (22400 / 435069)⟩,
    ⟨some (31000 / 435069), some (10420 / 145023)⟩,
    ⟨some (40580 / 435069), some (40840 / 435069)⟩,
    ⟨some (50080 / 435069), some (50900 / 435069)⟩]

def lastStrip : FixingPutStrip (Fin 11) where
  strike := ![
    (127049 / 144695),
    (78184 / 86817),
    (400693 / 434085),
    (136822 / 144695),
    (9773 / 10095),
    (430012 / 434085),
    (29319 / 28939),
    (449558 / 434085),
    (459331 / 434085),
    (156368 / 144695),
    (478877 / 434085)]
  quote := ![
    ⟨some (298 / 28939), some (904 / 86817)⟩,
    ⟨some (1114 / 86817), some (1126 / 86817)⟩,
    ⟨some (466 / 28939), some (1412 / 86817)⟩,
    ⟨some (1766 / 86817), some (1784 / 86817)⟩,
    ⟨some (748 / 28939), some (2264 / 86817)⟩,
    ⟨some (2860 / 86817), some (2884 / 86817)⟩,
    ⟨some (1216 / 28939), some (3680 / 86817)⟩,
    ⟨some (4660 / 86817), some (4712 / 86817)⟩,
    ⟨some (5938 / 86817), some (5990 / 86817)⟩,
    ⟨some (7450 / 86817), some (7520 / 86817)⟩,
    ⟨some (3054 / 28939), some (3078 / 28939)⟩]

def firstGrid : RationalCutGrid 12 where
  cut := ![
    0,
    (257621 / 290046),
    (396340 / 435069),
    (812497 / 870138),
    (4141753 / 4350690),
    (138719 / 145023),
    (852131 / 870138),
    (435974 / 435069),
    (99085 / 96682),
    (455791 / 435069),
    (931399 / 870138),
    (158536 / 145023),
    (971033 / 870138)]
  zero := by decide +kernel
  increasing := by unfold StrictMono; decide +kernel

def lastGrid : RationalCutGrid 13 where
  cut := ![
    0,
    (127049 / 144695),
    (645018 / 723475),
    (78184 / 86817),
    (400693 / 434085),
    (2042557 / 2170425),
    (136822 / 144695),
    (9773 / 10095),
    (430012 / 434085),
    (29319 / 28939),
    (449558 / 434085),
    (459331 / 434085),
    (156368 / 144695),
    (478877 / 434085)]
  zero := by decide +kernel
  increasing := by unfold StrictMono; decide +kernel

namespace Upper

def payout : ThresholdPayoff := contract

def hedge : TwoFixingHedge (Fin 13) (Fin 11) (Fin 11) where
  cash := (64247584187990386409089 / 62952308955000000000000)
  forward := 0
  first := ![
    0,
    0,
    0,
    (-147592427459 / 250000000000),
    (2459873791 / 25000000000),
    (-551080956987 / 1000000000000),
    0,
    0,
    0,
    0,
    0]
  last := ![
    (3505822797953 / 1000000000000),
    (-1419916314229 / 250000000000),
    (3525468416937 / 1000000000000),
    (-1251579414961 / 500000000000),
    (7505648937 / 12500000000),
    0,
    (121169445943 / 1000000000000),
    (107477877761 / 250000000000),
    0,
    0,
    0]
  delta := ![
    (1043055715183 / 1000000000000),
    (1043055715183 / 1000000000000),
    (1043055715183 / 1000000000000),
    (1043055715183 / 1000000000000),
    (551080956987 / 1000000000000),
    (551080956987 / 1000000000000),
    (551080956987 / 1000000000000),
    0,
    0,
    0,
    0,
    0,
    0]

def cost : ℚ := (7120923500682728616601 / 6994700995000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : hedge.verify firstStrip lastStrip payout firstGrid.cell lastGrid.cell cost = true := by
  decide +kernel

def certified : TwoFixingHedge.Instance 12 13 (Fin 11) (Fin 11) :=
  ⟨firstGrid, lastGrid, firstStrip, lastStrip, payout, hedge, cost, accepted⟩

theorem witness_gap :
    0 ≤ cost - (September1330.Fixings13Memory.highLaw.price September1330.Fixings13Memory.contract) ∧ cost - (September1330.Fixings13Memory.highLaw.price September1330.Fixings13Memory.contract) ≤ (1 / 100000 : ℚ) := by
  rw [September1330.Fixings13Memory.high_price]
  decide +kernel

end Upper

namespace Lower

def payout : ThresholdPayoff := contract.scale (-1)

def hedge : TwoFixingHedge (Fin 13) (Fin 11) (Fin 11) where
  cash := (-82559067933745153182437 / 62952308955000000000000)
  forward := (32958898211 / 125000000000)
  first := ![
    (-1704753381 / 12500000000),
    0,
    0,
    (-759685918081 / 1000000000000),
    (1023357103769 / 1000000000000),
    0,
    0,
    0,
    0,
    0,
    0]
  last := ![
    (6760152497 / 200000000000),
    (-704014785839 / 250000000000),
    (122037358423 / 31250000000),
    (-255620721469 / 250000000000),
    (94851462523 / 125000000000),
    0,
    0,
    0,
    0,
    0,
    (32958898211 / 125000000000)]
  delta := ![
    (1704753381 / 12500000000),
    (1 / 1000000000000),
    0,
    0,
    0,
    (1704753381 / 12500000000),
    (1704753381 / 12500000000),
    (32958898211 / 125000000000),
    (32958898211 / 125000000000),
    (32958898211 / 125000000000),
    (32958898211 / 125000000000),
    (32958898211 / 125000000000),
    0]

def cost : ℚ := (-62037790287625860111697 / 62952308955000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : hedge.verify firstStrip lastStrip payout firstGrid.cell lastGrid.cell cost = true := by
  decide +kernel

def certified : TwoFixingHedge.Instance 12 13 (Fin 11) (Fin 11) :=
  ⟨firstGrid, lastGrid, firstStrip, lastStrip, payout, hedge, cost, accepted⟩

theorem witness_gap :
    0 ≤ cost - (-(September1330.Fixings13Memory.lowLaw.price September1330.Fixings13Memory.contract)) ∧ cost - (-(September1330.Fixings13Memory.lowLaw.price September1330.Fixings13Memory.contract)) ≤ (1 / 100000 : ℚ) := by
  rw [September1330.Fixings13Memory.low_price]
  decide +kernel

end Lower

end Case083

namespace Case084

private def firstFixing : Fixing := { September1330.fixing2 with forward := (28987800 / 6581), discount := (19743 / 20000) }

private def lastFixing : Fixing := { September1330.fixing3 with forward := (43408500 / 9773), discount := (9773 / 10000) }

def contract : ThresholdPayoff := thresholdContract .autocall firstFixing lastFixing

def firstStrip : FixingPutStrip (Fin 11) where
  strike := ![
    (85553 / 96626),
    (131620 / 144939),
    (269821 / 289878),
    (46067 / 48313),
    (282983 / 289878),
    (144782 / 144939),
    (98715 / 96626),
    (151363 / 144939),
    (309307 / 289878),
    (52648 / 48313),
    (322469 / 289878)]
  quote := ![
    ⟨some (2320 / 434817), some (2350 / 434817)⟩,
    ⟨some (3110 / 434817), some (350 / 48313)⟩,
    ⟨some (4250 / 434817), some (4300 / 434817)⟩,
    ⟨some (1960 / 144939), some (660 / 48313)⟩,
    ⟨some (8210 / 434817), some (8270 / 434817)⟩,
    ⟨some (11480 / 434817), some (11560 / 434817)⟩,
    ⟨some (1790 / 48313), some (16220 / 434817)⟩,
    ⟨some (7490 / 144939), some (2510 / 48313)⟩,
    ⟨some (30350 / 434817), some (10210 / 144939)⟩,
    ⟨some (39400 / 434817), some (39700 / 434817)⟩,
    ⟨some (48950 / 434817), some (49250 / 434817)⟩]

def lastStrip : FixingPutStrip (Fin 11) where
  strike := ![
    (127049 / 144695),
    (78184 / 86817),
    (400693 / 434085),
    (136822 / 144695),
    (9773 / 10095),
    (430012 / 434085),
    (29319 / 28939),
    (449558 / 434085),
    (459331 / 434085),
    (156368 / 144695),
    (478877 / 434085)]
  quote := ![
    ⟨some (298 / 28939), some (904 / 86817)⟩,
    ⟨some (1114 / 86817), some (1126 / 86817)⟩,
    ⟨some (466 / 28939), some (1412 / 86817)⟩,
    ⟨some (1766 / 86817), some (1784 / 86817)⟩,
    ⟨some (748 / 28939), some (2264 / 86817)⟩,
    ⟨some (2860 / 86817), some (2884 / 86817)⟩,
    ⟨some (1216 / 28939), some (3680 / 86817)⟩,
    ⟨some (4660 / 86817), some (4712 / 86817)⟩,
    ⟨some (5938 / 86817), some (5990 / 86817)⟩,
    ⟨some (7450 / 86817), some (7520 / 86817)⟩,
    ⟨some (3054 / 28939), some (3078 / 28939)⟩]

def firstGrid : RationalCutGrid 11 where
  cut := ![
    0,
    (85553 / 96626),
    (131620 / 144939),
    (269821 / 289878),
    (46067 / 48313),
    (282983 / 289878),
    (144782 / 144939),
    (98715 / 96626),
    (151363 / 144939),
    (309307 / 289878),
    (52648 / 48313),
    (322469 / 289878)]
  zero := by decide +kernel
  increasing := by unfold StrictMono; decide +kernel

def lastGrid : RationalCutGrid 12 where
  cut := ![
    0,
    (127049 / 144695),
    (645018 / 723475),
    (78184 / 86817),
    (400693 / 434085),
    (136822 / 144695),
    (9773 / 10095),
    (430012 / 434085),
    (29319 / 28939),
    (449558 / 434085),
    (459331 / 434085),
    (156368 / 144695),
    (478877 / 434085)]
  zero := by decide +kernel
  increasing := by unfold StrictMono; decide +kernel

namespace Upper

def payout : ThresholdPayoff := contract

def hedge : TwoFixingHedge (Fin 12) (Fin 11) (Fin 11) where
  cash := (256659 / 250000)
  forward := 0
  first := ![
    0,
    0,
    0,
    0,
    0,
    (-1027749272727 / 1000000000000),
    0,
    0,
    0,
    0,
    0]
  last := ![
    (1287981 / 125000),
    (-7932118090909 / 500000000000),
    (4532638909091 / 1000000000000),
    0,
    0,
    0,
    (79057309091 / 200000000000),
    (632462727273 / 1000000000000),
    0,
    0,
    0]
  delta := ![
    (1027749272727 / 1000000000000),
    (1027749272727 / 1000000000000),
    (1027749272727 / 1000000000000),
    (1027749272727 / 1000000000000),
    (1027749272727 / 1000000000000),
    (1027749272727 / 1000000000000),
    0,
    0,
    0,
    0,
    0,
    0]

def cost : ℚ := (12534771652123684987 / 12192993375000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : hedge.verify firstStrip lastStrip payout firstGrid.cell lastGrid.cell cost = true := by
  decide +kernel

def certified : TwoFixingHedge.Instance 11 12 (Fin 11) (Fin 11) :=
  ⟨firstGrid, lastGrid, firstStrip, lastStrip, payout, hedge, cost, accepted⟩

theorem witness_gap :
    0 ≤ cost - (September1330.Fixings23Autocall.highLaw.price September1330.Fixings23Autocall.contract) ∧ cost - (September1330.Fixings23Autocall.highLaw.price September1330.Fixings23Autocall.contract) ≤ (1 / 100000 : ℚ) := by
  rw [September1330.Fixings23Autocall.high_price]
  decide +kernel

end Upper

namespace Lower

def payout : ThresholdPayoff := contract.scale (-1)

def hedge : TwoFixingHedge (Fin 12) (Fin 11) (Fin 11) where
  cash := (-256659 / 250000)
  forward := 0
  first := ![
    0,
    0,
    0,
    0,
    (635344213949 / 500000000000),
    (-635344213949 / 500000000000),
    0,
    0,
    0,
    0,
    0]
  last := ![
    0,
    (-1286470090909 / 200000000000),
    (7418907272727 / 1000000000000),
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

def cost : ℚ := (-2092774404060096725609 / 2097194860500000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : hedge.verify firstStrip lastStrip payout firstGrid.cell lastGrid.cell cost = true := by
  decide +kernel

def certified : TwoFixingHedge.Instance 11 12 (Fin 11) (Fin 11) :=
  ⟨firstGrid, lastGrid, firstStrip, lastStrip, payout, hedge, cost, accepted⟩

theorem witness_gap :
    0 ≤ cost - (-(September1330.Fixings23Autocall.lowLaw.price September1330.Fixings23Autocall.contract)) ∧ cost - (-(September1330.Fixings23Autocall.lowLaw.price September1330.Fixings23Autocall.contract)) ≤ (1 / 100000 : ℚ) := by
  rw [September1330.Fixings23Autocall.low_price]
  decide +kernel

end Lower

end Case084

namespace Case085

private def firstFixing : Fixing := { September1330.fixing2 with forward := (28987800 / 6581), discount := (19743 / 20000) }

private def lastFixing : Fixing := { September1330.fixing3 with forward := (43408500 / 9773), discount := (9773 / 10000) }

def contract : ThresholdPayoff := thresholdContract .memory firstFixing lastFixing

def firstStrip : FixingPutStrip (Fin 11) where
  strike := ![
    (85553 / 96626),
    (131620 / 144939),
    (269821 / 289878),
    (46067 / 48313),
    (282983 / 289878),
    (144782 / 144939),
    (98715 / 96626),
    (151363 / 144939),
    (309307 / 289878),
    (52648 / 48313),
    (322469 / 289878)]
  quote := ![
    ⟨some (2320 / 434817), some (2350 / 434817)⟩,
    ⟨some (3110 / 434817), some (350 / 48313)⟩,
    ⟨some (4250 / 434817), some (4300 / 434817)⟩,
    ⟨some (1960 / 144939), some (660 / 48313)⟩,
    ⟨some (8210 / 434817), some (8270 / 434817)⟩,
    ⟨some (11480 / 434817), some (11560 / 434817)⟩,
    ⟨some (1790 / 48313), some (16220 / 434817)⟩,
    ⟨some (7490 / 144939), some (2510 / 48313)⟩,
    ⟨some (30350 / 434817), some (10210 / 144939)⟩,
    ⟨some (39400 / 434817), some (39700 / 434817)⟩,
    ⟨some (48950 / 434817), some (49250 / 434817)⟩]

def lastStrip : FixingPutStrip (Fin 11) where
  strike := ![
    (127049 / 144695),
    (78184 / 86817),
    (400693 / 434085),
    (136822 / 144695),
    (9773 / 10095),
    (430012 / 434085),
    (29319 / 28939),
    (449558 / 434085),
    (459331 / 434085),
    (156368 / 144695),
    (478877 / 434085)]
  quote := ![
    ⟨some (298 / 28939), some (904 / 86817)⟩,
    ⟨some (1114 / 86817), some (1126 / 86817)⟩,
    ⟨some (466 / 28939), some (1412 / 86817)⟩,
    ⟨some (1766 / 86817), some (1784 / 86817)⟩,
    ⟨some (748 / 28939), some (2264 / 86817)⟩,
    ⟨some (2860 / 86817), some (2884 / 86817)⟩,
    ⟨some (1216 / 28939), some (3680 / 86817)⟩,
    ⟨some (4660 / 86817), some (4712 / 86817)⟩,
    ⟨some (5938 / 86817), some (5990 / 86817)⟩,
    ⟨some (7450 / 86817), some (7520 / 86817)⟩,
    ⟨some (3054 / 28939), some (3078 / 28939)⟩]

def firstGrid : RationalCutGrid 12 where
  cut := ![
    0,
    (85553 / 96626),
    (131620 / 144939),
    (269821 / 289878),
    (1375429 / 1449390),
    (46067 / 48313),
    (282983 / 289878),
    (144782 / 144939),
    (98715 / 96626),
    (151363 / 144939),
    (309307 / 289878),
    (52648 / 48313),
    (322469 / 289878)]
  zero := by decide +kernel
  increasing := by unfold StrictMono; decide +kernel

def lastGrid : RationalCutGrid 13 where
  cut := ![
    0,
    (127049 / 144695),
    (645018 / 723475),
    (78184 / 86817),
    (400693 / 434085),
    (2042557 / 2170425),
    (136822 / 144695),
    (9773 / 10095),
    (430012 / 434085),
    (29319 / 28939),
    (449558 / 434085),
    (459331 / 434085),
    (156368 / 144695),
    (478877 / 434085)]
  zero := by decide +kernel
  increasing := by unfold StrictMono; decide +kernel

namespace Upper

def payout : ThresholdPayoff := contract

def hedge : TwoFixingHedge (Fin 13) (Fin 11) (Fin 11) where
  cash := (147368829865651363 / 144939000000000000)
  forward := 0
  first := ![
    0,
    (1 / 1000000000000),
    (209870674759 / 500000000000),
    (-240827257797 / 250000000000),
    (80275752599 / 500000000000),
    (-323185019817 / 500000000000),
    0,
    (-1 / 1000000000000),
    0,
    0,
    0]
  last := ![
    (4408009737069 / 1000000000000),
    (-3538065843693 / 500000000000),
    (422409492539 / 100000000000),
    (-620486205883 / 200000000000),
    (900088014707 / 1000000000000),
    0,
    (9485370571 / 50000000000),
    (91332525643 / 200000000000),
    0,
    0,
    0]
  delta := ![
    (205877243221 / 200000000000),
    (205877243221 / 200000000000),
    (205877243221 / 200000000000),
    (205877243221 / 200000000000),
    (323185019817 / 500000000000),
    (129274007927 / 200000000000),
    (323185019817 / 500000000000),
    0,
    0,
    0,
    0,
    0,
    0]

def cost : ℚ := (295812688637770740607 / 292631841000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : hedge.verify firstStrip lastStrip payout firstGrid.cell lastGrid.cell cost = true := by
  decide +kernel

def certified : TwoFixingHedge.Instance 12 13 (Fin 11) (Fin 11) :=
  ⟨firstGrid, lastGrid, firstStrip, lastStrip, payout, hedge, cost, accepted⟩

theorem witness_gap :
    0 ≤ cost - (September1330.Fixings23Memory.highLaw.price September1330.Fixings23Memory.contract) ∧ cost - (September1330.Fixings23Memory.highLaw.price September1330.Fixings23Memory.contract) ≤ (1 / 100000 : ℚ) := by
  rw [September1330.Fixings23Memory.high_price]
  decide +kernel

end Upper

namespace Lower

def payout : ThresholdPayoff := contract.scale (-1)

def hedge : TwoFixingHedge (Fin 13) (Fin 11) (Fin 11) where
  cash := (-294737659730999333 / 289878000000000000)
  forward := 0
  first := ![
    0,
    0,
    0,
    (-1304451 / 1000000),
    (2162015926607 / 1000000000000),
    (-857564926607 / 1000000000000),
    0,
    0,
    0,
    0,
    0]
  last := ![
    0,
    (-1479835227273 / 500000000000),
    (493278409091 / 125000000000),
    (-260451 / 200000),
    (260451 / 200000),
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

def cost : ℚ := (-549325718969875658181 / 559251962800000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : hedge.verify firstStrip lastStrip payout firstGrid.cell lastGrid.cell cost = true := by
  decide +kernel

def certified : TwoFixingHedge.Instance 12 13 (Fin 11) (Fin 11) :=
  ⟨firstGrid, lastGrid, firstStrip, lastStrip, payout, hedge, cost, accepted⟩

theorem witness_gap :
    0 ≤ cost - (-(September1330.Fixings23Memory.lowLaw.price September1330.Fixings23Memory.contract)) ∧ cost - (-(September1330.Fixings23Memory.lowLaw.price September1330.Fixings23Memory.contract)) ≤ (1 / 100000 : ℚ) := by
  rw [September1330.Fixings23Memory.low_price]
  decide +kernel

end Lower

end Case085

namespace Case086

private def firstFixing : Fixing := { September1330.fixing0 with forward := (14520350 / 3317), discount := (9951 / 10000) }

private def lastFixing : Fixing := { September1330.fixing2 with forward := (28987800 / 6581), discount := (19743 / 20000) }

def contract : ThresholdPayoff := thresholdContract .autocall firstFixing lastFixing

def firstStrip : FixingPutStrip (Fin 21) where
  strike := ![
    (19902 / 22339),
    (262043 / 290407),
    (265360 / 290407),
    (268677 / 290407),
    (271994 / 290407),
    (275311 / 290407),
    (278628 / 290407),
    (281945 / 290407),
    (285262 / 290407),
    (288579 / 290407),
    (291896 / 290407),
    (3317 / 3263),
    (298530 / 290407),
    (23219 / 22339),
    (305164 / 290407),
    (308481 / 290407),
    (311798 / 290407),
    (315115 / 290407),
    (318432 / 290407),
    (321749 / 290407),
    (325066 / 290407)]
  quote := ![
    ⟨some (940 / 871221), some (980 / 871221)⟩,
    ⟨some (380 / 290407), some (1180 / 871221)⟩,
    ⟨some (480 / 290407), some (1480 / 871221)⟩,
    ⟨some (1840 / 871221), some (1880 / 871221)⟩,
    ⟨some (800 / 290407), some (2440 / 871221)⟩,
    ⟨some (3200 / 871221), some (3260 / 871221)⟩,
    ⟨some (4360 / 871221), some (340 / 67017)⟩,
    ⟨some (460 / 67017), some (6040 / 871221)⟩,
    ⟨some (2740 / 290407), some (8300 / 871221)⟩,
    ⟨some (11260 / 871221), some (11360 / 871221)⟩,
    ⟨some (15320 / 871221), some (5160 / 290407)⟩,
    ⟨some (20720 / 871221), some (6960 / 290407)⟩,
    ⟨some (9140 / 290407), some (27880 / 871221)⟩,
    ⟨some (35540 / 871221), some (12020 / 290407)⟩,
    ⟨some (44620 / 871221), some (45140 / 871221)⟩,
    ⟨some (54200 / 871221), some (54740 / 871221)⟩,
    ⟨some (63400 / 871221), some (21660 / 290407)⟩,
    ⟨some (73120 / 871221), some (1920 / 22339)⟩,
    ⟨some (83180 / 871221), some (84860 / 871221)⟩,
    ⟨some (31040 / 290407), some (94760 / 871221)⟩,
    ⟨some (103160 / 871221), some (104720 / 871221)⟩]

def lastStrip : FixingPutStrip (Fin 21) where
  strike := ![
    (85553 / 96626),
    (519899 / 579756),
    (131620 / 144939),
    (177687 / 193252),
    (269821 / 289878),
    (546223 / 579756),
    (46067 / 48313),
    (559385 / 579756),
    (282983 / 289878),
    (190849 / 193252),
    (144782 / 144939),
    (585709 / 579756),
    (98715 / 96626),
    (598871 / 579756),
    (151363 / 144939),
    (204011 / 193252),
    (309307 / 289878),
    (625195 / 579756),
    (52648 / 48313),
    (638357 / 579756),
    (322469 / 289878)]
  quote := ![
    ⟨some (2320 / 434817), some (2350 / 434817)⟩,
    ⟨some (2680 / 434817), some (2710 / 434817)⟩,
    ⟨some (3110 / 434817), some (350 / 48313)⟩,
    ⟨some (3640 / 434817), some (3670 / 434817)⟩,
    ⟨some (4250 / 434817), some (4300 / 434817)⟩,
    ⟨some (4990 / 434817), some (5050 / 434817)⟩,
    ⟨some (1960 / 144939), some (660 / 48313)⟩,
    ⟨some (6940 / 434817), some (7010 / 434817)⟩,
    ⟨some (8210 / 434817), some (8270 / 434817)⟩,
    ⟨some (9700 / 434817), some (9770 / 434817)⟩,
    ⟨some (11480 / 434817), some (11560 / 434817)⟩,
    ⟨some (13600 / 434817), some (13700 / 434817)⟩,
    ⟨some (1790 / 48313), some (16220 / 434817)⟩,
    ⟨some (19070 / 434817), some (19180 / 434817)⟩,
    ⟨some (7490 / 144939), some (2510 / 48313)⟩,
    ⟨some (2910 / 48313), some (26470 / 434817)⟩,
    ⟨some (30350 / 434817), some (10210 / 144939)⟩,
    ⟨some (34780 / 434817), some (11690 / 144939)⟩,
    ⟨some (39400 / 434817), some (39700 / 434817)⟩,
    ⟨some (44140 / 434817), some (44440 / 434817)⟩,
    ⟨some (48950 / 434817), some (49250 / 434817)⟩]

def firstGrid : RationalCutGrid 21 where
  cut := ![
    0,
    (19902 / 22339),
    (262043 / 290407),
    (265360 / 290407),
    (268677 / 290407),
    (271994 / 290407),
    (275311 / 290407),
    (278628 / 290407),
    (281945 / 290407),
    (285262 / 290407),
    (288579 / 290407),
    (291896 / 290407),
    (3317 / 3263),
    (298530 / 290407),
    (23219 / 22339),
    (305164 / 290407),
    (308481 / 290407),
    (311798 / 290407),
    (315115 / 290407),
    (318432 / 290407),
    (321749 / 290407),
    (325066 / 290407)]
  zero := by decide +kernel
  increasing := by unfold StrictMono; decide +kernel

def lastGrid : RationalCutGrid 22 where
  cut := ![
    0,
    (85553 / 96626),
    (519899 / 579756),
    (217173 / 241565),
    (131620 / 144939),
    (177687 / 193252),
    (269821 / 289878),
    (546223 / 579756),
    (46067 / 48313),
    (559385 / 579756),
    (282983 / 289878),
    (190849 / 193252),
    (144782 / 144939),
    (585709 / 579756),
    (98715 / 96626),
    (598871 / 579756),
    (151363 / 144939),
    (204011 / 193252),
    (309307 / 289878),
    (625195 / 579756),
    (52648 / 48313),
    (638357 / 579756),
    (322469 / 289878)]
  zero := by decide +kernel
  increasing := by unfold StrictMono; decide +kernel

namespace Upper

def payout : ThresholdPayoff := contract

def hedge : TwoFixingHedge (Fin 22) (Fin 21) (Fin 21) where
  cash := (87120909828902764415447 / 84182600346000000000000)
  forward := 0
  first := ![
    (3 / 200000000000),
    (9 / 250000000000),
    (-11 / 200000000000),
    (-33 / 1000000000000),
    (43 / 1000000000000),
    (13 / 500000000000),
    (-61 / 1000000000000),
    (29 / 500000000000),
    (-27 / 1000000000000),
    (-3 / 250000000000),
    (-624650901093 / 500000000000),
    (54302175823 / 250000000000),
    (1 / 200000000000),
    0,
    (-3 / 1000000000000),
    0,
    0,
    0,
    0,
    0,
    0]
  last := ![
    (12385117186789 / 1000000000000),
    (-6708605142833 / 500000000000),
    (-53 / 1000000000000),
    (11 / 250000000000),
    (-43 / 1000000000000),
    (23 / 1000000000000),
    (3 / 1000000000000),
    0,
    (-7 / 1000000000000),
    (1 / 1000000000000),
    0,
    (9 / 500000000000),
    (-3 / 200000000000),
    (206418619781 / 200000000000),
    (-1 / 1000000000000),
    0,
    (1 / 250000000000),
    0,
    0,
    (-1 / 1000000000000),
    0]
  delta := ![
    (516046549451 / 500000000000),
    (516046549451 / 500000000000),
    (1032093098901 / 1000000000000),
    (516046549451 / 500000000000),
    (1032093098907 / 1000000000000),
    (258023274727 / 250000000000),
    (516046549451 / 500000000000),
    (10320930989 / 10000000000),
    (129011637363 / 125000000000),
    (206418619781 / 200000000000),
    (516046549451 / 500000000000),
    (1 / 1000000000000),
    0,
    0,
    (1 / 1000000000000),
    0,
    0,
    0,
    0,
    0,
    0,
    0]

def cost : ℚ := (264646509945584609560301 / 252547801038000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : hedge.verify firstStrip lastStrip payout firstGrid.cell lastGrid.cell cost = true := by
  decide +kernel

def certified : TwoFixingHedge.Instance 21 22 (Fin 21) (Fin 21) :=
  ⟨firstGrid, lastGrid, firstStrip, lastStrip, payout, hedge, cost, accepted⟩

theorem reported_gap :
    0 ≤ cost - (3461633343011 / 3303379625000) ∧ cost - (3461633343011 / 3303379625000) ≤ (1 / 100000 : ℚ) := by
  decide +kernel

end Upper

namespace Lower

def payout : ThresholdPayoff := contract.scale (-1)

def hedge : TwoFixingHedge (Fin 22) (Fin 21) (Fin 21) where
  cash := (-17424181965672319836797 / 16836520069200000000000)
  forward := 0
  first := ![
    (-3 / 1000000000000),
    (1 / 100000000000),
    (-3 / 500000000000),
    (-9 / 1000000000000),
    (9 / 1000000000000),
    (1 / 250000000000),
    (-1 / 125000000000),
    0,
    (3 / 1000000000000),
    (546634050407 / 200000000000),
    (-546634050407 / 200000000000),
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
    (3715708909089 / 1000000000000),
    (-11147126727277 / 500000000000),
    (2445845625003 / 125000000000),
    (-19 / 1000000000000),
    (1 / 200000000000),
    0,
    0,
    0,
    0,
    (-1 / 250000000000),
    (1 / 200000000000),
    0,
    (3 / 1000000000000),
    (-1 / 250000000000),
    (1 / 1000000000000),
    (-1 / 500000000000),
    (1 / 500000000000),
    0,
    0,
    (-1 / 1000000000000),
    0]
  delta := ![
    0,
    0,
    0,
    0,
    0,
    (1 / 1000000000000),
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

def cost : ℚ := (-17222182324204075197149 / 16836520069200000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : hedge.verify firstStrip lastStrip payout firstGrid.cell lastGrid.cell cost = true := by
  decide +kernel

def certified : TwoFixingHedge.Instance 21 22 (Fin 21) (Fin 21) :=
  ⟨firstGrid, lastGrid, firstStrip, lastStrip, payout, hedge, cost, accepted⟩

theorem reported_gap :
    0 ≤ cost - (-1066367878588607 / 1042488320500000) ∧ cost - (-1066367878588607 / 1042488320500000) ≤ (1 / 100000 : ℚ) := by
  decide +kernel

end Lower

end Case086

namespace Case087

private def firstFixing : Fixing := { September1330.fixing0 with forward := (14520350 / 3317), discount := (9951 / 10000) }

private def lastFixing : Fixing := { September1330.fixing2 with forward := (28987800 / 6581), discount := (19743 / 20000) }

def contract : ThresholdPayoff := thresholdContract .autocall firstFixing lastFixing

def firstStrip : FixingPutStrip (Fin 6) where
  strike := ![
    (19902 / 22339),
    (271994 / 290407),
    (285262 / 290407),
    (298530 / 290407),
    (311798 / 290407),
    (325066 / 290407)]
  quote := ![
    ⟨some (940 / 871221), some (980 / 871221)⟩,
    ⟨some (800 / 290407), some (2440 / 871221)⟩,
    ⟨some (2740 / 290407), some (8300 / 871221)⟩,
    ⟨some (9140 / 290407), some (27880 / 871221)⟩,
    ⟨some (63400 / 871221), some (21660 / 290407)⟩,
    ⟨some (103160 / 871221), some (104720 / 871221)⟩]

def lastStrip : FixingPutStrip (Fin 6) where
  strike := ![
    (85553 / 96626),
    (269821 / 289878),
    (282983 / 289878),
    (98715 / 96626),
    (309307 / 289878),
    (322469 / 289878)]
  quote := ![
    ⟨some (2320 / 434817), some (2350 / 434817)⟩,
    ⟨some (4250 / 434817), some (4300 / 434817)⟩,
    ⟨some (8210 / 434817), some (8270 / 434817)⟩,
    ⟨some (1790 / 48313), some (16220 / 434817)⟩,
    ⟨some (30350 / 434817), some (10210 / 144939)⟩,
    ⟨some (48950 / 434817), some (49250 / 434817)⟩]

def firstGrid : RationalCutGrid 7 where
  cut := ![
    0,
    (19902 / 22339),
    (271994 / 290407),
    (285262 / 290407),
    (291896 / 290407),
    (298530 / 290407),
    (311798 / 290407),
    (325066 / 290407)]
  zero := by decide +kernel
  increasing := by unfold StrictMono; decide +kernel

def lastGrid : RationalCutGrid 7 where
  cut := ![
    0,
    (85553 / 96626),
    (217173 / 241565),
    (269821 / 289878),
    (282983 / 289878),
    (98715 / 96626),
    (309307 / 289878),
    (322469 / 289878)]
  zero := by decide +kernel
  increasing := by unfold StrictMono; decide +kernel

namespace Upper

def payout : ThresholdPayoff := contract

def hedge : TwoFixingHedge (Fin 8) (Fin 6) (Fin 6) where
  cash := (150271682964023219 / 145203500000000000)
  forward := 0
  first := ![
    (-1196668644257 / 1000000000000),
    (683292563009 / 1000000000000),
    (-1024938844513 / 500000000000),
    (1366585126017 / 1000000000000),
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
    (237172909091 / 200000000000),
    0,
    0,
    0,
    0,
    0,
    0,
    0]

def cost : ℚ := (153903810303639989 / 145203500000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : hedge.verify firstStrip lastStrip payout firstGrid.cell lastGrid.cell cost = true := by
  decide +kernel

def certified : TwoFixingHedge.Instance 7 7 (Fin 6) (Fin 6) :=
  ⟨firstGrid, lastGrid, firstStrip, lastStrip, payout, hedge, cost, accepted⟩

theorem reported_gap :
    0 ≤ cost - (207750790058947 / 196006505500000) ∧ cost - (207750790058947 / 196006505500000) ≤ (1 / 100000 : ℚ) := by
  decide +kernel

end Upper

namespace Lower

def payout : ThresholdPayoff := contract.scale (-1)

def hedge : TwoFixingHedge (Fin 8) (Fin 6) (Fin 6) where
  cash := (-650870195389 / 500000000000)
  forward := (239868016107 / 1000000000000)
  first := ![
    0,
    0,
    (239868016107 / 1000000000000),
    0,
    0,
    0]
  last := ![
    (-3281326521931 / 1000000000000),
    (248747618241 / 62500000000),
    0,
    0,
    0,
    (239868016107 / 1000000000000)]
  delta := ![
    0,
    0,
    0,
    0,
    (239868016107 / 1000000000000),
    (239868016107 / 1000000000000),
    (239868016107 / 1000000000000),
    0]

def cost : ℚ := (-127608280889666717281939 / 126273900519000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : hedge.verify firstStrip lastStrip payout firstGrid.cell lastGrid.cell cost = true := by
  decide +kernel

def certified : TwoFixingHedge.Instance 7 7 (Fin 6) (Fin 6) :=
  ⟨firstGrid, lastGrid, firstStrip, lastStrip, payout, hedge, cost, accepted⟩

theorem reported_gap :
    0 ≤ cost - (-554148676805073011284543 / 548353996270833681500000) ∧ cost - (-554148676805073011284543 / 548353996270833681500000) ≤ (1 / 100000 : ℚ) := by
  decide +kernel

end Lower

end Case087

end DufetelleMath.Examples.ArchivedSPXPrimal.SemiStatic.September1330
