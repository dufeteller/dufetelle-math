import Examples.ArchivedSPXDual.Common
import Examples.ArchivedSPXPrimal.February0939
import DufetelleMath.MathematicalFinance.TwoFixingHedgeCertificate
import Mathlib.Data.Fin.VecNotation

/-! Generated from the exact V13 portfolio data at the February0939 snapshot. -/

namespace DufetelleMath.Examples.ArchivedSPXPrimal.SemiStatic.February0939

open MathematicalFinance DufetelleMath.MeasureTheory DufetelleMath.Optimization
open scoped BigOperators

namespace Case000

private def firstFixing : Fixing := { February0939.fixing0 with forward := (2607600 / 571), discount := (3997 / 4000) }

private def lastFixing : Fixing := { February0939.fixing1 with forward := (11403275 / 2498), discount := (1249 / 1250) }

def contract : ThresholdPayoff := thresholdContract .autocall firstFixing lastFixing

def firstStrip : FixingPutStrip (Fin 11) where
  strike := ![
    (7423 / 8692),
    (5710 / 6519),
    (571 / 636),
    (3997 / 4346),
    (24553 / 26076),
    (6281 / 6519),
    (8565 / 8692),
    (13133 / 13038),
    (26837 / 26076),
    (2284 / 2173),
    (27979 / 26076)]
  quote := ![
    ⟨some (1 / 287), some (54 / 15211)⟩,
    ⟨some (208 / 45633), some (4 / 861)⟩,
    ⟨some (92 / 15211), some (40 / 6519)⟩,
    ⟨some (3 / 371), some (373 / 45633)⟩,
    ⟨some (165 / 15211), some (499 / 45633)⟩,
    ⟨some (223 / 15211), some (674 / 45633)⟩,
    ⟨some (304 / 15211), some (919 / 45633)⟩,
    ⟨some (1265 / 45633), some (8 / 287)⟩,
    ⟨some (1762 / 45633), some (606 / 15211)⟩,
    ⟨some (830 / 15211), some (2546 / 45633)⟩,
    ⟨some (3371 / 45633), some (490 / 6519)⟩]

def lastStrip : FixingPutStrip (Fin 11) where
  strike := ![
    (29976 / 35087),
    (399680 / 456131),
    (409672 / 456131),
    (419664 / 456131),
    (429656 / 456131),
    (439648 / 456131),
    (449640 / 456131),
    (459632 / 456131),
    (469624 / 456131),
    (479616 / 456131),
    (489608 / 456131)]
  quote := ![
    ⟨some (3140 / 456131), some (3190 / 456131)⟩,
    ⟨some (3920 / 456131), some (3970 / 456131)⟩,
    ⟨some (4910 / 456131), some (4970 / 456131)⟩,
    ⟨some (6160 / 456131), some (6230 / 456131)⟩,
    ⟨some (7750 / 456131), some (7830 / 456131)⟩,
    ⟨some (9780 / 456131), some (9860 / 456131)⟩,
    ⟨some (12410 / 456131), some (12500 / 456131)⟩,
    ⟨some (15920 / 456131), some (16030 / 456131)⟩,
    ⟨some (20550 / 456131), some (21160 / 456131)⟩,
    ⟨some (26770 / 456131), some (27660 / 456131)⟩,
    ⟨some (34690 / 456131), some (35690 / 456131)⟩]

def firstGrid : RationalCutGrid 11 where
  cut := ![
    0,
    (7423 / 8692),
    (5710 / 6519),
    (571 / 636),
    (3997 / 4346),
    (24553 / 26076),
    (6281 / 6519),
    (8565 / 8692),
    (13133 / 13038),
    (26837 / 26076),
    (2284 / 2173),
    (27979 / 26076)]
  zero := by decide +kernel
  increasing := by unfold StrictMono; decide +kernel

def lastGrid : RationalCutGrid 12 where
  cut := ![
    0,
    (29976 / 35087),
    (1978416 / 2280655),
    (399680 / 456131),
    (409672 / 456131),
    (419664 / 456131),
    (429656 / 456131),
    (439648 / 456131),
    (449640 / 456131),
    (459632 / 456131),
    (469624 / 456131),
    (479616 / 456131),
    (489608 / 456131)]
  zero := by decide +kernel
  increasing := by unfold StrictMono; decide +kernel

namespace Upper

def payout : ThresholdPayoff := contract

def hedge : TwoFixingHedge (Fin 12) (Fin 11) (Fin 11) where
  cash := (51961 / 50000)
  forward := 0
  first := ![
    0,
    0,
    0,
    0,
    0,
    (-450957 / 250000),
    (110799 / 156250),
    0,
    0,
    0,
    0]
  last := ![
    (12315537 / 1250000),
    (-9578751 / 625000),
    (1368393 / 312500),
    0,
    0,
    0,
    (1368393 / 1250000),
    0,
    0,
    0,
    0]
  delta := ![
    (1368393 / 1250000),
    (1368393 / 1250000),
    (1368393 / 1250000),
    (1368393 / 1250000),
    (1368393 / 1250000),
    (1368393 / 1250000),
    0,
    0,
    0,
    0,
    0,
    0]

def cost : ℚ := (9905782283 / 9506875000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : hedge.verify firstStrip lastStrip payout firstGrid.cell lastGrid.cell cost = true := by
  decide +kernel

def certified : TwoFixingHedge.Instance 11 12 (Fin 11) (Fin 11) :=
  ⟨firstGrid, lastGrid, firstStrip, lastStrip, payout, hedge, cost, accepted⟩

theorem witness_gap :
    0 ≤ cost - (February0939.Fixings01Autocall.highLaw.price February0939.Fixings01Autocall.contract) ∧ cost - (February0939.Fixings01Autocall.highLaw.price February0939.Fixings01Autocall.contract) ≤ (1 / 100000 : ℚ) := by
  rw [February0939.Fixings01Autocall.high_price]
  decide +kernel

end Upper

namespace Lower

def payout : ThresholdPayoff := contract.scale (-1)

def hedge : TwoFixingHedge (Fin 12) (Fin 11) (Fin 11) where
  cash := (-1030046454842542064987 / 991172663000000000000)
  forward := 0
  first := ![
    0,
    0,
    0,
    0,
    (455713492119 / 250000000000),
    (-455713492119 / 250000000000),
    0,
    0,
    0,
    0,
    0]
  last := ![
    0,
    (-6759032090909 / 1000000000000),
    (1559138690909 / 200000000000),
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

def cost : ℚ := (-7071118822773014678679 / 6938208641000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : hedge.verify firstStrip lastStrip payout firstGrid.cell lastGrid.cell cost = true := by
  decide +kernel

def certified : TwoFixingHedge.Instance 11 12 (Fin 11) (Fin 11) :=
  ⟨firstGrid, lastGrid, firstStrip, lastStrip, payout, hedge, cost, accepted⟩

theorem witness_gap :
    0 ≤ cost - (-(February0939.Fixings01Autocall.lowLaw.price February0939.Fixings01Autocall.contract)) ∧ cost - (-(February0939.Fixings01Autocall.lowLaw.price February0939.Fixings01Autocall.contract)) ≤ (1 / 100000 : ℚ) := by
  rw [February0939.Fixings01Autocall.low_price]
  decide +kernel

end Lower

end Case000

namespace Case001

private def firstFixing : Fixing := { February0939.fixing0 with forward := (2607600 / 571), discount := (3997 / 4000) }

private def lastFixing : Fixing := { February0939.fixing1 with forward := (11403275 / 2498), discount := (1249 / 1250) }

def contract : ThresholdPayoff := thresholdContract .memory firstFixing lastFixing

def firstStrip : FixingPutStrip (Fin 11) where
  strike := ![
    (7423 / 8692),
    (5710 / 6519),
    (571 / 636),
    (3997 / 4346),
    (24553 / 26076),
    (6281 / 6519),
    (8565 / 8692),
    (13133 / 13038),
    (26837 / 26076),
    (2284 / 2173),
    (27979 / 26076)]
  quote := ![
    ⟨some (1 / 287), some (54 / 15211)⟩,
    ⟨some (208 / 45633), some (4 / 861)⟩,
    ⟨some (92 / 15211), some (40 / 6519)⟩,
    ⟨some (3 / 371), some (373 / 45633)⟩,
    ⟨some (165 / 15211), some (499 / 45633)⟩,
    ⟨some (223 / 15211), some (674 / 45633)⟩,
    ⟨some (304 / 15211), some (919 / 45633)⟩,
    ⟨some (1265 / 45633), some (8 / 287)⟩,
    ⟨some (1762 / 45633), some (606 / 15211)⟩,
    ⟨some (830 / 15211), some (2546 / 45633)⟩,
    ⟨some (3371 / 45633), some (490 / 6519)⟩]

def lastStrip : FixingPutStrip (Fin 11) where
  strike := ![
    (29976 / 35087),
    (399680 / 456131),
    (409672 / 456131),
    (419664 / 456131),
    (429656 / 456131),
    (439648 / 456131),
    (449640 / 456131),
    (459632 / 456131),
    (469624 / 456131),
    (479616 / 456131),
    (489608 / 456131)]
  quote := ![
    ⟨some (3140 / 456131), some (3190 / 456131)⟩,
    ⟨some (3920 / 456131), some (3970 / 456131)⟩,
    ⟨some (4910 / 456131), some (4970 / 456131)⟩,
    ⟨some (6160 / 456131), some (6230 / 456131)⟩,
    ⟨some (7750 / 456131), some (7830 / 456131)⟩,
    ⟨some (9780 / 456131), some (9860 / 456131)⟩,
    ⟨some (12410 / 456131), some (12500 / 456131)⟩,
    ⟨some (15920 / 456131), some (16030 / 456131)⟩,
    ⟨some (20550 / 456131), some (21160 / 456131)⟩,
    ⟨some (26770 / 456131), some (27660 / 456131)⟩,
    ⟨some (34690 / 456131), some (35690 / 456131)⟩]

def firstGrid : RationalCutGrid 12 where
  cut := ![
    0,
    (7423 / 8692),
    (5710 / 6519),
    (571 / 636),
    (119339 / 130380),
    (3997 / 4346),
    (24553 / 26076),
    (6281 / 6519),
    (8565 / 8692),
    (13133 / 13038),
    (26837 / 26076),
    (2284 / 2173),
    (27979 / 26076)]
  zero := by decide +kernel
  increasing := by unfold StrictMono; decide +kernel

def lastGrid : RationalCutGrid 13 where
  cut := ![
    0,
    (29976 / 35087),
    (1978416 / 2280655),
    (399680 / 456131),
    (409672 / 456131),
    (2088328 / 2280655),
    (419664 / 456131),
    (429656 / 456131),
    (439648 / 456131),
    (449640 / 456131),
    (459632 / 456131),
    (469624 / 456131),
    (479616 / 456131),
    (489608 / 456131)]
  zero := by decide +kernel
  increasing := by unfold StrictMono; decide +kernel

namespace Upper

def payout : ThresholdPayoff := contract

def hedge : TwoFixingHedge (Fin 13) (Fin 11) (Fin 11) where
  cash := (244834118881896427969 / 237881439120000000000)
  forward := 0
  first := ![
    0,
    (-1 / 1000000000000),
    (6318740149 / 500000000000),
    (-30462446327 / 40000000000),
    (7932928731 / 62500000000),
    (-679002992119 / 500000000000),
    (43066500323 / 50000000000),
    0,
    0,
    0,
    0]
  last := ![
    (1094714399999 / 500000000000),
    (-752109337777 / 200000000000),
    (2784933161111 / 1000000000000),
    (-4105179 / 2000000),
    (1368393 / 4000000),
    0,
    (248337988889 / 500000000000),
    0,
    0,
    0,
    0]
  delta := ![
    (27966819899 / 25000000000),
    (27966819899 / 25000000000),
    (27966819899 / 25000000000),
    (1118672795959 / 1000000000000),
    (496675977777 / 1000000000000),
    (496675977777 / 1000000000000),
    (248337988889 / 500000000000),
    0,
    0,
    0,
    0,
    0,
    0]

def cost : ℚ := (14252109055931041846671 / 13876417282000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : hedge.verify firstStrip lastStrip payout firstGrid.cell lastGrid.cell cost = true := by
  decide +kernel

def certified : TwoFixingHedge.Instance 12 13 (Fin 11) (Fin 11) :=
  ⟨firstGrid, lastGrid, firstStrip, lastStrip, payout, hedge, cost, accepted⟩

theorem witness_gap :
    0 ≤ cost - (February0939.Fixings01Memory.highLaw.price February0939.Fixings01Memory.contract) ∧ cost - (February0939.Fixings01Memory.highLaw.price February0939.Fixings01Memory.contract) ≤ (1 / 100000 : ℚ) := by
  rw [February0939.Fixings01Memory.high_price]
  decide +kernel

end Upper

namespace Lower

def payout : ThresholdPayoff := contract.scale (-1)

def hedge : TwoFixingHedge (Fin 13) (Fin 11) (Fin 11) where
  cash := (-12241705944079256151863 / 11894071956000000000000)
  forward := 0
  first := ![
    0,
    0,
    0,
    (-136899 / 100000),
    (222719811223 / 125000000000),
    (-222713906451 / 1000000000000),
    0,
    0,
    0,
    (449591269 / 125000000000),
    (-38730262697 / 200000000000)]
  last := ![
    0,
    (-2957940424243 / 1000000000000),
    (760909440909 / 200000000000),
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    (190054583333 / 1000000000000)]
  delta := ![
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    (190054583333 / 1000000000000),
    (190054583333 / 1000000000000),
    (190054583333 / 1000000000000),
    (190054583333 / 1000000000000),
    (190054583333 / 1000000000000),
    0]

def cost : ℚ := (-1118194031853075485323 / 1110113382560000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : hedge.verify firstStrip lastStrip payout firstGrid.cell lastGrid.cell cost = true := by
  decide +kernel

def certified : TwoFixingHedge.Instance 12 13 (Fin 11) (Fin 11) :=
  ⟨firstGrid, lastGrid, firstStrip, lastStrip, payout, hedge, cost, accepted⟩

theorem witness_gap :
    0 ≤ cost - (-(February0939.Fixings01Memory.lowLaw.price February0939.Fixings01Memory.contract)) ∧ cost - (-(February0939.Fixings01Memory.lowLaw.price February0939.Fixings01Memory.contract)) ≤ (1 / 100000 : ℚ) := by
  rw [February0939.Fixings01Memory.low_price]
  decide +kernel

end Lower

end Case001

namespace Case002

private def firstFixing : Fixing := { February0939.fixing0 with forward := (2607600 / 571), discount := (3997 / 4000) }

private def lastFixing : Fixing := { February0939.fixing2 with forward := (22777650 / 4993), discount := (4993 / 5000) }

def contract : ThresholdPayoff := thresholdContract .autocall firstFixing lastFixing

def firstStrip : FixingPutStrip (Fin 11) where
  strike := ![
    (7423 / 8692),
    (5710 / 6519),
    (571 / 636),
    (3997 / 4346),
    (24553 / 26076),
    (6281 / 6519),
    (8565 / 8692),
    (13133 / 13038),
    (26837 / 26076),
    (2284 / 2173),
    (27979 / 26076)]
  quote := ![
    ⟨some (1 / 287), some (54 / 15211)⟩,
    ⟨some (208 / 45633), some (4 / 861)⟩,
    ⟨some (92 / 15211), some (40 / 6519)⟩,
    ⟨some (3 / 371), some (373 / 45633)⟩,
    ⟨some (165 / 15211), some (499 / 45633)⟩,
    ⟨some (223 / 15211), some (674 / 45633)⟩,
    ⟨some (304 / 15211), some (919 / 45633)⟩,
    ⟨some (1265 / 45633), some (8 / 287)⟩,
    ⟨some (1762 / 45633), some (606 / 15211)⟩,
    ⟨some (830 / 15211), some (2546 / 45633)⟩,
    ⟨some (3371 / 45633), some (490 / 6519)⟩]

def lastStrip : FixingPutStrip (Fin 11) where
  strike := ![
    (129818 / 151851),
    (399440 / 455553),
    (409426 / 455553),
    (19972 / 21693),
    (429398 / 455553),
    (439384 / 455553),
    (49930 / 50617),
    (459356 / 455553),
    (469342 / 455553),
    (159776 / 151851),
    (9986 / 9297)]
  quote := ![
    ⟨some (5300 / 455553), some (1790 / 151851)⟩,
    ⟨some (6380 / 455553), some (6460 / 455553)⟩,
    ⟨some (7690 / 455553), some (7780 / 455553)⟩,
    ⟨some (1030 / 50617), some (1040 / 50617)⟩,
    ⟨some (11150 / 455553), some (1250 / 50617)⟩,
    ⟨some (13400 / 455553), some (1930 / 65079)⟩,
    ⟨some (110 / 3099), some (16300 / 455553)⟩,
    ⟨some (19700 / 455553), some (6610 / 151851)⟩,
    ⟨some (23960 / 455553), some (24620 / 455553)⟩,
    ⟨some (4250 / 65079), some (10180 / 151851)⟩,
    ⟨some (36910 / 455553), some (37750 / 455553)⟩]

def firstGrid : RationalCutGrid 11 where
  cut := ![
    0,
    (7423 / 8692),
    (5710 / 6519),
    (571 / 636),
    (3997 / 4346),
    (24553 / 26076),
    (6281 / 6519),
    (8565 / 8692),
    (13133 / 13038),
    (26837 / 26076),
    (2284 / 2173),
    (27979 / 26076)]
  zero := by decide +kernel
  increasing := by unfold StrictMono; decide +kernel

def lastGrid : RationalCutGrid 12 where
  cut := ![
    0,
    (129818 / 151851),
    (219692 / 253085),
    (399440 / 455553),
    (409426 / 455553),
    (19972 / 21693),
    (429398 / 455553),
    (439384 / 455553),
    (49930 / 50617),
    (459356 / 455553),
    (469342 / 455553),
    (159776 / 151851),
    (9986 / 9297)]
  zero := by decide +kernel
  increasing := by unfold StrictMono; decide +kernel

namespace Upper

def payout : ThresholdPayoff := contract

def hedge : TwoFixingHedge (Fin 12) (Fin 11) (Fin 11) where
  cash := (51961 / 50000)
  forward := 0
  first := ![
    0,
    0,
    0,
    0,
    0,
    (-435351 / 250000),
    (50631 / 78125),
    0,
    0,
    0,
    0]
  last := ![
    (12299931 / 1250000),
    (-9566613 / 625000),
    (1366659 / 312500),
    0,
    0,
    0,
    (1366659 / 1250000),
    0,
    0,
    0,
    0]
  delta := ![
    (1366659 / 1250000),
    (1366659 / 1250000),
    (1366659 / 1250000),
    (1366659 / 1250000),
    (1366659 / 1250000),
    (1366659 / 1250000),
    0,
    0,
    0,
    0,
    0,
    0]

def cost : ℚ := (707701161 / 679062500)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : hedge.verify firstStrip lastStrip payout firstGrid.cell lastGrid.cell cost = true := by
  decide +kernel

def certified : TwoFixingHedge.Instance 11 12 (Fin 11) (Fin 11) :=
  ⟨firstGrid, lastGrid, firstStrip, lastStrip, payout, hedge, cost, accepted⟩

theorem witness_gap :
    0 ≤ cost - (February0939.Fixings02Autocall.highLaw.price February0939.Fixings02Autocall.contract) ∧ cost - (February0939.Fixings02Autocall.highLaw.price February0939.Fixings02Autocall.contract) ≤ (1 / 100000 : ℚ) := by
  rw [February0939.Fixings02Autocall.high_price]
  decide +kernel

end Upper

namespace Lower

def payout : ThresholdPayoff := contract.scale (-1)

def hedge : TwoFixingHedge (Fin 12) (Fin 11) (Fin 11) where
  cash := (-4516450119999871 / 4346000000000000)
  forward := 0
  first := ![
    0,
    0,
    0,
    0,
    (296326201357 / 1000000000000),
    0,
    0,
    0,
    0,
    (3826095513 / 250000000000),
    (-311630583409 / 1000000000000)]
  last := ![
    0,
    (-1094964392741 / 250000000000),
    (63985988711 / 12500000000),
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    (296326201357 / 1000000000000)]
  delta := ![
    0,
    0,
    0,
    0,
    0,
    0,
    (296326201357 / 1000000000000),
    (296326201357 / 1000000000000),
    (296326201357 / 1000000000000),
    (296326201357 / 1000000000000),
    (296326201357 / 1000000000000),
    0]

def cost : ℚ := (-1994701569928665725227 / 1979833338000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : hedge.verify firstStrip lastStrip payout firstGrid.cell lastGrid.cell cost = true := by
  decide +kernel

def certified : TwoFixingHedge.Instance 11 12 (Fin 11) (Fin 11) :=
  ⟨firstGrid, lastGrid, firstStrip, lastStrip, payout, hedge, cost, accepted⟩

theorem witness_gap :
    0 ≤ cost - (-(February0939.Fixings02Autocall.lowLaw.price February0939.Fixings02Autocall.contract)) ∧ cost - (-(February0939.Fixings02Autocall.lowLaw.price February0939.Fixings02Autocall.contract)) ≤ (1 / 100000 : ℚ) := by
  rw [February0939.Fixings02Autocall.low_price]
  decide +kernel

end Lower

end Case002

namespace Case003

private def firstFixing : Fixing := { February0939.fixing0 with forward := (2607600 / 571), discount := (3997 / 4000) }

private def lastFixing : Fixing := { February0939.fixing2 with forward := (22777650 / 4993), discount := (4993 / 5000) }

def contract : ThresholdPayoff := thresholdContract .memory firstFixing lastFixing

def firstStrip : FixingPutStrip (Fin 11) where
  strike := ![
    (7423 / 8692),
    (5710 / 6519),
    (571 / 636),
    (3997 / 4346),
    (24553 / 26076),
    (6281 / 6519),
    (8565 / 8692),
    (13133 / 13038),
    (26837 / 26076),
    (2284 / 2173),
    (27979 / 26076)]
  quote := ![
    ⟨some (1 / 287), some (54 / 15211)⟩,
    ⟨some (208 / 45633), some (4 / 861)⟩,
    ⟨some (92 / 15211), some (40 / 6519)⟩,
    ⟨some (3 / 371), some (373 / 45633)⟩,
    ⟨some (165 / 15211), some (499 / 45633)⟩,
    ⟨some (223 / 15211), some (674 / 45633)⟩,
    ⟨some (304 / 15211), some (919 / 45633)⟩,
    ⟨some (1265 / 45633), some (8 / 287)⟩,
    ⟨some (1762 / 45633), some (606 / 15211)⟩,
    ⟨some (830 / 15211), some (2546 / 45633)⟩,
    ⟨some (3371 / 45633), some (490 / 6519)⟩]

def lastStrip : FixingPutStrip (Fin 11) where
  strike := ![
    (129818 / 151851),
    (399440 / 455553),
    (409426 / 455553),
    (19972 / 21693),
    (429398 / 455553),
    (439384 / 455553),
    (49930 / 50617),
    (459356 / 455553),
    (469342 / 455553),
    (159776 / 151851),
    (9986 / 9297)]
  quote := ![
    ⟨some (5300 / 455553), some (1790 / 151851)⟩,
    ⟨some (6380 / 455553), some (6460 / 455553)⟩,
    ⟨some (7690 / 455553), some (7780 / 455553)⟩,
    ⟨some (1030 / 50617), some (1040 / 50617)⟩,
    ⟨some (11150 / 455553), some (1250 / 50617)⟩,
    ⟨some (13400 / 455553), some (1930 / 65079)⟩,
    ⟨some (110 / 3099), some (16300 / 455553)⟩,
    ⟨some (19700 / 455553), some (6610 / 151851)⟩,
    ⟨some (23960 / 455553), some (24620 / 455553)⟩,
    ⟨some (4250 / 65079), some (10180 / 151851)⟩,
    ⟨some (36910 / 455553), some (37750 / 455553)⟩]

def firstGrid : RationalCutGrid 12 where
  cut := ![
    0,
    (7423 / 8692),
    (5710 / 6519),
    (571 / 636),
    (119339 / 130380),
    (3997 / 4346),
    (24553 / 26076),
    (6281 / 6519),
    (8565 / 8692),
    (13133 / 13038),
    (26837 / 26076),
    (2284 / 2173),
    (27979 / 26076)]
  zero := by decide +kernel
  increasing := by unfold StrictMono; decide +kernel

def lastGrid : RationalCutGrid 13 where
  cut := ![
    0,
    (129818 / 151851),
    (219692 / 253085),
    (399440 / 455553),
    (409426 / 455553),
    (2087074 / 2277765),
    (19972 / 21693),
    (429398 / 455553),
    (439384 / 455553),
    (49930 / 50617),
    (459356 / 455553),
    (469342 / 455553),
    (159776 / 151851),
    (9986 / 9297)]
  zero := by decide +kernel
  increasing := by unfold StrictMono; decide +kernel

namespace Upper

def payout : ThresholdPayoff := contract

def hedge : TwoFixingHedge (Fin 13) (Fin 11) (Fin 11) where
  cash := (2037698916901787351993 / 1979833338000000000000)
  forward := 0
  first := ![
    0,
    (-3 / 500000000000),
    (8831185971 / 250000000000),
    (-19696001407 / 25000000000),
    (65653338019 / 500000000000),
    (-1314887795097 / 1000000000000),
    (409420597549 / 500000000000),
    0,
    0,
    0,
    0]
  last := ![
    (546663600003 / 250000000000),
    (-2519601777793 / 1000000000000),
    0,
    (-195719066673 / 1000000000000),
    (16309922227 / 500000000000),
    0,
    (496046599999 / 1000000000000),
    0,
    0,
    0,
    0]
  delta := ![
    (1117255236363 / 1000000000000),
    (279313809091 / 250000000000),
    (1117255236371 / 1000000000000),
    (1117255236371 / 1000000000000),
    (248023300001 / 500000000000),
    (496046599999 / 1000000000000),
    (496046599999 / 1000000000000),
    0,
    0,
    0,
    0,
    0,
    0]

def cost : ℚ := (677620423408268947057 / 659944446000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : hedge.verify firstStrip lastStrip payout firstGrid.cell lastGrid.cell cost = true := by
  decide +kernel

def certified : TwoFixingHedge.Instance 12 13 (Fin 11) (Fin 11) :=
  ⟨firstGrid, lastGrid, firstStrip, lastStrip, payout, hedge, cost, accepted⟩

theorem witness_gap :
    0 ≤ cost - (February0939.Fixings02Memory.highLaw.price February0939.Fixings02Memory.contract) ∧ cost - (February0939.Fixings02Memory.highLaw.price February0939.Fixings02Memory.contract) ≤ (1 / 100000 : ℚ) := by
  rw [February0939.Fixings02Memory.high_price]
  decide +kernel

end Upper

namespace Lower

def payout : ThresholdPayoff := contract.scale (-1)

def hedge : TwoFixingHedge (Fin 13) (Fin 11) (Fin 11) where
  cash := (-1455499226347396230463 / 1414166670000000000000)
  forward := 0
  first := ![
    0,
    0,
    0,
    (-136899 / 100000),
    (795077768531 / 500000000000),
    0,
    0,
    0,
    0,
    (5711276729 / 500000000000),
    (-5814702263 / 25000000000)]
  last := ![
    0,
    (-2703377885319 / 1000000000000),
    (351756007553 / 100000000000),
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    (110582768531 / 500000000000)]
  delta := ![
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    (110582768531 / 500000000000),
    (110582768531 / 500000000000),
    (110582768531 / 500000000000),
    (110582768531 / 500000000000),
    (110582768531 / 500000000000),
    0]

def cost : ℚ := (-1412630320211866870123 / 1414166670000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : hedge.verify firstStrip lastStrip payout firstGrid.cell lastGrid.cell cost = true := by
  decide +kernel

def certified : TwoFixingHedge.Instance 12 13 (Fin 11) (Fin 11) :=
  ⟨firstGrid, lastGrid, firstStrip, lastStrip, payout, hedge, cost, accepted⟩

theorem witness_gap :
    0 ≤ cost - (-(February0939.Fixings02Memory.lowLaw.price February0939.Fixings02Memory.contract)) ∧ cost - (-(February0939.Fixings02Memory.lowLaw.price February0939.Fixings02Memory.contract)) ≤ (1 / 100000 : ℚ) := by
  rw [February0939.Fixings02Memory.low_price]
  decide +kernel

end Lower

end Case003

namespace Case004

private def firstFixing : Fixing := { February0939.fixing0 with forward := (2607600 / 571), discount := (3997 / 4000) }

private def lastFixing : Fixing := { February0939.fixing3 with forward := (4546160 / 997), discount := (997 / 1000) }

def contract : ThresholdPayoff := thresholdContract .autocall firstFixing lastFixing

def firstStrip : FixingPutStrip (Fin 11) where
  strike := ![
    (7423 / 8692),
    (5710 / 6519),
    (571 / 636),
    (3997 / 4346),
    (24553 / 26076),
    (6281 / 6519),
    (8565 / 8692),
    (13133 / 13038),
    (26837 / 26076),
    (2284 / 2173),
    (27979 / 26076)]
  quote := ![
    ⟨some (1 / 287), some (54 / 15211)⟩,
    ⟨some (208 / 45633), some (4 / 861)⟩,
    ⟨some (92 / 15211), some (40 / 6519)⟩,
    ⟨some (3 / 371), some (373 / 45633)⟩,
    ⟨some (165 / 15211), some (499 / 45633)⟩,
    ⟨some (223 / 15211), some (674 / 45633)⟩,
    ⟨some (304 / 15211), some (919 / 45633)⟩,
    ⟨some (1265 / 45633), some (8 / 287)⟩,
    ⟨some (1762 / 45633), some (606 / 15211)⟩,
    ⟨some (830 / 15211), some (2546 / 45633)⟩,
    ⟨some (3371 / 45633), some (490 / 6519)⟩]

def lastStrip : FixingPutStrip (Fin 11) where
  strike := ![
    (194415 / 227308),
    (49850 / 56827),
    (204385 / 227308),
    (104685 / 113654),
    (214355 / 227308),
    (54835 / 56827),
    (224325 / 227308),
    (114655 / 113654),
    (234295 / 227308),
    (59820 / 56827),
    (244265 / 227308)]
  quote := ![
    ⟨some (4215 / 227308), some (4265 / 227308)⟩,
    ⟨some (4935 / 227308), some (2495 / 113654)⟩,
    ⟨some (5775 / 227308), some (2915 / 113654)⟩,
    ⟨some (3365 / 113654), some (3395 / 113654)⟩,
    ⟨some (7825 / 227308), some (7895 / 227308)⟩,
    ⟨some (2275 / 56827), some (9165 / 227308)⟩,
    ⟨some (10565 / 227308), some (5325 / 113654)⟩,
    ⟨some (6165 / 113654), some (3105 / 56827)⟩,
    ⟨some (3615 / 56827), some (7275 / 113654)⟩,
    ⟨some (16935 / 227308), some (17335 / 227308)⟩,
    ⟨some (20125 / 227308), some (20485 / 227308)⟩]

def firstGrid : RationalCutGrid 11 where
  cut := ![
    0,
    (7423 / 8692),
    (5710 / 6519),
    (571 / 636),
    (3997 / 4346),
    (24553 / 26076),
    (6281 / 6519),
    (8565 / 8692),
    (13133 / 13038),
    (26837 / 26076),
    (2284 / 2173),
    (27979 / 26076)]
  zero := by decide +kernel
  increasing := by unfold StrictMono; decide +kernel

def lastGrid : RationalCutGrid 12 where
  cut := ![
    0,
    (194415 / 227308),
    (98703 / 113654),
    (49850 / 56827),
    (204385 / 227308),
    (104685 / 113654),
    (214355 / 227308),
    (54835 / 56827),
    (224325 / 227308),
    (114655 / 113654),
    (234295 / 227308),
    (59820 / 56827),
    (244265 / 227308)]
  zero := by decide +kernel
  increasing := by unfold StrictMono; decide +kernel

namespace Upper

def payout : ThresholdPayoff := contract

def hedge : TwoFixingHedge (Fin 12) (Fin 11) (Fin 11) where
  cash := (51961 / 50000)
  forward := 0
  first := ![
    0,
    0,
    0,
    0,
    0,
    (-102513 / 62500),
    (171603 / 312500),
    0,
    0,
    0,
    0]
  last := ![
    (1534329 / 156250),
    (-1193367 / 78125),
    (340962 / 78125),
    0,
    0,
    0,
    (170481 / 156250),
    0,
    0,
    0,
    0]
  delta := ![
    (170481 / 156250),
    (170481 / 156250),
    (170481 / 156250),
    (170481 / 156250),
    (170481 / 156250),
    (170481 / 156250),
    0,
    0,
    0,
    0,
    0,
    0]

def cost : ℚ := (19810515661 / 19013750000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : hedge.verify firstStrip lastStrip payout firstGrid.cell lastGrid.cell cost = true := by
  decide +kernel

def certified : TwoFixingHedge.Instance 11 12 (Fin 11) (Fin 11) :=
  ⟨firstGrid, lastGrid, firstStrip, lastStrip, payout, hedge, cost, accepted⟩

theorem witness_gap :
    0 ≤ cost - (February0939.Fixings03Autocall.highLaw.price February0939.Fixings03Autocall.contract) ∧ cost - (February0939.Fixings03Autocall.highLaw.price February0939.Fixings03Autocall.contract) ≤ (1 / 100000 : ℚ) := by
  rw [February0939.Fixings03Autocall.high_price]
  decide +kernel

end Upper

namespace Lower

def payout : ThresholdPayoff := contract.scale (-1)

def hedge : TwoFixingHedge (Fin 12) (Fin 11) (Fin 11) where
  cash := (-384984466453795630667 / 370455213000000000000)
  forward := 0
  first := ![
    0,
    0,
    0,
    0,
    0,
    0,
    (5260039371 / 12500000000),
    0,
    0,
    (7783995679 / 250000000000),
    (-112984783099 / 250000000000)]
  last := ![
    0,
    (-1685078674007 / 500000000000),
    (497821547519 / 125000000000),
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    (5260039371 / 12500000000)]
  delta := ![
    0,
    0,
    0,
    0,
    0,
    0,
    (5260039371 / 12500000000),
    (5260039371 / 12500000000),
    (5260039371 / 12500000000),
    (5260039371 / 12500000000),
    (5260039371 / 12500000000),
    0]

def cost : ℚ := (-5163004761921320410723 / 5186372982000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : hedge.verify firstStrip lastStrip payout firstGrid.cell lastGrid.cell cost = true := by
  decide +kernel

def certified : TwoFixingHedge.Instance 11 12 (Fin 11) (Fin 11) :=
  ⟨firstGrid, lastGrid, firstStrip, lastStrip, payout, hedge, cost, accepted⟩

theorem witness_gap :
    0 ≤ cost - (-(February0939.Fixings03Autocall.lowLaw.price February0939.Fixings03Autocall.contract)) ∧ cost - (-(February0939.Fixings03Autocall.lowLaw.price February0939.Fixings03Autocall.contract)) ≤ (1 / 100000 : ℚ) := by
  rw [February0939.Fixings03Autocall.low_price]
  decide +kernel

end Lower

end Case004

namespace Case005

private def firstFixing : Fixing := { February0939.fixing0 with forward := (2607600 / 571), discount := (3997 / 4000) }

private def lastFixing : Fixing := { February0939.fixing3 with forward := (4546160 / 997), discount := (997 / 1000) }

def contract : ThresholdPayoff := thresholdContract .memory firstFixing lastFixing

def firstStrip : FixingPutStrip (Fin 11) where
  strike := ![
    (7423 / 8692),
    (5710 / 6519),
    (571 / 636),
    (3997 / 4346),
    (24553 / 26076),
    (6281 / 6519),
    (8565 / 8692),
    (13133 / 13038),
    (26837 / 26076),
    (2284 / 2173),
    (27979 / 26076)]
  quote := ![
    ⟨some (1 / 287), some (54 / 15211)⟩,
    ⟨some (208 / 45633), some (4 / 861)⟩,
    ⟨some (92 / 15211), some (40 / 6519)⟩,
    ⟨some (3 / 371), some (373 / 45633)⟩,
    ⟨some (165 / 15211), some (499 / 45633)⟩,
    ⟨some (223 / 15211), some (674 / 45633)⟩,
    ⟨some (304 / 15211), some (919 / 45633)⟩,
    ⟨some (1265 / 45633), some (8 / 287)⟩,
    ⟨some (1762 / 45633), some (606 / 15211)⟩,
    ⟨some (830 / 15211), some (2546 / 45633)⟩,
    ⟨some (3371 / 45633), some (490 / 6519)⟩]

def lastStrip : FixingPutStrip (Fin 11) where
  strike := ![
    (194415 / 227308),
    (49850 / 56827),
    (204385 / 227308),
    (104685 / 113654),
    (214355 / 227308),
    (54835 / 56827),
    (224325 / 227308),
    (114655 / 113654),
    (234295 / 227308),
    (59820 / 56827),
    (244265 / 227308)]
  quote := ![
    ⟨some (4215 / 227308), some (4265 / 227308)⟩,
    ⟨some (4935 / 227308), some (2495 / 113654)⟩,
    ⟨some (5775 / 227308), some (2915 / 113654)⟩,
    ⟨some (3365 / 113654), some (3395 / 113654)⟩,
    ⟨some (7825 / 227308), some (7895 / 227308)⟩,
    ⟨some (2275 / 56827), some (9165 / 227308)⟩,
    ⟨some (10565 / 227308), some (5325 / 113654)⟩,
    ⟨some (6165 / 113654), some (3105 / 56827)⟩,
    ⟨some (3615 / 56827), some (7275 / 113654)⟩,
    ⟨some (16935 / 227308), some (17335 / 227308)⟩,
    ⟨some (20125 / 227308), some (20485 / 227308)⟩]

def firstGrid : RationalCutGrid 12 where
  cut := ![
    0,
    (7423 / 8692),
    (5710 / 6519),
    (571 / 636),
    (119339 / 130380),
    (3997 / 4346),
    (24553 / 26076),
    (6281 / 6519),
    (8565 / 8692),
    (13133 / 13038),
    (26837 / 26076),
    (2284 / 2173),
    (27979 / 26076)]
  zero := by decide +kernel
  increasing := by unfold StrictMono; decide +kernel

def lastGrid : RationalCutGrid 13 where
  cut := ![
    0,
    (194415 / 227308),
    (98703 / 113654),
    (49850 / 56827),
    (204385 / 227308),
    (208373 / 227308),
    (104685 / 113654),
    (214355 / 227308),
    (54835 / 56827),
    (224325 / 227308),
    (114655 / 113654),
    (234295 / 227308),
    (59820 / 56827),
    (244265 / 227308)]
  zero := by decide +kernel
  increasing := by unfold StrictMono; decide +kernel

namespace Upper

def payout : ThresholdPayoff := contract

def hedge : TwoFixingHedge (Fin 13) (Fin 11) (Fin 11) where
  cash := (23395164457020937 / 22730800000000000)
  forward := 0
  first := ![
    0,
    0,
    (26382681699 / 500000000000),
    (-403617763493 / 500000000000),
    (67269627249 / 500000000000),
    (-614759145359 / 500000000000),
    (734491979607 / 1000000000000),
    0,
    0,
    0,
    0]
  last := ![
    (170481 / 78125),
    (-100576774321 / 40000000000),
    0,
    (-24414562963 / 125000000000),
    (32552750617 / 1000000000000),
    0,
    (495026311111 / 1000000000000),
    0,
    0,
    0,
    0]
  delta := ![
    (557478610101 / 500000000000),
    (557478610101 / 500000000000),
    (557478610101 / 500000000000),
    (557478610101 / 500000000000),
    (495026311111 / 1000000000000),
    (495026311111 / 1000000000000),
    (495026311111 / 1000000000000),
    0,
    0,
    0,
    0,
    0,
    0]

def cost : ℚ := (887005561229169929751 / 864395497000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : hedge.verify firstStrip lastStrip payout firstGrid.cell lastGrid.cell cost = true := by
  decide +kernel

def certified : TwoFixingHedge.Instance 12 13 (Fin 11) (Fin 11) :=
  ⟨firstGrid, lastGrid, firstStrip, lastStrip, payout, hedge, cost, accepted⟩

theorem witness_gap :
    0 ≤ cost - (February0939.Fixings03Memory.highLaw.price February0939.Fixings03Memory.contract) ∧ cost - (February0939.Fixings03Memory.highLaw.price February0939.Fixings03Memory.contract) ≤ (1 / 100000 : ℚ) := by
  rw [February0939.Fixings03Memory.high_price]
  decide +kernel

end Upper

namespace Lower

def payout : ThresholdPayoff := contract.scale (-1)

def hedge : TwoFixingHedge (Fin 13) (Fin 11) (Fin 11) where
  cash := (-762565385475757887991 / 740910426000000000000)
  forward := 0
  first := ![
    0,
    0,
    0,
    (-136899 / 100000),
    (136899 / 100000),
    0,
    (310053679279 / 1000000000000),
    0,
    0,
    (22941429993 / 1000000000000),
    (-41624388659 / 125000000000)]
  last := ![
    0,
    (-1983073111219 / 1000000000000),
    (1353118806879 / 500000000000),
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    (310053679279 / 1000000000000)]
  delta := ![
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    (310053679279 / 1000000000000),
    (310053679279 / 1000000000000),
    (310053679279 / 1000000000000),
    (310053679279 / 1000000000000),
    (310053679279 / 1000000000000),
    0]

def cost : ℚ := (-854113061003440418139 / 864395497000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : hedge.verify firstStrip lastStrip payout firstGrid.cell lastGrid.cell cost = true := by
  decide +kernel

def certified : TwoFixingHedge.Instance 12 13 (Fin 11) (Fin 11) :=
  ⟨firstGrid, lastGrid, firstStrip, lastStrip, payout, hedge, cost, accepted⟩

theorem witness_gap :
    0 ≤ cost - (-(February0939.Fixings03Memory.lowLaw.price February0939.Fixings03Memory.contract)) ∧ cost - (-(February0939.Fixings03Memory.lowLaw.price February0939.Fixings03Memory.contract)) ≤ (1 / 100000 : ℚ) := by
  rw [February0939.Fixings03Memory.low_price]
  decide +kernel

end Lower

end Case005

namespace Case006

private def firstFixing : Fixing := { February0939.fixing1 with forward := (11403275 / 2498), discount := (1249 / 1250) }

private def lastFixing : Fixing := { February0939.fixing2 with forward := (22777650 / 4993), discount := (4993 / 5000) }

def contract : ThresholdPayoff := thresholdContract .autocall firstFixing lastFixing

def firstStrip : FixingPutStrip (Fin 11) where
  strike := ![
    (29976 / 35087),
    (399680 / 456131),
    (409672 / 456131),
    (419664 / 456131),
    (429656 / 456131),
    (439648 / 456131),
    (449640 / 456131),
    (459632 / 456131),
    (469624 / 456131),
    (479616 / 456131),
    (489608 / 456131)]
  quote := ![
    ⟨some (3140 / 456131), some (3190 / 456131)⟩,
    ⟨some (3920 / 456131), some (3970 / 456131)⟩,
    ⟨some (4910 / 456131), some (4970 / 456131)⟩,
    ⟨some (6160 / 456131), some (6230 / 456131)⟩,
    ⟨some (7750 / 456131), some (7830 / 456131)⟩,
    ⟨some (9780 / 456131), some (9860 / 456131)⟩,
    ⟨some (12410 / 456131), some (12500 / 456131)⟩,
    ⟨some (15920 / 456131), some (16030 / 456131)⟩,
    ⟨some (20550 / 456131), some (21160 / 456131)⟩,
    ⟨some (26770 / 456131), some (27660 / 456131)⟩,
    ⟨some (34690 / 456131), some (35690 / 456131)⟩]

def lastStrip : FixingPutStrip (Fin 11) where
  strike := ![
    (129818 / 151851),
    (399440 / 455553),
    (409426 / 455553),
    (19972 / 21693),
    (429398 / 455553),
    (439384 / 455553),
    (49930 / 50617),
    (459356 / 455553),
    (469342 / 455553),
    (159776 / 151851),
    (9986 / 9297)]
  quote := ![
    ⟨some (5300 / 455553), some (1790 / 151851)⟩,
    ⟨some (6380 / 455553), some (6460 / 455553)⟩,
    ⟨some (7690 / 455553), some (7780 / 455553)⟩,
    ⟨some (1030 / 50617), some (1040 / 50617)⟩,
    ⟨some (11150 / 455553), some (1250 / 50617)⟩,
    ⟨some (13400 / 455553), some (1930 / 65079)⟩,
    ⟨some (110 / 3099), some (16300 / 455553)⟩,
    ⟨some (19700 / 455553), some (6610 / 151851)⟩,
    ⟨some (23960 / 455553), some (24620 / 455553)⟩,
    ⟨some (4250 / 65079), some (10180 / 151851)⟩,
    ⟨some (36910 / 455553), some (37750 / 455553)⟩]

def firstGrid : RationalCutGrid 11 where
  cut := ![
    0,
    (29976 / 35087),
    (399680 / 456131),
    (409672 / 456131),
    (419664 / 456131),
    (429656 / 456131),
    (439648 / 456131),
    (449640 / 456131),
    (459632 / 456131),
    (469624 / 456131),
    (479616 / 456131),
    (489608 / 456131)]
  zero := by decide +kernel
  increasing := by unfold StrictMono; decide +kernel

def lastGrid : RationalCutGrid 12 where
  cut := ![
    0,
    (129818 / 151851),
    (219692 / 253085),
    (399440 / 455553),
    (409426 / 455553),
    (19972 / 21693),
    (429398 / 455553),
    (439384 / 455553),
    (49930 / 50617),
    (459356 / 455553),
    (469342 / 455553),
    (159776 / 151851),
    (9986 / 9297)]
  zero := by decide +kernel
  increasing := by unfold StrictMono; decide +kernel

namespace Upper

def payout : ThresholdPayoff := contract

def hedge : TwoFixingHedge (Fin 12) (Fin 11) (Fin 11) where
  cash := (16237 / 15625)
  forward := 0
  first := ![
    0,
    0,
    0,
    0,
    0,
    (-17621 / 10000),
    (417983 / 625000),
    0,
    0,
    0,
    0]
  last := ![
    (12299931 / 1250000),
    (-9566613 / 625000),
    (1366659 / 312500),
    0,
    0,
    0,
    (1366659 / 1250000),
    0,
    0,
    0,
    0]
  delta := ![
    (1366659 / 1250000),
    (1366659 / 1250000),
    (1366659 / 1250000),
    (1366659 / 1250000),
    (1366659 / 1250000),
    (1366659 / 1250000),
    0,
    0,
    0,
    0,
    0,
    0]

def cost : ℚ := (2360810373 / 2280655000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : hedge.verify firstStrip lastStrip payout firstGrid.cell lastGrid.cell cost = true := by
  decide +kernel

def certified : TwoFixingHedge.Instance 11 12 (Fin 11) (Fin 11) :=
  ⟨firstGrid, lastGrid, firstStrip, lastStrip, payout, hedge, cost, accepted⟩

theorem witness_gap :
    0 ≤ cost - (February0939.Fixings12Autocall.highLaw.price February0939.Fixings12Autocall.contract) ∧ cost - (February0939.Fixings12Autocall.highLaw.price February0939.Fixings12Autocall.contract) ≤ (1 / 100000 : ℚ) := by
  rw [February0939.Fixings12Autocall.high_price]
  decide +kernel

end Upper

namespace Lower

def payout : ThresholdPayoff := contract.scale (-1)

def hedge : TwoFixingHedge (Fin 12) (Fin 11) (Fin 11) where
  cash := (-16237 / 15625)
  forward := 0
  first := ![
    0,
    0,
    0,
    0,
    (1794943046437 / 1000000000000),
    (-1794943046437 / 1000000000000),
    0,
    0,
    0,
    0,
    0]
  last := ![
    0,
    (-3375233590909 / 500000000000),
    (7785814909091 / 1000000000000),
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

def cost : ℚ := (-1611848164036572786397 / 1598398811100000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : hedge.verify firstStrip lastStrip payout firstGrid.cell lastGrid.cell cost = true := by
  decide +kernel

def certified : TwoFixingHedge.Instance 11 12 (Fin 11) (Fin 11) :=
  ⟨firstGrid, lastGrid, firstStrip, lastStrip, payout, hedge, cost, accepted⟩

theorem witness_gap :
    0 ≤ cost - (-(February0939.Fixings12Autocall.lowLaw.price February0939.Fixings12Autocall.contract)) ∧ cost - (-(February0939.Fixings12Autocall.lowLaw.price February0939.Fixings12Autocall.contract)) ≤ (1 / 100000 : ℚ) := by
  rw [February0939.Fixings12Autocall.low_price]
  decide +kernel

end Lower

end Case006

namespace Case007

private def firstFixing : Fixing := { February0939.fixing1 with forward := (11403275 / 2498), discount := (1249 / 1250) }

private def lastFixing : Fixing := { February0939.fixing2 with forward := (22777650 / 4993), discount := (4993 / 5000) }

def contract : ThresholdPayoff := thresholdContract .memory firstFixing lastFixing

def firstStrip : FixingPutStrip (Fin 11) where
  strike := ![
    (29976 / 35087),
    (399680 / 456131),
    (409672 / 456131),
    (419664 / 456131),
    (429656 / 456131),
    (439648 / 456131),
    (449640 / 456131),
    (459632 / 456131),
    (469624 / 456131),
    (479616 / 456131),
    (489608 / 456131)]
  quote := ![
    ⟨some (3140 / 456131), some (3190 / 456131)⟩,
    ⟨some (3920 / 456131), some (3970 / 456131)⟩,
    ⟨some (4910 / 456131), some (4970 / 456131)⟩,
    ⟨some (6160 / 456131), some (6230 / 456131)⟩,
    ⟨some (7750 / 456131), some (7830 / 456131)⟩,
    ⟨some (9780 / 456131), some (9860 / 456131)⟩,
    ⟨some (12410 / 456131), some (12500 / 456131)⟩,
    ⟨some (15920 / 456131), some (16030 / 456131)⟩,
    ⟨some (20550 / 456131), some (21160 / 456131)⟩,
    ⟨some (26770 / 456131), some (27660 / 456131)⟩,
    ⟨some (34690 / 456131), some (35690 / 456131)⟩]

def lastStrip : FixingPutStrip (Fin 11) where
  strike := ![
    (129818 / 151851),
    (399440 / 455553),
    (409426 / 455553),
    (19972 / 21693),
    (429398 / 455553),
    (439384 / 455553),
    (49930 / 50617),
    (459356 / 455553),
    (469342 / 455553),
    (159776 / 151851),
    (9986 / 9297)]
  quote := ![
    ⟨some (5300 / 455553), some (1790 / 151851)⟩,
    ⟨some (6380 / 455553), some (6460 / 455553)⟩,
    ⟨some (7690 / 455553), some (7780 / 455553)⟩,
    ⟨some (1030 / 50617), some (1040 / 50617)⟩,
    ⟨some (11150 / 455553), some (1250 / 50617)⟩,
    ⟨some (13400 / 455553), some (1930 / 65079)⟩,
    ⟨some (110 / 3099), some (16300 / 455553)⟩,
    ⟨some (19700 / 455553), some (6610 / 151851)⟩,
    ⟨some (23960 / 455553), some (24620 / 455553)⟩,
    ⟨some (4250 / 65079), some (10180 / 151851)⟩,
    ⟨some (36910 / 455553), some (37750 / 455553)⟩]

def firstGrid : RationalCutGrid 12 where
  cut := ![
    0,
    (29976 / 35087),
    (399680 / 456131),
    (409672 / 456131),
    (2088328 / 2280655),
    (419664 / 456131),
    (429656 / 456131),
    (439648 / 456131),
    (449640 / 456131),
    (459632 / 456131),
    (469624 / 456131),
    (479616 / 456131),
    (489608 / 456131)]
  zero := by decide +kernel
  increasing := by unfold StrictMono; decide +kernel

def lastGrid : RationalCutGrid 13 where
  cut := ![
    0,
    (129818 / 151851),
    (219692 / 253085),
    (399440 / 455553),
    (409426 / 455553),
    (2087074 / 2277765),
    (19972 / 21693),
    (429398 / 455553),
    (439384 / 455553),
    (49930 / 50617),
    (459356 / 455553),
    (469342 / 455553),
    (159776 / 151851),
    (9986 / 9297)]
  zero := by decide +kernel
  increasing := by unfold StrictMono; decide +kernel

namespace Upper

def payout : ThresholdPayoff := contract

def hedge : TwoFixingHedge (Fin 13) (Fin 11) (Fin 11) where
  cash := (8225168474070798105223 / 7991994055500000000000)
  forward := 0
  first := ![
    0,
    0,
    (309193704243 / 500000000000),
    (-1224415125477 / 1000000000000),
    (204069187579 / 1000000000000),
    (-263896938299 / 200000000000),
    (630497997377 / 1000000000000),
    0,
    0,
    0,
    0]
  last := ![
    (3923115247059 / 1000000000000),
    (-4609786130719 / 1000000000000),
    0,
    (-485129207843 / 1000000000000),
    (241406698693 / 500000000000),
    0,
    (344493347059 / 500000000000),
    0,
    0,
    0,
    0]
  delta := ![
    (1090945223529 / 1000000000000),
    (1090945223529 / 1000000000000),
    (1090945223529 / 1000000000000),
    (1090945223529 / 1000000000000),
    (344493347059 / 500000000000),
    (344493347059 / 500000000000),
    (344493347059 / 500000000000),
    0,
    0,
    0,
    0,
    0,
    0]

def cost : ℚ := (26500151289431598061051 / 25973980680375000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : hedge.verify firstStrip lastStrip payout firstGrid.cell lastGrid.cell cost = true := by
  decide +kernel

def certified : TwoFixingHedge.Instance 12 13 (Fin 11) (Fin 11) :=
  ⟨firstGrid, lastGrid, firstStrip, lastStrip, payout, hedge, cost, accepted⟩

theorem witness_gap :
    0 ≤ cost - (February0939.Fixings12Memory.highLaw.price February0939.Fixings12Memory.contract) ∧ cost - (February0939.Fixings12Memory.highLaw.price February0939.Fixings12Memory.contract) ≤ (1 / 100000 : ℚ) := by
  rw [February0939.Fixings12Memory.high_price]
  decide +kernel

end Upper

namespace Lower

def payout : ThresholdPayoff := contract.scale (-1)

def hedge : TwoFixingHedge (Fin 13) (Fin 11) (Fin 11) where
  cash := (-21385438032547666547051 / 20779184544300000000000)
  forward := 0
  first := ![
    0,
    0,
    0,
    (-1368393000001 / 1000000000000),
    (877588687519 / 500000000000),
    (-612827947 / 3125000000),
    0,
    0,
    0,
    0,
    (-95339715999 / 500000000000)]
  last := ![
    0,
    (-2953499636219 / 1000000000000),
    (3798167931493 / 1000000000000),
    0,
    (1 / 1000000000000),
    0,
    0,
    0,
    (1 / 1000000000000),
    (6232910387 / 1000000000000),
    (184446521611 / 1000000000000)]
  delta := ![
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    (95339715999 / 500000000000),
    (95339715999 / 500000000000),
    (95339715999 / 500000000000),
    (95339715999 / 500000000000),
    (95339715997 / 500000000000),
    0]

def cost : ℚ := (-20717440154896510049081 / 20779184544300000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : hedge.verify firstStrip lastStrip payout firstGrid.cell lastGrid.cell cost = true := by
  decide +kernel

def certified : TwoFixingHedge.Instance 12 13 (Fin 11) (Fin 11) :=
  ⟨firstGrid, lastGrid, firstStrip, lastStrip, payout, hedge, cost, accepted⟩

theorem witness_gap :
    0 ≤ cost - (-(February0939.Fixings12Memory.lowLaw.price February0939.Fixings12Memory.contract)) ∧ cost - (-(February0939.Fixings12Memory.lowLaw.price February0939.Fixings12Memory.contract)) ≤ (1 / 100000 : ℚ) := by
  rw [February0939.Fixings12Memory.low_price]
  decide +kernel

end Lower

end Case007

namespace Case008

private def firstFixing : Fixing := { February0939.fixing1 with forward := (11403275 / 2498), discount := (1249 / 1250) }

private def lastFixing : Fixing := { February0939.fixing3 with forward := (4546160 / 997), discount := (997 / 1000) }

def contract : ThresholdPayoff := thresholdContract .autocall firstFixing lastFixing

def firstStrip : FixingPutStrip (Fin 11) where
  strike := ![
    (29976 / 35087),
    (399680 / 456131),
    (409672 / 456131),
    (419664 / 456131),
    (429656 / 456131),
    (439648 / 456131),
    (449640 / 456131),
    (459632 / 456131),
    (469624 / 456131),
    (479616 / 456131),
    (489608 / 456131)]
  quote := ![
    ⟨some (3140 / 456131), some (3190 / 456131)⟩,
    ⟨some (3920 / 456131), some (3970 / 456131)⟩,
    ⟨some (4910 / 456131), some (4970 / 456131)⟩,
    ⟨some (6160 / 456131), some (6230 / 456131)⟩,
    ⟨some (7750 / 456131), some (7830 / 456131)⟩,
    ⟨some (9780 / 456131), some (9860 / 456131)⟩,
    ⟨some (12410 / 456131), some (12500 / 456131)⟩,
    ⟨some (15920 / 456131), some (16030 / 456131)⟩,
    ⟨some (20550 / 456131), some (21160 / 456131)⟩,
    ⟨some (26770 / 456131), some (27660 / 456131)⟩,
    ⟨some (34690 / 456131), some (35690 / 456131)⟩]

def lastStrip : FixingPutStrip (Fin 11) where
  strike := ![
    (194415 / 227308),
    (49850 / 56827),
    (204385 / 227308),
    (104685 / 113654),
    (214355 / 227308),
    (54835 / 56827),
    (224325 / 227308),
    (114655 / 113654),
    (234295 / 227308),
    (59820 / 56827),
    (244265 / 227308)]
  quote := ![
    ⟨some (4215 / 227308), some (4265 / 227308)⟩,
    ⟨some (4935 / 227308), some (2495 / 113654)⟩,
    ⟨some (5775 / 227308), some (2915 / 113654)⟩,
    ⟨some (3365 / 113654), some (3395 / 113654)⟩,
    ⟨some (7825 / 227308), some (7895 / 227308)⟩,
    ⟨some (2275 / 56827), some (9165 / 227308)⟩,
    ⟨some (10565 / 227308), some (5325 / 113654)⟩,
    ⟨some (6165 / 113654), some (3105 / 56827)⟩,
    ⟨some (3615 / 56827), some (7275 / 113654)⟩,
    ⟨some (16935 / 227308), some (17335 / 227308)⟩,
    ⟨some (20125 / 227308), some (20485 / 227308)⟩]

def firstGrid : RationalCutGrid 11 where
  cut := ![
    0,
    (29976 / 35087),
    (399680 / 456131),
    (409672 / 456131),
    (419664 / 456131),
    (429656 / 456131),
    (439648 / 456131),
    (449640 / 456131),
    (459632 / 456131),
    (469624 / 456131),
    (479616 / 456131),
    (489608 / 456131)]
  zero := by decide +kernel
  increasing := by unfold StrictMono; decide +kernel

def lastGrid : RationalCutGrid 12 where
  cut := ![
    0,
    (194415 / 227308),
    (98703 / 113654),
    (49850 / 56827),
    (204385 / 227308),
    (104685 / 113654),
    (214355 / 227308),
    (54835 / 56827),
    (224325 / 227308),
    (114655 / 113654),
    (234295 / 227308),
    (59820 / 56827),
    (244265 / 227308)]
  zero := by decide +kernel
  increasing := by unfold StrictMono; decide +kernel

namespace Upper

def payout : ThresholdPayoff := contract

def hedge : TwoFixingHedge (Fin 12) (Fin 11) (Fin 11) where
  cash := (107743250750446360279253 / 103682225348000000000000)
  forward := 0
  first := ![
    0,
    0,
    0,
    0,
    0,
    (-539063909091 / 500000000000),
    0,
    0,
    0,
    0,
    0]
  last := ![
    (2668611 / 250000),
    (-3290720109091 / 200000000000),
    (4701028727273 / 1000000000000),
    0,
    0,
    0,
    (123837909091 / 250000000000),
    (291388090909 / 500000000000),
    0,
    0,
    0]
  delta := ![
    (539063909091 / 500000000000),
    (539063909091 / 500000000000),
    (539063909091 / 500000000000),
    (539063909091 / 500000000000),
    (539063909091 / 500000000000),
    (539063909091 / 500000000000),
    0,
    0,
    0,
    0,
    0,
    0]

def cost : ℚ := (26821098383043083875287 / 25920556337000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : hedge.verify firstStrip lastStrip payout firstGrid.cell lastGrid.cell cost = true := by
  decide +kernel

def certified : TwoFixingHedge.Instance 11 12 (Fin 11) (Fin 11) :=
  ⟨firstGrid, lastGrid, firstStrip, lastStrip, payout, hedge, cost, accepted⟩

theorem witness_gap :
    0 ≤ cost - (February0939.Fixings13Autocall.highLaw.price February0939.Fixings13Autocall.contract) ∧ cost - (February0939.Fixings13Autocall.highLaw.price February0939.Fixings13Autocall.contract) ≤ (1 / 100000 : ℚ) := by
  rw [February0939.Fixings13Autocall.high_price]
  decide +kernel

end Upper

namespace Lower

def payout : ThresholdPayoff := contract.scale (-1)

def hedge : TwoFixingHedge (Fin 12) (Fin 11) (Fin 11) where
  cash := (-430973003001202837053 / 414728901392000000000)
  forward := 0
  first := ![
    0,
    0,
    0,
    0,
    (28340999473 / 100000000000),
    0,
    0,
    0,
    0,
    (15600535221 / 1000000000000),
    (-9344079061 / 31250000000)]
  last := ![
    0,
    (-1117325646903 / 250000000000),
    (52191107747 / 10000000000),
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    (28340999473 / 100000000000)]
  delta := ![
    0,
    0,
    0,
    0,
    0,
    0,
    (28340999473 / 100000000000),
    (28340999473 / 100000000000),
    (28340999473 / 100000000000),
    (28340999473 / 100000000000),
    (28340999473 / 100000000000),
    0]

def cost : ℚ := (-1287899257270006668631 / 1296027816850000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : hedge.verify firstStrip lastStrip payout firstGrid.cell lastGrid.cell cost = true := by
  decide +kernel

def certified : TwoFixingHedge.Instance 11 12 (Fin 11) (Fin 11) :=
  ⟨firstGrid, lastGrid, firstStrip, lastStrip, payout, hedge, cost, accepted⟩

theorem witness_gap :
    0 ≤ cost - (-(February0939.Fixings13Autocall.lowLaw.price February0939.Fixings13Autocall.contract)) ∧ cost - (-(February0939.Fixings13Autocall.lowLaw.price February0939.Fixings13Autocall.contract)) ≤ (1 / 100000 : ℚ) := by
  rw [February0939.Fixings13Autocall.low_price]
  decide +kernel

end Lower

end Case008

namespace Case009

private def firstFixing : Fixing := { February0939.fixing1 with forward := (11403275 / 2498), discount := (1249 / 1250) }

private def lastFixing : Fixing := { February0939.fixing3 with forward := (4546160 / 997), discount := (997 / 1000) }

def contract : ThresholdPayoff := thresholdContract .memory firstFixing lastFixing

def firstStrip : FixingPutStrip (Fin 11) where
  strike := ![
    (29976 / 35087),
    (399680 / 456131),
    (409672 / 456131),
    (419664 / 456131),
    (429656 / 456131),
    (439648 / 456131),
    (449640 / 456131),
    (459632 / 456131),
    (469624 / 456131),
    (479616 / 456131),
    (489608 / 456131)]
  quote := ![
    ⟨some (3140 / 456131), some (3190 / 456131)⟩,
    ⟨some (3920 / 456131), some (3970 / 456131)⟩,
    ⟨some (4910 / 456131), some (4970 / 456131)⟩,
    ⟨some (6160 / 456131), some (6230 / 456131)⟩,
    ⟨some (7750 / 456131), some (7830 / 456131)⟩,
    ⟨some (9780 / 456131), some (9860 / 456131)⟩,
    ⟨some (12410 / 456131), some (12500 / 456131)⟩,
    ⟨some (15920 / 456131), some (16030 / 456131)⟩,
    ⟨some (20550 / 456131), some (21160 / 456131)⟩,
    ⟨some (26770 / 456131), some (27660 / 456131)⟩,
    ⟨some (34690 / 456131), some (35690 / 456131)⟩]

def lastStrip : FixingPutStrip (Fin 11) where
  strike := ![
    (194415 / 227308),
    (49850 / 56827),
    (204385 / 227308),
    (104685 / 113654),
    (214355 / 227308),
    (54835 / 56827),
    (224325 / 227308),
    (114655 / 113654),
    (234295 / 227308),
    (59820 / 56827),
    (244265 / 227308)]
  quote := ![
    ⟨some (4215 / 227308), some (4265 / 227308)⟩,
    ⟨some (4935 / 227308), some (2495 / 113654)⟩,
    ⟨some (5775 / 227308), some (2915 / 113654)⟩,
    ⟨some (3365 / 113654), some (3395 / 113654)⟩,
    ⟨some (7825 / 227308), some (7895 / 227308)⟩,
    ⟨some (2275 / 56827), some (9165 / 227308)⟩,
    ⟨some (10565 / 227308), some (5325 / 113654)⟩,
    ⟨some (6165 / 113654), some (3105 / 56827)⟩,
    ⟨some (3615 / 56827), some (7275 / 113654)⟩,
    ⟨some (16935 / 227308), some (17335 / 227308)⟩,
    ⟨some (20125 / 227308), some (20485 / 227308)⟩]

def firstGrid : RationalCutGrid 12 where
  cut := ![
    0,
    (29976 / 35087),
    (399680 / 456131),
    (409672 / 456131),
    (2088328 / 2280655),
    (419664 / 456131),
    (429656 / 456131),
    (439648 / 456131),
    (449640 / 456131),
    (459632 / 456131),
    (469624 / 456131),
    (479616 / 456131),
    (489608 / 456131)]
  zero := by decide +kernel
  increasing := by unfold StrictMono; decide +kernel

def lastGrid : RationalCutGrid 13 where
  cut := ![
    0,
    (194415 / 227308),
    (98703 / 113654),
    (49850 / 56827),
    (204385 / 227308),
    (208373 / 227308),
    (104685 / 113654),
    (214355 / 227308),
    (54835 / 56827),
    (224325 / 227308),
    (114655 / 113654),
    (234295 / 227308),
    (59820 / 56827),
    (244265 / 227308)]
  zero := by decide +kernel
  increasing := by unfold StrictMono; decide +kernel

namespace Upper

def payout : ThresholdPayoff := contract

def hedge : TwoFixingHedge (Fin 13) (Fin 11) (Fin 11) where
  cash := (106707257954850960724529 / 103682225348000000000000)
  forward := 0
  first := ![
    0,
    0,
    (39355302251 / 62500000000),
    (-618489960433 / 500000000000),
    (12885207509 / 62500000000),
    (-5401897703 / 8000000000),
    0,
    0,
    0,
    0,
    0]
  last := ![
    (4728980813023 / 1000000000000),
    (-2790020427591 / 500000000000),
    0,
    (-135185361253 / 500000000000),
    (44619355179 / 100000000000),
    0,
    (15035209323 / 125000000000),
    (554955538291 / 1000000000000),
    0,
    0,
    0]
  delta := ![
    (53818448879 / 50000000000),
    (53818448879 / 50000000000),
    (53818448879 / 50000000000),
    (53818448879 / 50000000000),
    (5401897703 / 8000000000),
    (5401897703 / 8000000000),
    (5401897703 / 8000000000),
    0,
    0,
    0,
    0,
    0,
    0]

def cost : ℚ := (52848254894697815551367 / 51841112674000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : hedge.verify firstStrip lastStrip payout firstGrid.cell lastGrid.cell cost = true := by
  decide +kernel

def certified : TwoFixingHedge.Instance 12 13 (Fin 11) (Fin 11) :=
  ⟨firstGrid, lastGrid, firstStrip, lastStrip, payout, hedge, cost, accepted⟩

theorem witness_gap :
    0 ≤ cost - (February0939.Fixings13Memory.highLaw.price February0939.Fixings13Memory.contract) ∧ cost - (February0939.Fixings13Memory.highLaw.price February0939.Fixings13Memory.contract) ≤ (1 / 100000 : ℚ) := by
  rw [February0939.Fixings13Memory.high_price]
  decide +kernel

end Upper

namespace Lower

def payout : ThresholdPayoff := contract.scale (-1)

def hedge : TwoFixingHedge (Fin 13) (Fin 11) (Fin 11) where
  cash := (-8208250611902769132849 / 7975555796000000000000)
  forward := 0
  first := ![
    (1 / 1000000000000),
    (-1 / 500000000000),
    (1 / 1000000000000),
    (-1368393 / 1000000),
    (394325392437 / 250000000000),
    0,
    0,
    0,
    0,
    (143744291 / 12500000000),
    (-55102028257 / 250000000000)]
  last := ![
    0,
    (-2792233987469 / 1000000000000),
    (3616543599539 / 1000000000000),
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    (52227142437 / 250000000000)]
  delta := ![
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    (52227142437 / 250000000000),
    (52227142437 / 250000000000),
    (52227142437 / 250000000000),
    (52227142437 / 250000000000),
    (52227142437 / 250000000000),
    0]

def cost : ℚ := (-25549433177395264121683 / 25920556337000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : hedge.verify firstStrip lastStrip payout firstGrid.cell lastGrid.cell cost = true := by
  decide +kernel

def certified : TwoFixingHedge.Instance 12 13 (Fin 11) (Fin 11) :=
  ⟨firstGrid, lastGrid, firstStrip, lastStrip, payout, hedge, cost, accepted⟩

theorem witness_gap :
    0 ≤ cost - (-(February0939.Fixings13Memory.lowLaw.price February0939.Fixings13Memory.contract)) ∧ cost - (-(February0939.Fixings13Memory.lowLaw.price February0939.Fixings13Memory.contract)) ≤ (1 / 100000 : ℚ) := by
  rw [February0939.Fixings13Memory.low_price]
  decide +kernel

end Lower

end Case009

namespace Case010

private def firstFixing : Fixing := { February0939.fixing2 with forward := (22777650 / 4993), discount := (4993 / 5000) }

private def lastFixing : Fixing := { February0939.fixing3 with forward := (4546160 / 997), discount := (997 / 1000) }

def contract : ThresholdPayoff := thresholdContract .autocall firstFixing lastFixing

def firstStrip : FixingPutStrip (Fin 11) where
  strike := ![
    (129818 / 151851),
    (399440 / 455553),
    (409426 / 455553),
    (19972 / 21693),
    (429398 / 455553),
    (439384 / 455553),
    (49930 / 50617),
    (459356 / 455553),
    (469342 / 455553),
    (159776 / 151851),
    (9986 / 9297)]
  quote := ![
    ⟨some (5300 / 455553), some (1790 / 151851)⟩,
    ⟨some (6380 / 455553), some (6460 / 455553)⟩,
    ⟨some (7690 / 455553), some (7780 / 455553)⟩,
    ⟨some (1030 / 50617), some (1040 / 50617)⟩,
    ⟨some (11150 / 455553), some (1250 / 50617)⟩,
    ⟨some (13400 / 455553), some (1930 / 65079)⟩,
    ⟨some (110 / 3099), some (16300 / 455553)⟩,
    ⟨some (19700 / 455553), some (6610 / 151851)⟩,
    ⟨some (23960 / 455553), some (24620 / 455553)⟩,
    ⟨some (4250 / 65079), some (10180 / 151851)⟩,
    ⟨some (36910 / 455553), some (37750 / 455553)⟩]

def lastStrip : FixingPutStrip (Fin 11) where
  strike := ![
    (194415 / 227308),
    (49850 / 56827),
    (204385 / 227308),
    (104685 / 113654),
    (214355 / 227308),
    (54835 / 56827),
    (224325 / 227308),
    (114655 / 113654),
    (234295 / 227308),
    (59820 / 56827),
    (244265 / 227308)]
  quote := ![
    ⟨some (4215 / 227308), some (4265 / 227308)⟩,
    ⟨some (4935 / 227308), some (2495 / 113654)⟩,
    ⟨some (5775 / 227308), some (2915 / 113654)⟩,
    ⟨some (3365 / 113654), some (3395 / 113654)⟩,
    ⟨some (7825 / 227308), some (7895 / 227308)⟩,
    ⟨some (2275 / 56827), some (9165 / 227308)⟩,
    ⟨some (10565 / 227308), some (5325 / 113654)⟩,
    ⟨some (6165 / 113654), some (3105 / 56827)⟩,
    ⟨some (3615 / 56827), some (7275 / 113654)⟩,
    ⟨some (16935 / 227308), some (17335 / 227308)⟩,
    ⟨some (20125 / 227308), some (20485 / 227308)⟩]

def firstGrid : RationalCutGrid 11 where
  cut := ![
    0,
    (129818 / 151851),
    (399440 / 455553),
    (409426 / 455553),
    (19972 / 21693),
    (429398 / 455553),
    (439384 / 455553),
    (49930 / 50617),
    (459356 / 455553),
    (469342 / 455553),
    (159776 / 151851),
    (9986 / 9297)]
  zero := by decide +kernel
  increasing := by unfold StrictMono; decide +kernel

def lastGrid : RationalCutGrid 12 where
  cut := ![
    0,
    (194415 / 227308),
    (98703 / 113654),
    (49850 / 56827),
    (204385 / 227308),
    (104685 / 113654),
    (214355 / 227308),
    (54835 / 56827),
    (224325 / 227308),
    (114655 / 113654),
    (234295 / 227308),
    (59820 / 56827),
    (244265 / 227308)]
  zero := by decide +kernel
  increasing := by unfold StrictMono; decide +kernel

namespace Upper

def payout : ThresholdPayoff := contract

def hedge : TwoFixingHedge (Fin 12) (Fin 11) (Fin 11) where
  cash := (26885526238032123839507 / 25887710331000000000000)
  forward := 0
  first := ![
    0,
    0,
    0,
    0,
    0,
    (-269190409091 / 250000000000),
    0,
    0,
    0,
    0,
    0]
  last := ![
    (2691153 / 250000),
    (-16577923090909 / 1000000000000),
    (947309890909 / 200000000000),
    0,
    0,
    0,
    (432507272727 / 1000000000000),
    (161063590909 / 250000000000),
    0,
    0,
    0]
  delta := ![
    (269190409091 / 250000000000),
    (269190409091 / 250000000000),
    (269190409091 / 250000000000),
    (269190409091 / 250000000000),
    (269190409091 / 250000000000),
    (269190409091 / 250000000000),
    0,
    0,
    0,
    0,
    0,
    0]

def cost : ℚ := (106230786715683177929293 / 103550841324000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : hedge.verify firstStrip lastStrip payout firstGrid.cell lastGrid.cell cost = true := by
  decide +kernel

def certified : TwoFixingHedge.Instance 11 12 (Fin 11) (Fin 11) :=
  ⟨firstGrid, lastGrid, firstStrip, lastStrip, payout, hedge, cost, accepted⟩

theorem witness_gap :
    0 ≤ cost - (February0939.Fixings23Autocall.highLaw.price February0939.Fixings23Autocall.contract) ∧ cost - (February0939.Fixings23Autocall.highLaw.price February0939.Fixings23Autocall.contract) ≤ (1 / 100000 : ℚ) := by
  rw [February0939.Fixings23Autocall.high_price]
  decide +kernel

end Upper

namespace Lower

def payout : ThresholdPayoff := contract.scale (-1)

def hedge : TwoFixingHedge (Fin 12) (Fin 11) (Fin 11) where
  cash := (-1707017538920245126543 / 1643664148000000000000)
  forward := 0
  first := ![
    0,
    0,
    0,
    0,
    (54480689991 / 31250000000),
    (-54480689991 / 31250000000),
    0,
    0,
    0,
    0,
    0]
  last := ![
    0,
    (-1347316509091 / 200000000000),
    (7769800727273 / 1000000000000),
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

def cost : ℚ := (-408346749011712323807 / 410916037000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : hedge.verify firstStrip lastStrip payout firstGrid.cell lastGrid.cell cost = true := by
  decide +kernel

def certified : TwoFixingHedge.Instance 11 12 (Fin 11) (Fin 11) :=
  ⟨firstGrid, lastGrid, firstStrip, lastStrip, payout, hedge, cost, accepted⟩

theorem witness_gap :
    0 ≤ cost - (-(February0939.Fixings23Autocall.lowLaw.price February0939.Fixings23Autocall.contract)) ∧ cost - (-(February0939.Fixings23Autocall.lowLaw.price February0939.Fixings23Autocall.contract)) ≤ (1 / 100000 : ℚ) := by
  rw [February0939.Fixings23Autocall.low_price]
  decide +kernel

end Lower

end Case010

namespace Case011

private def firstFixing : Fixing := { February0939.fixing2 with forward := (22777650 / 4993), discount := (4993 / 5000) }

private def lastFixing : Fixing := { February0939.fixing3 with forward := (4546160 / 997), discount := (997 / 1000) }

def contract : ThresholdPayoff := thresholdContract .memory firstFixing lastFixing

def firstStrip : FixingPutStrip (Fin 11) where
  strike := ![
    (129818 / 151851),
    (399440 / 455553),
    (409426 / 455553),
    (19972 / 21693),
    (429398 / 455553),
    (439384 / 455553),
    (49930 / 50617),
    (459356 / 455553),
    (469342 / 455553),
    (159776 / 151851),
    (9986 / 9297)]
  quote := ![
    ⟨some (5300 / 455553), some (1790 / 151851)⟩,
    ⟨some (6380 / 455553), some (6460 / 455553)⟩,
    ⟨some (7690 / 455553), some (7780 / 455553)⟩,
    ⟨some (1030 / 50617), some (1040 / 50617)⟩,
    ⟨some (11150 / 455553), some (1250 / 50617)⟩,
    ⟨some (13400 / 455553), some (1930 / 65079)⟩,
    ⟨some (110 / 3099), some (16300 / 455553)⟩,
    ⟨some (19700 / 455553), some (6610 / 151851)⟩,
    ⟨some (23960 / 455553), some (24620 / 455553)⟩,
    ⟨some (4250 / 65079), some (10180 / 151851)⟩,
    ⟨some (36910 / 455553), some (37750 / 455553)⟩]

def lastStrip : FixingPutStrip (Fin 11) where
  strike := ![
    (194415 / 227308),
    (49850 / 56827),
    (204385 / 227308),
    (104685 / 113654),
    (214355 / 227308),
    (54835 / 56827),
    (224325 / 227308),
    (114655 / 113654),
    (234295 / 227308),
    (59820 / 56827),
    (244265 / 227308)]
  quote := ![
    ⟨some (4215 / 227308), some (4265 / 227308)⟩,
    ⟨some (4935 / 227308), some (2495 / 113654)⟩,
    ⟨some (5775 / 227308), some (2915 / 113654)⟩,
    ⟨some (3365 / 113654), some (3395 / 113654)⟩,
    ⟨some (7825 / 227308), some (7895 / 227308)⟩,
    ⟨some (2275 / 56827), some (9165 / 227308)⟩,
    ⟨some (10565 / 227308), some (5325 / 113654)⟩,
    ⟨some (6165 / 113654), some (3105 / 56827)⟩,
    ⟨some (3615 / 56827), some (7275 / 113654)⟩,
    ⟨some (16935 / 227308), some (17335 / 227308)⟩,
    ⟨some (20125 / 227308), some (20485 / 227308)⟩]

def firstGrid : RationalCutGrid 12 where
  cut := ![
    0,
    (129818 / 151851),
    (399440 / 455553),
    (409426 / 455553),
    (2087074 / 2277765),
    (19972 / 21693),
    (429398 / 455553),
    (439384 / 455553),
    (49930 / 50617),
    (459356 / 455553),
    (469342 / 455553),
    (159776 / 151851),
    (9986 / 9297)]
  zero := by decide +kernel
  increasing := by unfold StrictMono; decide +kernel

def lastGrid : RationalCutGrid 13 where
  cut := ![
    0,
    (194415 / 227308),
    (98703 / 113654),
    (49850 / 56827),
    (204385 / 227308),
    (208373 / 227308),
    (104685 / 113654),
    (214355 / 227308),
    (54835 / 56827),
    (224325 / 227308),
    (114655 / 113654),
    (234295 / 227308),
    (59820 / 56827),
    (244265 / 227308)]
  zero := by decide +kernel
  increasing := by unfold StrictMono; decide +kernel

namespace Upper

def payout : ThresholdPayoff := contract

def hedge : TwoFixingHedge (Fin 13) (Fin 11) (Fin 11) where
  cash := (8875670520888162647273 / 8629236777000000000000)
  forward := 0
  first := ![
    0,
    0,
    (86290814991 / 100000000000),
    (-703724162673 / 500000000000),
    (234574720891 / 1000000000000),
    (-756251738177 / 1000000000000),
    (-7 / 1000000000000),
    0,
    0,
    0,
    0]
  last := ![
    (1349749653309 / 250000000000),
    (-3193271881423 / 500000000000),
    0,
    (-94406451743 / 1000000000000),
    (983400539 / 62500000000),
    (61993090909 / 200000000000),
    (14797747277 / 62500000000),
    (519487781751 / 1000000000000),
    0,
    0,
    0]
  delta := ![
    (1066217192729 / 1000000000000),
    (1066217192729 / 1000000000000),
    (1066217192729 / 1000000000000),
    (133277149091 / 125000000000),
    (756251738183 / 1000000000000),
    (756251738183 / 1000000000000),
    (756251738183 / 1000000000000),
    0,
    0,
    0,
    0,
    0,
    0]

def cost : ℚ := (104645936208262574831441 / 103550841324000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : hedge.verify firstStrip lastStrip payout firstGrid.cell lastGrid.cell cost = true := by
  decide +kernel

def certified : TwoFixingHedge.Instance 12 13 (Fin 11) (Fin 11) :=
  ⟨firstGrid, lastGrid, firstStrip, lastStrip, payout, hedge, cost, accepted⟩

theorem witness_gap :
    0 ≤ cost - (February0939.Fixings23Memory.highLaw.price February0939.Fixings23Memory.contract) ∧ cost - (February0939.Fixings23Memory.highLaw.price February0939.Fixings23Memory.contract) ≤ (1 / 100000 : ℚ) := by
  rw [February0939.Fixings23Memory.high_price]
  decide +kernel

end Upper

namespace Lower

def payout : ThresholdPayoff := contract.scale (-1)

def hedge : TwoFixingHedge (Fin 13) (Fin 11) (Fin 11) where
  cash := (-2662701156263045473367 / 2588771033100000000000)
  forward := 0
  first := ![
    0,
    0,
    0,
    (-1366658999999 / 1000000000000),
    (170679279089 / 100000000000),
    (-150710457557 / 1000000000000),
    0,
    0,
    0,
    (4228155499 / 1000000000000),
    (-193651488833 / 1000000000000)]
  last := ![
    0,
    (-737028969697 / 250000000000),
    (1895955363637 / 500000000000),
    (-1 / 1000000000000),
    0,
    (1 / 1000000000000),
    0,
    0,
    0,
    0,
    (189423333333 / 1000000000000)]
  delta := ![
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    (94711666667 / 500000000000),
    (189423333333 / 1000000000000),
    (94711666667 / 500000000000),
    (189423333333 / 1000000000000),
    (189423333333 / 1000000000000),
    0]

def cost : ℚ := (-5093343339262973131087 / 5177542066200000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : hedge.verify firstStrip lastStrip payout firstGrid.cell lastGrid.cell cost = true := by
  decide +kernel

def certified : TwoFixingHedge.Instance 12 13 (Fin 11) (Fin 11) :=
  ⟨firstGrid, lastGrid, firstStrip, lastStrip, payout, hedge, cost, accepted⟩

theorem witness_gap :
    0 ≤ cost - (-(February0939.Fixings23Memory.lowLaw.price February0939.Fixings23Memory.contract)) ∧ cost - (-(February0939.Fixings23Memory.lowLaw.price February0939.Fixings23Memory.contract)) ≤ (1 / 100000 : ℚ) := by
  rw [February0939.Fixings23Memory.low_price]
  decide +kernel

end Lower

end Case011

namespace Case012

private def firstFixing : Fixing := { February0939.fixing0 with forward := (2607600 / 571), discount := (3997 / 4000) }

private def lastFixing : Fixing := { February0939.fixing2 with forward := (22777650 / 4993), discount := (4993 / 5000) }

def contract : ThresholdPayoff := thresholdContract .autocall firstFixing lastFixing

def firstStrip : FixingPutStrip (Fin 21) where
  strike := ![
    (7423 / 8692),
    (45109 / 52152),
    (5710 / 6519),
    (15417 / 17384),
    (571 / 636),
    (47393 / 52152),
    (3997 / 4346),
    (48535 / 52152),
    (24553 / 26076),
    (16559 / 17384),
    (6281 / 6519),
    (50819 / 52152),
    (8565 / 8692),
    (51961 / 52152),
    (13133 / 13038),
    (17701 / 17384),
    (26837 / 26076),
    (54245 / 52152),
    (2284 / 2173),
    (55387 / 52152),
    (27979 / 26076)]
  quote := ![
    ⟨some (1 / 287), some (54 / 15211)⟩,
    ⟨some (26 / 6519), some (185 / 45633)⟩,
    ⟨some (208 / 45633), some (4 / 861)⟩,
    ⟨some (80 / 15211), some (81 / 15211)⟩,
    ⟨some (92 / 15211), some (40 / 6519)⟩,
    ⟨some (319 / 45633), some (323 / 45633)⟩,
    ⟨some (3 / 371), some (373 / 45633)⟩,
    ⟨some (61 / 6519), some (431 / 45633)⟩,
    ⟨some (165 / 15211), some (499 / 45633)⟩,
    ⟨some (575 / 45633), some (580 / 45633)⟩,
    ⟨some (223 / 15211), some (674 / 45633)⟩,
    ⟨some (19 / 1113), some (785 / 45633)⟩,
    ⟨some (304 / 15211), some (919 / 45633)⟩,
    ⟨some (1072 / 45633), some (1079 / 45633)⟩,
    ⟨some (1265 / 45633), some (8 / 287)⟩,
    ⟨some (214 / 6519), some (1510 / 45633)⟩,
    ⟨some (1762 / 45633), some (606 / 15211)⟩,
    ⟨some (100 / 2173), some (2158 / 45633)⟩,
    ⟨some (830 / 15211), some (2546 / 45633)⟩,
    ⟨some (2914 / 45633), some (425 / 6519)⟩,
    ⟨some (3371 / 45633), some (490 / 6519)⟩]

def lastStrip : FixingPutStrip (Fin 21) where
  strike := ![
    (129818 / 151851),
    (394447 / 455553),
    (399440 / 455553),
    (44937 / 50617),
    (409426 / 455553),
    (414419 / 455553),
    (19972 / 21693),
    (424405 / 455553),
    (429398 / 455553),
    (144797 / 151851),
    (439384 / 455553),
    (444377 / 455553),
    (49930 / 50617),
    (64909 / 65079),
    (459356 / 455553),
    (154783 / 151851),
    (469342 / 455553),
    (474335 / 455553),
    (159776 / 151851),
    (484321 / 455553),
    (9986 / 9297)]
  quote := ![
    ⟨some (5300 / 455553), some (1790 / 151851)⟩,
    ⟨some (830 / 65079), some (5890 / 455553)⟩,
    ⟨some (6380 / 455553), some (6460 / 455553)⟩,
    ⟨some (7010 / 455553), some (7090 / 455553)⟩,
    ⟨some (7690 / 455553), some (7780 / 455553)⟩,
    ⟨some (8450 / 455553), some (1220 / 65079)⟩,
    ⟨some (1030 / 50617), some (1040 / 50617)⟩,
    ⟨some (10160 / 455553), some (10270 / 455553)⟩,
    ⟨some (11150 / 455553), some (1250 / 50617)⟩,
    ⟨some (12220 / 455553), some (1370 / 50617)⟩,
    ⟨some (13400 / 455553), some (1930 / 65079)⟩,
    ⟨some (14710 / 455553), some (14830 / 455553)⟩,
    ⟨some (110 / 3099), some (16300 / 455553)⟩,
    ⟨some (17830 / 455553), some (17960 / 455553)⟩,
    ⟨some (19700 / 455553), some (6610 / 151851)⟩,
    ⟨some (21820 / 455553), some (2440 / 50617)⟩,
    ⟨some (23960 / 455553), some (24620 / 455553)⟩,
    ⟨some (26750 / 455553), some (27400 / 455553)⟩,
    ⟨some (4250 / 65079), some (10180 / 151851)⟩,
    ⟨some (33160 / 455553), some (33920 / 455553)⟩,
    ⟨some (36910 / 455553), some (37750 / 455553)⟩]

def firstGrid : RationalCutGrid 21 where
  cut := ![
    0,
    (7423 / 8692),
    (45109 / 52152),
    (5710 / 6519),
    (15417 / 17384),
    (571 / 636),
    (47393 / 52152),
    (3997 / 4346),
    (48535 / 52152),
    (24553 / 26076),
    (16559 / 17384),
    (6281 / 6519),
    (50819 / 52152),
    (8565 / 8692),
    (51961 / 52152),
    (13133 / 13038),
    (17701 / 17384),
    (26837 / 26076),
    (54245 / 52152),
    (2284 / 2173),
    (55387 / 52152),
    (27979 / 26076)]
  zero := by decide +kernel
  increasing := by unfold StrictMono; decide +kernel

def lastGrid : RationalCutGrid 22 where
  cut := ![
    0,
    (129818 / 151851),
    (394447 / 455553),
    (219692 / 253085),
    (399440 / 455553),
    (44937 / 50617),
    (409426 / 455553),
    (414419 / 455553),
    (19972 / 21693),
    (424405 / 455553),
    (429398 / 455553),
    (144797 / 151851),
    (439384 / 455553),
    (444377 / 455553),
    (49930 / 50617),
    (64909 / 65079),
    (459356 / 455553),
    (154783 / 151851),
    (469342 / 455553),
    (474335 / 455553),
    (159776 / 151851),
    (484321 / 455553),
    (9986 / 9297)]
  zero := by decide +kernel
  increasing := by unfold StrictMono; decide +kernel

namespace Upper

def payout : ThresholdPayoff := contract

def hedge : TwoFixingHedge (Fin 22) (Fin 21) (Fin 21) where
  cash := (2743309868724290689501 / 2639777784000000000000)
  forward := 0
  first := ![
    (-9 / 1000000000000),
    (1 / 125000000000),
    (-7 / 500000000000),
    (7 / 250000000000),
    (-3 / 200000000000),
    (31 / 1000000000000),
    0,
    (-3 / 200000000000),
    (-3 / 1000000000000),
    (1 / 50000000000),
    (-298685100021 / 125000000000),
    (648076800069 / 500000000000),
    (1 / 125000000000),
    (-7 / 1000000000000),
    (-3 / 250000000000),
    (3 / 250000000000),
    (-1 / 1000000000000),
    0,
    0,
    0,
    0]
  last := ![
    (12026599200003 / 1000000000000),
    (-2623985279997 / 200000000000),
    0,
    (-27 / 1000000000000),
    0,
    0,
    (-27 / 1000000000000),
    0,
    (31 / 1000000000000),
    (9 / 250000000000),
    0,
    0,
    (1093327199969 / 1000000000000),
    0,
    (-1 / 1000000000000),
    (-3 / 500000000000),
    0,
    (7 / 500000000000),
    0,
    (-1 / 100000000000),
    (3 / 1000000000000)]
  delta := ![
    (1093327199999 / 1000000000000),
    (1093327199999 / 1000000000000),
    (1093327199999 / 1000000000000),
    (1093327200013 / 1000000000000),
    (1093327200013 / 1000000000000),
    (218665440003 / 200000000000),
    (1366659 / 1250000),
    (1093327199991 / 1000000000000),
    (1093327200013 / 1000000000000),
    (1093327199949 / 1000000000000),
    (1093327199999 / 1000000000000),
    0,
    0,
    0,
    (1 / 1000000000000),
    (1 / 1000000000000),
    0,
    (1 / 1000000000000),
    0,
    0,
    0,
    0]

def cost : ℚ := (40177914429631855763 / 38630894400000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : hedge.verify firstStrip lastStrip payout firstGrid.cell lastGrid.cell cost = true := by
  decide +kernel

def certified : TwoFixingHedge.Instance 21 22 (Fin 21) (Fin 21) :=
  ⟨firstGrid, lastGrid, firstStrip, lastStrip, payout, hedge, cost, accepted⟩

theorem reported_gap :
    0 ≤ cost - (176564091 / 169765625) ∧ cost - (176564091 / 169765625) ≤ (1 / 100000 : ℚ) := by
  decide +kernel

end Upper

namespace Lower

def payout : ThresholdPayoff := contract.scale (-1)

def hedge : TwoFixingHedge (Fin 22) (Fin 21) (Fin 21) where
  cash := (-8229929606056359092281 / 7919333352000000000000)
  forward := 0
  first := ![
    0,
    0,
    (1 / 200000000000),
    (-1 / 125000000000),
    (1 / 250000000000),
    (-1 / 200000000000),
    0,
    (9 / 1000000000000),
    (-1 / 125000000000),
    (3586523180397 / 1000000000000),
    (-896630795099 / 250000000000),
    0,
    0,
    0,
    (1 / 1000000000000),
    0,
    0,
    0,
    (-1 / 500000000000),
    0,
    (1 / 500000000000)]
  last := ![
    (323028490909 / 200000000000),
    (-2422713681821 / 250000000000),
    0,
    (4555530000007 / 500000000000),
    0,
    0,
    0,
    (1 / 1000000000000),
    0,
    (-1 / 1000000000000),
    0,
    0,
    (1 / 1000000000000),
    (1 / 500000000000),
    (-7 / 1000000000000),
    (3 / 500000000000),
    0,
    (-3 / 1000000000000),
    0,
    (-1 / 1000000000000),
    (1 / 1000000000000)]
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

def cost : ℚ := (-150761754293821852501 / 149421384000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : hedge.verify firstStrip lastStrip payout firstGrid.cell lastGrid.cell cost = true := by
  decide +kernel

def certified : TwoFixingHedge.Instance 21 22 (Fin 21) (Fin 21) :=
  ⟨firstGrid, lastGrid, firstStrip, lastStrip, payout, hedge, cost, accepted⟩

theorem reported_gap :
    0 ≤ cost - (-19962653140283893 / 19785171983500000) ∧ cost - (-19962653140283893 / 19785171983500000) ≤ (1 / 100000 : ℚ) := by
  decide +kernel

end Lower

end Case012

namespace Case013

private def firstFixing : Fixing := { February0939.fixing0 with forward := (2607600 / 571), discount := (3997 / 4000) }

private def lastFixing : Fixing := { February0939.fixing2 with forward := (22777650 / 4993), discount := (4993 / 5000) }

def contract : ThresholdPayoff := thresholdContract .autocall firstFixing lastFixing

def firstStrip : FixingPutStrip (Fin 6) where
  strike := ![
    (7423 / 8692),
    (571 / 636),
    (24553 / 26076),
    (8565 / 8692),
    (26837 / 26076),
    (27979 / 26076)]
  quote := ![
    ⟨some (1 / 287), some (54 / 15211)⟩,
    ⟨some (92 / 15211), some (40 / 6519)⟩,
    ⟨some (165 / 15211), some (499 / 45633)⟩,
    ⟨some (304 / 15211), some (919 / 45633)⟩,
    ⟨some (1762 / 45633), some (606 / 15211)⟩,
    ⟨some (3371 / 45633), some (490 / 6519)⟩]

def lastStrip : FixingPutStrip (Fin 6) where
  strike := ![
    (129818 / 151851),
    (409426 / 455553),
    (429398 / 455553),
    (49930 / 50617),
    (469342 / 455553),
    (9986 / 9297)]
  quote := ![
    ⟨some (5300 / 455553), some (1790 / 151851)⟩,
    ⟨some (7690 / 455553), some (7780 / 455553)⟩,
    ⟨some (11150 / 455553), some (1250 / 50617)⟩,
    ⟨some (110 / 3099), some (16300 / 455553)⟩,
    ⟨some (23960 / 455553), some (24620 / 455553)⟩,
    ⟨some (36910 / 455553), some (37750 / 455553)⟩]

def firstGrid : RationalCutGrid 7 where
  cut := ![
    0,
    (7423 / 8692),
    (571 / 636),
    (24553 / 26076),
    (6281 / 6519),
    (8565 / 8692),
    (26837 / 26076),
    (27979 / 26076)]
  zero := by decide +kernel
  increasing := by unfold StrictMono; decide +kernel

def lastGrid : RationalCutGrid 7 where
  cut := ![
    0,
    (129818 / 151851),
    (219692 / 253085),
    (409426 / 455553),
    (429398 / 455553),
    (49930 / 50617),
    (469342 / 455553),
    (9986 / 9297)]
  zero := by decide +kernel
  increasing := by unfold StrictMono; decide +kernel

namespace Upper

def payout : ThresholdPayoff := contract

def hedge : TwoFixingHedge (Fin 8) (Fin 6) (Fin 6) where
  cash := (2286091557240487255267 / 2199814820000000000000)
  forward := 0
  first := ![
    (-252572213283 / 200000000000),
    (112078849387 / 125000000000),
    (-2689892385289 / 1000000000000),
    (1793261590193 / 1000000000000),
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
    (1242417272727 / 1000000000000),
    0,
    0,
    0,
    0,
    0,
    0,
    0]

def cost : ℚ := (6911317293857392022141 / 6599444460000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : hedge.verify firstStrip lastStrip payout firstGrid.cell lastGrid.cell cost = true := by
  decide +kernel

def certified : TwoFixingHedge.Instance 7 7 (Fin 6) (Fin 6) :=
  ⟨firstGrid, lastGrid, firstStrip, lastStrip, payout, hedge, cost, accepted⟩

theorem reported_gap :
    0 ≤ cost - (123675190013161 / 118094362750000) ∧ cost - (123675190013161 / 118094362750000) ≤ (1 / 100000 : ℚ) := by
  decide +kernel

end Upper

namespace Lower

def payout : ThresholdPayoff := contract.scale (-1)

def hedge : TwoFixingHedge (Fin 8) (Fin 6) (Fin 6) where
  cash := (-4516450119999871 / 4346000000000000)
  forward := 0
  first := ![
    0,
    0,
    0,
    (110650160061 / 250000000000),
    (11429514609 / 1000000000000),
    (-454030154853 / 1000000000000)]
  last := ![
    (-290985846087 / 125000000000),
    (1442681422039 / 500000000000),
    0,
    0,
    0,
    (110650160061 / 250000000000)]
  delta := ![
    0,
    0,
    0,
    0,
    (110650160061 / 250000000000),
    (110650160061 / 250000000000),
    (110650160061 / 250000000000),
    0]

def cost : ℚ := (-1988784265877258401913 / 1979833338000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : hedge.verify firstStrip lastStrip payout firstGrid.cell lastGrid.cell cost = true := by
  decide +kernel

def certified : TwoFixingHedge.Instance 7 7 (Fin 6) (Fin 6) :=
  ⟨firstGrid, lastGrid, firstStrip, lastStrip, payout, hedge, cost, accepted⟩

theorem reported_gap :
    0 ≤ cost - (-5042622901076477638230093 / 5019927313615823859250000) ∧ cost - (-5042622901076477638230093 / 5019927313615823859250000) ≤ (1 / 100000 : ℚ) := by
  decide +kernel

end Lower

end Case013

namespace Case014

private def firstFixing : Fixing := { February0939.fixing0 with forward := (2607600 / 571), discount := (3997 / 4000) }

private def lastFixing : Fixing := { February0939.fixing2 with forward := (910650447 / 199720), discount := (4993 / 5000) }

def contract : ThresholdPayoff := thresholdContract .autocall firstFixing lastFixing

def firstStrip : FixingPutStrip (Fin 11) where
  strike := ![
    (7423 / 8692),
    (5710 / 6519),
    (571 / 636),
    (3997 / 4346),
    (24553 / 26076),
    (6281 / 6519),
    (8565 / 8692),
    (13133 / 13038),
    (26837 / 26076),
    (2284 / 2173),
    (27979 / 26076)]
  quote := ![
    ⟨some (1 / 287), some (54 / 15211)⟩,
    ⟨some (208 / 45633), some (4 / 861)⟩,
    ⟨some (92 / 15211), some (40 / 6519)⟩,
    ⟨some (3 / 371), some (373 / 45633)⟩,
    ⟨some (165 / 15211), some (499 / 45633)⟩,
    ⟨some (223 / 15211), some (674 / 45633)⟩,
    ⟨some (304 / 15211), some (919 / 45633)⟩,
    ⟨some (1265 / 45633), some (8 / 287)⟩,
    ⟨some (1762 / 45633), some (606 / 15211)⟩,
    ⟨some (830 / 15211), some (2546 / 45633)⟩,
    ⟨some (3371 / 45633), some (490 / 6519)⟩]

def lastStrip : FixingPutStrip (Fin 11) where
  strike := ![
    (259636000 / 303550149),
    (798880000 / 910650447),
    (818852000 / 910650447),
    (39944000 / 43364307),
    (858796000 / 910650447),
    (878768000 / 910650447),
    (99860000 / 101183383),
    (918712000 / 910650447),
    (938684000 / 910650447),
    (319552000 / 303550149),
    (19972000 / 18584703)]
  quote := ![
    ⟨some (10600000 / 910650447), some (3580000 / 303550149)⟩,
    ⟨some (12760000 / 910650447), some (12920000 / 910650447)⟩,
    ⟨some (15380000 / 910650447), some (15560000 / 910650447)⟩,
    ⟨some (2060000 / 101183383), some (2080000 / 101183383)⟩,
    ⟨some (22300000 / 910650447), some (2500000 / 101183383)⟩,
    ⟨some (26800000 / 910650447), some (3860000 / 130092921)⟩,
    ⟨some (220000 / 6194901), some (32600000 / 910650447)⟩,
    ⟨some (39400000 / 910650447), some (13220000 / 303550149)⟩,
    ⟨some (47920000 / 910650447), some (49240000 / 910650447)⟩,
    ⟨some (8500000 / 130092921), some (20360000 / 303550149)⟩,
    ⟨some (73820000 / 910650447), some (75500000 / 910650447)⟩]

def firstGrid : RationalCutGrid 11 where
  cut := ![
    0,
    (7423 / 8692),
    (5710 / 6519),
    (571 / 636),
    (3997 / 4346),
    (24553 / 26076),
    (6281 / 6519),
    (8565 / 8692),
    (13133 / 13038),
    (26837 / 26076),
    (2284 / 2173),
    (27979 / 26076)]
  zero := by decide +kernel
  increasing := by unfold StrictMono; decide +kernel

def lastGrid : RationalCutGrid 12 where
  cut := ![
    0,
    (259636000 / 303550149),
    (87876800 / 101183383),
    (798880000 / 910650447),
    (818852000 / 910650447),
    (39944000 / 43364307),
    (858796000 / 910650447),
    (878768000 / 910650447),
    (99860000 / 101183383),
    (918712000 / 910650447),
    (938684000 / 910650447),
    (319552000 / 303550149),
    (19972000 / 18584703)]
  zero := by decide +kernel
  increasing := by unfold StrictMono; decide +kernel

namespace Upper

def payout : ThresholdPayoff := contract

def hedge : TwoFixingHedge (Fin 12) (Fin 11) (Fin 11) where
  cash := (51961 / 50000)
  forward := 0
  first := ![
    0,
    0,
    0,
    0,
    0,
    (-858402069 / 500000000),
    (390014751 / 625000000),
    0,
    0,
    0,
    0]
  last := ![
    (24587562069 / 2500000000),
    (-19123659387 / 1250000000),
    (2731951341 / 625000000),
    0,
    0,
    0,
    (2731951341 / 2500000000),
    0,
    0,
    0,
    0]
  delta := ![
    (2731951341 / 2500000000),
    (2731951341 / 2500000000),
    (2731951341 / 2500000000),
    (2731951341 / 2500000000),
    (2731951341 / 2500000000),
    (2731951341 / 2500000000),
    0,
    0,
    0,
    0,
    0,
    0]

def cost : ℚ := (5660936956851 / 5432500000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : hedge.verify firstStrip lastStrip payout firstGrid.cell lastGrid.cell cost = true := by
  decide +kernel

def certified : TwoFixingHedge.Instance 11 12 (Fin 11) (Fin 11) :=
  ⟨firstGrid, lastGrid, firstStrip, lastStrip, payout, hedge, cost, accepted⟩

theorem reported_gap :
    0 ≤ cost - (5660936956851 / 5432500000000) ∧ cost - (5660936956851 / 5432500000000) ≤ (1 / 100000 : ℚ) := by
  decide +kernel

end Upper

namespace Lower

def payout : ThresholdPayoff := contract.scale (-1)

def hedge : TwoFixingHedge (Fin 12) (Fin 11) (Fin 11) where
  cash := (-27098700719999797 / 26076000000000000)
  forward := 0
  first := ![
    0,
    0,
    0,
    0,
    (147564758169 / 500000000000),
    0,
    0,
    0,
    0,
    (4496898433 / 200000000000),
    (-317614008503 / 1000000000000)]
  last := ![
    0,
    (-1096513954381 / 250000000000),
    (1281439088649 / 250000000000),
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    (147564758169 / 500000000000)]
  delta := ![
    0,
    0,
    0,
    0,
    0,
    0,
    (147564758169 / 500000000000),
    (147564758169 / 500000000000),
    (147564758169 / 500000000000),
    (147564758169 / 500000000000),
    (147564758169 / 500000000000),
    0]

def cost : ℚ := (-7975590344922485846577061 / 7915373685324000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : hedge.verify firstStrip lastStrip payout firstGrid.cell lastGrid.cell cost = true := by
  decide +kernel

def certified : TwoFixingHedge.Instance 11 12 (Fin 11) (Fin 11) :=
  ⟨firstGrid, lastGrid, firstStrip, lastStrip, payout, hedge, cost, accepted⟩

theorem reported_gap :
    0 ≤ cost - (-208289697979824159109 / 206717085884826343750) ∧ cost - (-208289697979824159109 / 206717085884826343750) ≤ (1 / 100000 : ℚ) := by
  decide +kernel

end Lower

end Case014

namespace Case015

private def firstFixing : Fixing := { February0939.fixing0 with forward := (2607600 / 571), discount := (3997 / 4000) }

private def lastFixing : Fixing := { February0939.fixing2 with forward := (911561553 / 199720), discount := (4993 / 5000) }

def contract : ThresholdPayoff := thresholdContract .autocall firstFixing lastFixing

def firstStrip : FixingPutStrip (Fin 11) where
  strike := ![
    (7423 / 8692),
    (5710 / 6519),
    (571 / 636),
    (3997 / 4346),
    (24553 / 26076),
    (6281 / 6519),
    (8565 / 8692),
    (13133 / 13038),
    (26837 / 26076),
    (2284 / 2173),
    (27979 / 26076)]
  quote := ![
    ⟨some (1 / 287), some (54 / 15211)⟩,
    ⟨some (208 / 45633), some (4 / 861)⟩,
    ⟨some (92 / 15211), some (40 / 6519)⟩,
    ⟨some (3 / 371), some (373 / 45633)⟩,
    ⟨some (165 / 15211), some (499 / 45633)⟩,
    ⟨some (223 / 15211), some (674 / 45633)⟩,
    ⟨some (304 / 15211), some (919 / 45633)⟩,
    ⟨some (1265 / 45633), some (8 / 287)⟩,
    ⟨some (1762 / 45633), some (606 / 15211)⟩,
    ⟨some (830 / 15211), some (2546 / 45633)⟩,
    ⟨some (3371 / 45633), some (490 / 6519)⟩]

def lastStrip : FixingPutStrip (Fin 11) where
  strike := ![
    (259636000 / 303853851),
    (798880000 / 911561553),
    (818852000 / 911561553),
    (39944000 / 43407693),
    (858796000 / 911561553),
    (878768000 / 911561553),
    (99860000 / 101284617),
    (39944000 / 39633111),
    (938684000 / 911561553),
    (319552000 / 303853851),
    (19972000 / 18603297)]
  quote := ![
    ⟨some (10600000 / 911561553), some (3580000 / 303853851)⟩,
    ⟨some (440000 / 31433157), some (12920000 / 911561553)⟩,
    ⟨some (15380000 / 911561553), some (15560000 / 911561553)⟩,
    ⟨some (2060000 / 101284617), some (2080000 / 101284617)⟩,
    ⟨some (22300000 / 911561553), some (2500000 / 101284617)⟩,
    ⟨some (26800000 / 911561553), some (3860000 / 130223079)⟩,
    ⟨some (220000 / 6201099), some (32600000 / 911561553)⟩,
    ⟨some (39400000 / 911561553), some (13220000 / 303853851)⟩,
    ⟨some (47920000 / 911561553), some (49240000 / 911561553)⟩,
    ⟨some (8500000 / 130223079), some (20360000 / 303853851)⟩,
    ⟨some (73820000 / 911561553), some (75500000 / 911561553)⟩]

def firstGrid : RationalCutGrid 11 where
  cut := ![
    0,
    (7423 / 8692),
    (5710 / 6519),
    (571 / 636),
    (3997 / 4346),
    (24553 / 26076),
    (6281 / 6519),
    (8565 / 8692),
    (13133 / 13038),
    (26837 / 26076),
    (2284 / 2173),
    (27979 / 26076)]
  zero := by decide +kernel
  increasing := by unfold StrictMono; decide +kernel

def lastGrid : RationalCutGrid 12 where
  cut := ![
    0,
    (259636000 / 303853851),
    (87876800 / 101284617),
    (798880000 / 911561553),
    (818852000 / 911561553),
    (39944000 / 43407693),
    (858796000 / 911561553),
    (878768000 / 911561553),
    (99860000 / 101284617),
    (39944000 / 39633111),
    (938684000 / 911561553),
    (319552000 / 303853851),
    (19972000 / 18603297)]
  zero := by decide +kernel
  increasing := by unfold StrictMono; decide +kernel

namespace Upper

def payout : ThresholdPayoff := contract

def hedge : TwoFixingHedge (Fin 12) (Fin 11) (Fin 11) where
  cash := (51961 / 50000)
  forward := 0
  first := ![
    0,
    0,
    0,
    0,
    0,
    (-883001931 / 500000000),
    (420081249 / 625000000),
    0,
    0,
    0,
    0]
  last := ![
    (24612161931 / 2500000000),
    (-19142792613 / 1250000000),
    (2734684659 / 625000000),
    0,
    0,
    0,
    (2734684659 / 2500000000),
    0,
    0,
    0,
    0]
  delta := ![
    (2734684659 / 2500000000),
    (2734684659 / 2500000000),
    (2734684659 / 2500000000),
    (2734684659 / 2500000000),
    (2734684659 / 2500000000),
    (2734684659 / 2500000000),
    0,
    0,
    0,
    0,
    0,
    0]

def cost : ℚ := (5662281619149 / 5432500000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : hedge.verify firstStrip lastStrip payout firstGrid.cell lastGrid.cell cost = true := by
  decide +kernel

def certified : TwoFixingHedge.Instance 11 12 (Fin 11) (Fin 11) :=
  ⟨firstGrid, lastGrid, firstStrip, lastStrip, payout, hedge, cost, accepted⟩

theorem reported_gap :
    0 ≤ cost - (5662281619149 / 5432500000000) ∧ cost - (5662281619149 / 5432500000000) ≤ (1 / 100000 : ℚ) := by
  decide +kernel

end Upper

namespace Lower

def payout : ThresholdPayoff := contract.scale (-1)

def hedge : TwoFixingHedge (Fin 12) (Fin 11) (Fin 11) where
  cash := (-2744681523621935696102749 / 2641097672892000000000000)
  forward := 0
  first := ![
    0,
    0,
    0,
    0,
    (1793261590193 / 1000000000000),
    (-1793261590193 / 1000000000000),
    0,
    0,
    0,
    0,
    0]
  last := ![
    0,
    (-6753842415409 / 1000000000000),
    (1557941563309 / 200000000000),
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

def cost : ℚ := (-2660835382056878908139189 / 2641097672892000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : hedge.verify firstStrip lastStrip payout firstGrid.cell lastGrid.cell cost = true := by
  decide +kernel

def certified : TwoFixingHedge.Instance 11 12 (Fin 11) (Fin 11) :=
  ⟨firstGrid, lastGrid, firstStrip, lastStrip, payout, hedge, cost, accepted⟩

theorem reported_gap :
    0 ≤ cost - (-553694731 / 549587500) ∧ cost - (-553694731 / 549587500) ≤ (1 / 100000 : ℚ) := by
  decide +kernel

end Lower

end Case015

namespace Case016

private def firstFixing : Fixing := { February0939.fixing0 with forward := (2607600 / 571), discount := (3997 / 4000) }

private def lastFixing : Fixing := { February0939.fixing2 with forward := (22777650 / 4993), discount := (4988007 / 5000000) }

def contract : ThresholdPayoff := thresholdContract .autocall firstFixing lastFixing

def firstStrip : FixingPutStrip (Fin 11) where
  strike := ![
    (7423 / 8692),
    (5710 / 6519),
    (571 / 636),
    (3997 / 4346),
    (24553 / 26076),
    (6281 / 6519),
    (8565 / 8692),
    (13133 / 13038),
    (26837 / 26076),
    (2284 / 2173),
    (27979 / 26076)]
  quote := ![
    ⟨some (1 / 287), some (54 / 15211)⟩,
    ⟨some (208 / 45633), some (4 / 861)⟩,
    ⟨some (92 / 15211), some (40 / 6519)⟩,
    ⟨some (3 / 371), some (373 / 45633)⟩,
    ⟨some (165 / 15211), some (499 / 45633)⟩,
    ⟨some (223 / 15211), some (674 / 45633)⟩,
    ⟨some (304 / 15211), some (919 / 45633)⟩,
    ⟨some (1265 / 45633), some (8 / 287)⟩,
    ⟨some (1762 / 45633), some (606 / 15211)⟩,
    ⟨some (830 / 15211), some (2546 / 45633)⟩,
    ⟨some (3371 / 45633), some (490 / 6519)⟩]

def lastStrip : FixingPutStrip (Fin 11) where
  strike := ![
    (129818 / 151851),
    (399440 / 455553),
    (409426 / 455553),
    (19972 / 21693),
    (429398 / 455553),
    (439384 / 455553),
    (49930 / 50617),
    (459356 / 455553),
    (469342 / 455553),
    (159776 / 151851),
    (9986 / 9297)]
  quote := ![
    ⟨some (5300000 / 455097447), some (1790000 / 151699149)⟩,
    ⟨some (6380000 / 455097447), some (6460000 / 455097447)⟩,
    ⟨some (7690000 / 455097447), some (7780000 / 455097447)⟩,
    ⟨some (1030000 / 50566383), some (1040000 / 50566383)⟩,
    ⟨some (11150000 / 455097447), some (1250000 / 50566383)⟩,
    ⟨some (13400000 / 455097447), some (1930000 / 65013921)⟩,
    ⟨some (110000 / 3095901), some (16300000 / 455097447)⟩,
    ⟨some (19700000 / 455097447), some (6610000 / 151699149)⟩,
    ⟨some (23960000 / 455097447), some (24620000 / 455097447)⟩,
    ⟨some (4250000 / 65013921), some (10180000 / 151699149)⟩,
    ⟨some (36910000 / 455097447), some (37750000 / 455097447)⟩]

def firstGrid : RationalCutGrid 11 where
  cut := ![
    0,
    (7423 / 8692),
    (5710 / 6519),
    (571 / 636),
    (3997 / 4346),
    (24553 / 26076),
    (6281 / 6519),
    (8565 / 8692),
    (13133 / 13038),
    (26837 / 26076),
    (2284 / 2173),
    (27979 / 26076)]
  zero := by decide +kernel
  increasing := by unfold StrictMono; decide +kernel

def lastGrid : RationalCutGrid 12 where
  cut := ![
    0,
    (129818 / 151851),
    (219692 / 253085),
    (399440 / 455553),
    (409426 / 455553),
    (19972 / 21693),
    (429398 / 455553),
    (439384 / 455553),
    (49930 / 50617),
    (459356 / 455553),
    (469342 / 455553),
    (159776 / 151851),
    (9986 / 9297)]
  zero := by decide +kernel
  increasing := by unfold StrictMono; decide +kernel

namespace Upper

def payout : ThresholdPayoff := contract

def hedge : TwoFixingHedge (Fin 12) (Fin 11) (Fin 11) where
  cash := (51961 / 50000)
  forward := 0
  first := ![
    0,
    0,
    0,
    0,
    0,
    (-423051069 / 250000000),
    (187490751 / 312500000),
    0,
    0,
    0,
    0]
  last := ![
    (12287631069 / 1250000000),
    (-9557046387 / 625000000),
    (1365292341 / 312500000),
    0,
    0,
    0,
    (1365292341 / 1250000000),
    0,
    0,
    0,
    0]
  delta := ![
    (1365292341 / 1250000000),
    (1365292341 / 1250000000),
    (1365292341 / 1250000000),
    (1365292341 / 1250000000),
    (1365292341 / 1250000000),
    (1365292341 / 1250000000),
    0,
    0,
    0,
    0,
    0,
    0]

def cost : ℚ := (2830132312851 / 2716250000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : hedge.verify firstStrip lastStrip payout firstGrid.cell lastGrid.cell cost = true := by
  decide +kernel

def certified : TwoFixingHedge.Instance 11 12 (Fin 11) (Fin 11) :=
  ⟨firstGrid, lastGrid, firstStrip, lastStrip, payout, hedge, cost, accepted⟩

theorem reported_gap :
    0 ≤ cost - (2830132312851 / 2716250000000) ∧ cost - (2830132312851 / 2716250000000) ≤ (1 / 100000 : ℚ) := by
  decide +kernel

end Upper

namespace Lower

def payout : ThresholdPayoff := contract.scale (-1)

def hedge : TwoFixingHedge (Fin 12) (Fin 11) (Fin 11) where
  cash := (-1371654934343703367007 / 1319888892000000000000)
  forward := 0
  first := ![
    0,
    0,
    0,
    0,
    (288187659739 / 1000000000000),
    0,
    0,
    0,
    0,
    (14884050169 / 1000000000000),
    (-75767927477 / 250000000000)]
  last := ![
    0,
    (-177528617469 / 40000000000),
    (5184340156531 / 1000000000000),
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    (288187659739 / 1000000000000)]
  delta := ![
    0,
    0,
    0,
    0,
    0,
    0,
    (288187659739 / 1000000000000),
    (288187659739 / 1000000000000),
    (288187659739 / 1000000000000),
    (288187659739 / 1000000000000),
    (288187659739 / 1000000000000),
    0]

def cost : ℚ := (-3984636953781827283406903 / 3955707009324000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : hedge.verify firstStrip lastStrip payout firstGrid.cell lastGrid.cell cost = true := by
  decide +kernel

def certified : TwoFixingHedge.Instance 11 12 (Fin 11) (Fin 11) :=
  ⟨firstGrid, lastGrid, firstStrip, lastStrip, payout, hedge, cost, accepted⟩

theorem reported_gap :
    0 ≤ cost - (-103642123351252314251761 / 102889643035734843750000) ∧ cost - (-103642123351252314251761 / 102889643035734843750000) ≤ (1 / 100000 : ℚ) := by
  decide +kernel

end Lower

end Case016

namespace Case017

private def firstFixing : Fixing := { February0939.fixing0 with forward := (2607600 / 571), discount := (3997 / 4000) }

private def lastFixing : Fixing := { February0939.fixing2 with forward := (22777650 / 4993), discount := (4997993 / 5000000) }

def contract : ThresholdPayoff := thresholdContract .autocall firstFixing lastFixing

def firstStrip : FixingPutStrip (Fin 11) where
  strike := ![
    (7423 / 8692),
    (5710 / 6519),
    (571 / 636),
    (3997 / 4346),
    (24553 / 26076),
    (6281 / 6519),
    (8565 / 8692),
    (13133 / 13038),
    (26837 / 26076),
    (2284 / 2173),
    (27979 / 26076)]
  quote := ![
    ⟨some (1 / 287), some (54 / 15211)⟩,
    ⟨some (208 / 45633), some (4 / 861)⟩,
    ⟨some (92 / 15211), some (40 / 6519)⟩,
    ⟨some (3 / 371), some (373 / 45633)⟩,
    ⟨some (165 / 15211), some (499 / 45633)⟩,
    ⟨some (223 / 15211), some (674 / 45633)⟩,
    ⟨some (304 / 15211), some (919 / 45633)⟩,
    ⟨some (1265 / 45633), some (8 / 287)⟩,
    ⟨some (1762 / 45633), some (606 / 15211)⟩,
    ⟨some (830 / 15211), some (2546 / 45633)⟩,
    ⟨some (3371 / 45633), some (490 / 6519)⟩]

def lastStrip : FixingPutStrip (Fin 11) where
  strike := ![
    (129818 / 151851),
    (399440 / 455553),
    (409426 / 455553),
    (19972 / 21693),
    (429398 / 455553),
    (439384 / 455553),
    (49930 / 50617),
    (459356 / 455553),
    (469342 / 455553),
    (159776 / 151851),
    (9986 / 9297)]
  quote := ![
    ⟨some (5300000 / 456008553), some (1790000 / 152002851)⟩,
    ⟨some (580000 / 41455323), some (6460000 / 456008553)⟩,
    ⟨some (7690000 / 456008553), some (7780000 / 456008553)⟩,
    ⟨some (1030000 / 50667617), some (80000 / 3897509)⟩,
    ⟨some (11150000 / 456008553), some (1250000 / 50667617)⟩,
    ⟨some (13400000 / 456008553), some (1930000 / 65144079)⟩,
    ⟨some (10000 / 282009), some (16300000 / 456008553)⟩,
    ⟨some (19700000 / 456008553), some (6610000 / 152002851)⟩,
    ⟨some (23960000 / 456008553), some (24620000 / 456008553)⟩,
    ⟨some (4250000 / 65144079), some (10180000 / 152002851)⟩,
    ⟨some (36910000 / 456008553), some (37750000 / 456008553)⟩]

def firstGrid : RationalCutGrid 11 where
  cut := ![
    0,
    (7423 / 8692),
    (5710 / 6519),
    (571 / 636),
    (3997 / 4346),
    (24553 / 26076),
    (6281 / 6519),
    (8565 / 8692),
    (13133 / 13038),
    (26837 / 26076),
    (2284 / 2173),
    (27979 / 26076)]
  zero := by decide +kernel
  increasing := by unfold StrictMono; decide +kernel

def lastGrid : RationalCutGrid 12 where
  cut := ![
    0,
    (129818 / 151851),
    (219692 / 253085),
    (399440 / 455553),
    (409426 / 455553),
    (19972 / 21693),
    (429398 / 455553),
    (439384 / 455553),
    (49930 / 50617),
    (459356 / 455553),
    (469342 / 455553),
    (159776 / 151851),
    (9986 / 9297)]
  zero := by decide +kernel
  increasing := by unfold StrictMono; decide +kernel

namespace Upper

def payout : ThresholdPayoff := contract

def hedge : TwoFixingHedge (Fin 12) (Fin 11) (Fin 11) where
  cash := (51961 / 50000)
  forward := 0
  first := ![
    0,
    0,
    0,
    0,
    0,
    (-447650931 / 250000000),
    (217557249 / 312500000),
    0,
    0,
    0,
    0]
  last := ![
    (12312230931 / 1250000000),
    (-9576179613 / 625000000),
    (1368025659 / 312500000),
    0,
    0,
    0,
    (1368025659 / 1250000000),
    0,
    0,
    0,
    0]
  delta := ![
    (1368025659 / 1250000000),
    (1368025659 / 1250000000),
    (1368025659 / 1250000000),
    (1368025659 / 1250000000),
    (1368025659 / 1250000000),
    (1368025659 / 1250000000),
    0,
    0,
    0,
    0,
    0,
    0]

def cost : ℚ := (2831476975149 / 2716250000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : hedge.verify firstStrip lastStrip payout firstGrid.cell lastGrid.cell cost = true := by
  decide +kernel

def certified : TwoFixingHedge.Instance 11 12 (Fin 11) (Fin 11) :=
  ⟨firstGrid, lastGrid, firstStrip, lastStrip, payout, hedge, cost, accepted⟩

theorem reported_gap :
    0 ≤ cost - (2831476975149 / 2716250000000) ∧ cost - (2831476975149 / 2716250000000) ≤ (1 / 100000 : ℚ) := by
  decide +kernel

end Upper

namespace Lower

def payout : ThresholdPayoff := contract.scale (-1)

def hedge : TwoFixingHedge (Fin 12) (Fin 11) (Fin 11) where
  cash := (-5419740143999753 / 5215200000000000)
  forward := 0
  first := ![
    0,
    0,
    0,
    0,
    (12178589719 / 40000000000),
    0,
    0,
    0,
    0,
    (3144942787 / 200000000000),
    (-32018945691 / 100000000000)]
  last := ![
    0,
    (-4321499705203 / 1000000000000),
    (5053418037229 / 1000000000000),
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    (12178589719 / 40000000000)]
  delta := ![
    0,
    0,
    0,
    0,
    0,
    0,
    (12178589719 / 40000000000),
    (12178589719 / 40000000000),
    (12178589719 / 40000000000),
    (12178589719 / 40000000000),
    (12178589719 / 40000000000),
    0]

def cost : ℚ := (-266278229500694584276861 / 264241756178400000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : hedge.verify firstStrip lastStrip payout firstGrid.cell lastGrid.cell cost = true := by
  decide +kernel

def certified : TwoFixingHedge.Instance 11 12 (Fin 11) (Fin 11) :=
  ⟨firstGrid, lastGrid, firstStrip, lastStrip, payout, hedge, cost, accepted⟩

theorem reported_gap :
    0 ≤ cost - (-103786385145270334761 / 102992635671406250000) ∧ cost - (-103786385145270334761 / 102992635671406250000) ≤ (1 / 100000 : ℚ) := by
  decide +kernel

end Lower

end Case017

namespace Case018

private def firstFixing : Fixing := { February0939.fixing0 with forward := (2607600 / 571), discount := (3997 / 4000) }

private def lastFixing : Fixing := { February0939.fixing2 with forward := (22777650 / 4993), discount := (4993 / 5000) }

def contract : ThresholdPayoff := thresholdContract .autocall firstFixing lastFixing

def firstStrip : FixingPutStrip (Fin 11) where
  strike := ![
    (7423 / 8692),
    (5710 / 6519),
    (571 / 636),
    (3997 / 4346),
    (24553 / 26076),
    (6281 / 6519),
    (8565 / 8692),
    (13133 / 13038),
    (26837 / 26076),
    (2284 / 2173),
    (27979 / 26076)]
  quote := ![
    ⟨some (425 / 121688), some (431 / 121688)⟩,
    ⟨some (139 / 30422), some (141 / 30422)⟩,
    ⟨some (79 / 13038), some (559 / 91266)⟩,
    ⟨some (739 / 91266), some (745 / 91266)⟩,
    ⟨some (991 / 91266), some (997 / 91266)⟩,
    ⟨some (5357 / 365064), some (5387 / 365064)⟩,
    ⟨some (7303 / 365064), some (7345 / 365064)⟩,
    ⟨some (247 / 8904), some (10169 / 365064)⟩,
    ⟨some (1769 / 45633), some (1811 / 45633)⟩,
    ⟨some (2497 / 45633), some (2539 / 45633)⟩,
    ⟨some (1287 / 17384), some (9127 / 121688)⟩]

def lastStrip : FixingPutStrip (Fin 11) where
  strike := ![
    (129818 / 151851),
    (399440 / 455553),
    (409426 / 455553),
    (19972 / 21693),
    (429398 / 455553),
    (439384 / 455553),
    (49930 / 50617),
    (459356 / 455553),
    (469342 / 455553),
    (159776 / 151851),
    (9986 / 9297)]
  quote := ![
    ⟨some (21235 / 1822212), some (21445 / 1822212)⟩,
    ⟨some (710 / 50617), some (2150 / 151851)⟩,
    ⟨some (30805 / 1822212), some (31075 / 1822212)⟩,
    ⟨some (4125 / 202468), some (4155 / 202468)⟩,
    ⟨some (22325 / 911106), some (22475 / 911106)⟩,
    ⟨some (365 / 12396), some (17995 / 607404)⟩,
    ⟨some (64745 / 1822212), some (9305 / 260316)⟩,
    ⟨some (78865 / 1822212), some (79255 / 1822212)⟩,
    ⟨some (48085 / 911106), some (49075 / 911106)⟩,
    ⟨some (119395 / 1822212), some (2485 / 37188)⟩,
    ⟨some (37015 / 455553), some (37645 / 455553)⟩]

def firstGrid : RationalCutGrid 11 where
  cut := ![
    0,
    (7423 / 8692),
    (5710 / 6519),
    (571 / 636),
    (3997 / 4346),
    (24553 / 26076),
    (6281 / 6519),
    (8565 / 8692),
    (13133 / 13038),
    (26837 / 26076),
    (2284 / 2173),
    (27979 / 26076)]
  zero := by decide +kernel
  increasing := by unfold StrictMono; decide +kernel

def lastGrid : RationalCutGrid 12 where
  cut := ![
    0,
    (129818 / 151851),
    (219692 / 253085),
    (399440 / 455553),
    (409426 / 455553),
    (19972 / 21693),
    (429398 / 455553),
    (439384 / 455553),
    (49930 / 50617),
    (459356 / 455553),
    (469342 / 455553),
    (159776 / 151851),
    (9986 / 9297)]
  zero := by decide +kernel
  increasing := by unfold StrictMono; decide +kernel

namespace Upper

def payout : ThresholdPayoff := contract

def hedge : TwoFixingHedge (Fin 12) (Fin 11) (Fin 11) where
  cash := (51961 / 50000)
  forward := 0
  first := ![
    0,
    0,
    0,
    0,
    0,
    (-435351 / 250000),
    (50631 / 78125),
    0,
    0,
    0,
    0]
  last := ![
    (12299931 / 1250000),
    (-9566613 / 625000),
    (1366659 / 312500),
    0,
    0,
    0,
    (1366659 / 1250000),
    0,
    0,
    0,
    0]
  delta := ![
    (1366659 / 1250000),
    (1366659 / 1250000),
    (1366659 / 1250000),
    (1366659 / 1250000),
    (1366659 / 1250000),
    (1366659 / 1250000),
    0,
    0,
    0,
    0,
    0,
    0]

def cost : ℚ := (4526209257 / 4346000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : hedge.verify firstStrip lastStrip payout firstGrid.cell lastGrid.cell cost = true := by
  decide +kernel

def certified : TwoFixingHedge.Instance 11 12 (Fin 11) (Fin 11) :=
  ⟨firstGrid, lastGrid, firstStrip, lastStrip, payout, hedge, cost, accepted⟩

theorem reported_gap :
    0 ≤ cost - (4526209257 / 4346000000) ∧ cost - (4526209257 / 4346000000) ≤ (1 / 100000 : ℚ) := by
  decide +kernel

end Upper

namespace Lower

def payout : ThresholdPayoff := contract.scale (-1)

def hedge : TwoFixingHedge (Fin 12) (Fin 11) (Fin 11) where
  cash := (-27098700719999797 / 26076000000000000)
  forward := 0
  first := ![
    0,
    0,
    0,
    0,
    (1793261590193 / 1000000000000),
    (-1793261590193 / 1000000000000),
    0,
    0,
    0,
    0,
    0]
  last := ![
    0,
    (-3375233590909 / 500000000000),
    (7785814909091 / 1000000000000),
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

def cost : ℚ := (-30119106308600131457 / 29884276800000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : hedge.verify firstStrip lastStrip payout firstGrid.cell lastGrid.cell cost = true := by
  decide +kernel

def certified : TwoFixingHedge.Instance 11 12 (Fin 11) (Fin 11) :=
  ⟨firstGrid, lastGrid, firstStrip, lastStrip, payout, hedge, cost, accepted⟩

theorem reported_gap :
    0 ≤ cost - (-44312491011 / 43967000000) ∧ cost - (-44312491011 / 43967000000) ≤ (1 / 100000 : ℚ) := by
  decide +kernel

end Lower

end Case018

namespace Case019

private def firstFixing : Fixing := { February0939.fixing0 with forward := (2607600 / 571), discount := (3997 / 4000) }

private def lastFixing : Fixing := { February0939.fixing2 with forward := (22777650 / 4993), discount := (4993 / 5000) }

def contract : ThresholdPayoff := thresholdContract .autocall firstFixing lastFixing

def firstStrip : FixingPutStrip (Fin 11) where
  strike := ![
    (7423 / 8692),
    (5710 / 6519),
    (571 / 636),
    (3997 / 4346),
    (24553 / 26076),
    (6281 / 6519),
    (8565 / 8692),
    (13133 / 13038),
    (26837 / 26076),
    (2284 / 2173),
    (27979 / 26076)]
  quote := ![
    ⟨some (211 / 60844), some (31 / 8692)⟩,
    ⟨some (69 / 15211), some (71 / 15211)⟩,
    ⟨some (275 / 45633), some (281 / 45633)⟩,
    ⟨some (368 / 45633), some (374 / 45633)⟩,
    ⟨some (494 / 45633), some (500 / 45633)⟩,
    ⟨some (2671 / 182532), some (2701 / 182532)⟩,
    ⟨some (3641 / 182532), some (3683 / 182532)⟩,
    ⟨some (5053 / 182532), some (5095 / 182532)⟩,
    ⟨some (1748 / 45633), some (1832 / 45633)⟩,
    ⟨some (2476 / 45633), some (2560 / 45633)⟩,
    ⟨some (4475 / 60844), some (4593 / 60844)⟩]

def lastStrip : FixingPutStrip (Fin 11) where
  strike := ![
    (129818 / 151851),
    (399440 / 455553),
    (409426 / 455553),
    (19972 / 21693),
    (429398 / 455553),
    (439384 / 455553),
    (49930 / 50617),
    (459356 / 455553),
    (469342 / 455553),
    (159776 / 151851),
    (9986 / 9297)]
  quote := ![
    ⟨some (10565 / 911106), some (10775 / 911106)⟩,
    ⟨some (2120 / 151851), some (720 / 50617)⟩,
    ⟨some (15335 / 911106), some (15605 / 911106)⟩,
    ⟨some (2055 / 101234), some (2085 / 101234)⟩,
    ⟨some (11125 / 455553), some (11275 / 455553)⟩,
    ⟨some (8915 / 303702), some (9025 / 303702)⟩,
    ⟨some (32275 / 911106), some (32665 / 911106)⟩,
    ⟨some (39335 / 911106), some (5675 / 130158)⟩,
    ⟨some (23795 / 455553), some (24785 / 455553)⟩,
    ⟨some (59105 / 911106), some (61475 / 911106)⟩,
    ⟨some (36700 / 455553), some (37960 / 455553)⟩]

def firstGrid : RationalCutGrid 11 where
  cut := ![
    0,
    (7423 / 8692),
    (5710 / 6519),
    (571 / 636),
    (3997 / 4346),
    (24553 / 26076),
    (6281 / 6519),
    (8565 / 8692),
    (13133 / 13038),
    (26837 / 26076),
    (2284 / 2173),
    (27979 / 26076)]
  zero := by decide +kernel
  increasing := by unfold StrictMono; decide +kernel

def lastGrid : RationalCutGrid 12 where
  cut := ![
    0,
    (129818 / 151851),
    (219692 / 253085),
    (399440 / 455553),
    (409426 / 455553),
    (19972 / 21693),
    (429398 / 455553),
    (439384 / 455553),
    (49930 / 50617),
    (459356 / 455553),
    (469342 / 455553),
    (159776 / 151851),
    (9986 / 9297)]
  zero := by decide +kernel
  increasing := by unfold StrictMono; decide +kernel

namespace Upper

def payout : ThresholdPayoff := contract

def hedge : TwoFixingHedge (Fin 12) (Fin 11) (Fin 11) where
  cash := (51961 / 50000)
  forward := 0
  first := ![
    0,
    0,
    0,
    0,
    0,
    (-435351 / 250000),
    (50631 / 78125),
    0,
    0,
    0,
    0]
  last := ![
    (12299931 / 1250000),
    (-9566613 / 625000),
    (1366659 / 312500),
    0,
    0,
    0,
    (1366659 / 1250000),
    0,
    0,
    0,
    0]
  delta := ![
    (1366659 / 1250000),
    (1366659 / 1250000),
    (1366659 / 1250000),
    (1366659 / 1250000),
    (1366659 / 1250000),
    (1366659 / 1250000),
    0,
    0,
    0,
    0,
    0,
    0]

def cost : ℚ := (11338609443 / 10865000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : hedge.verify firstStrip lastStrip payout firstGrid.cell lastGrid.cell cost = true := by
  decide +kernel

def certified : TwoFixingHedge.Instance 11 12 (Fin 11) (Fin 11) :=
  ⟨firstGrid, lastGrid, firstStrip, lastStrip, payout, hedge, cost, accepted⟩

theorem reported_gap :
    0 ≤ cost - (11338609443 / 10865000000) ∧ cost - (11338609443 / 10865000000) ≤ (1 / 100000 : ℚ) := by
  decide +kernel

end Upper

namespace Lower

def payout : ThresholdPayoff := contract.scale (-1)

def hedge : TwoFixingHedge (Fin 12) (Fin 11) (Fin 11) where
  cash := (-4516450119999871 / 4346000000000000)
  forward := 0
  first := ![
    0,
    0,
    0,
    0,
    (296326201357 / 1000000000000),
    0,
    0,
    0,
    0,
    (3826095513 / 250000000000),
    (-311630583409 / 1000000000000)]
  last := ![
    0,
    (-1094964392741 / 250000000000),
    (63985988711 / 12500000000),
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    (296326201357 / 1000000000000)]
  delta := ![
    0,
    0,
    0,
    0,
    0,
    0,
    (296326201357 / 1000000000000),
    (296326201357 / 1000000000000),
    (296326201357 / 1000000000000),
    (296326201357 / 1000000000000),
    (296326201357 / 1000000000000),
    0]

def cost : ℚ := (-3986656599454953717451 / 3959666676000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : hedge.verify firstStrip lastStrip payout firstGrid.cell lastGrid.cell cost = true := by
  decide +kernel

def certified : TwoFixingHedge.Instance 11 12 (Fin 11) (Fin 11) :=
  ⟨firstGrid, lastGrid, firstStrip, lastStrip, payout, hedge, cost, accepted⟩

theorem reported_gap :
    0 ≤ cost - (-331822896656111233 / 329576434148500000) ∧ cost - (-331822896656111233 / 329576434148500000) ≤ (1 / 100000 : ℚ) := by
  decide +kernel

end Lower

end Case019

end DufetelleMath.Examples.ArchivedSPXPrimal.SemiStatic.February0939
