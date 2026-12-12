import Examples.ArchivedSPXPrimal.February0939
import Examples.ArchivedSPXAcquisition.Common

/-! Market and cell geometry shared by the twenty put candidates. -/

namespace DufetelleMath.Examples.ArchivedSPXPrimal.Information.Acquisition.February0939

open MathematicalFinance Optimization DufetelleMath.MeasureTheory _root_.MeasureTheory
open DufetelleMath.Examples.ArchivedSPXPrimal.February0939

abbrev first := fixing0
abbrev last := fixing2
abbrev quotedMarket := market first last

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

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem first_put_pieces : ∀ (i : Fin 11) j,
    (firstGrid.cell j).verifyThreshold ((first.puts i).strike / first.forward) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem last_put_pieces : ∀ (i : Fin 11) j,
    (lastGrid.cell j).verifyThreshold ((last.puts i).strike / last.forward) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem payout_pieces : ∀ h, (signed (thresholdContract .autocall first last) h).verifyPieces
    firstGrid.cell lastGrid.cell = true := by decide +kernel

end DufetelleMath.Examples.ArchivedSPXPrimal.Information.Acquisition.February0939
