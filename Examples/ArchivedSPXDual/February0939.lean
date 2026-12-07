import Examples.ArchivedSPXDual.Common
import Examples.ArchivedSPXPrimal.February0939

/-! SPX continuous upper certificates. Regenerate with `scripts/import_v13_spx_duals.py`. -/

namespace DufetelleMath.Examples.ArchivedSPXDual.February0939

open DufetelleMath.MeasureTheory DufetelleMath.MathematicalFinance DufetelleMath.Optimization

open DufetelleMath.Examples.ArchivedSPXPrimal

open DufetelleMath.Examples.ArchivedSPXPrimal.February0939

namespace Fixings01Autocall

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

def contract := thresholdContract .autocall fixing0 fixing1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem first_put_pieces : ∀ (i : Fin 11) j,
    (firstGrid.cell j).verifyThreshold ((fixing0.puts i).strike / fixing0.forward) = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem last_put_pieces : ∀ (i : Fin 11) j,
    (lastGrid.cell j).verifyThreshold ((fixing1.puts i).strike / fixing1.forward) = true :=
  by decide +kernel

namespace High

def payout : Unit → ThresholdPayoff := fun _ => contract

def data := outerMarket fixing0 fixing1 firstGrid.cell lastGrid.cell (fun (_ : Unit) => ()) payout

private abbrev Row := TransportRows Unit Unit (Fin 12) (Fin 13) Quote Empty

private def multipliers : Row → ℚ
  | .inl ((), .inl false) => (51961 / 50000)
  | .inl ((), .inr (.inl (⟨6, _⟩, true))) => (110799 / 156250)
  | .inl ((), .inr (.inr (.inl ⟨5, _⟩))) => (-450957 / 250000)
  | .inl ((), .inr (.inr (.inl ⟨6, _⟩))) => (110799 / 156250)
  | .inl ((), .inr (.inr (.inr ⟨0, _⟩))) => (12315537 / 1250000)
  | .inl ((), .inr (.inr (.inr ⟨1, _⟩))) => (-9578751 / 625000)
  | .inl ((), .inr (.inr (.inr ⟨2, _⟩))) => (1368393 / 312500)
  | .inl ((), .inr (.inr (.inr ⟨6, _⟩))) => (1368393 / 1250000)
  | .inr (.inl ((), .inl (2, false))) => (101169 / 781250)
  | .inr (.inl ((), .inl (2, true))) => (3747 / 31250)
  | .inr (.inl ((), .inl (3, false))) => (3747 / 31250)
  | .inr (.inl ((), .inl (3, true))) => (7494 / 78125)
  | .inr (.inl ((), .inl (4, false))) => (7494 / 78125)
  | .inr (.inl ((), .inl (4, true))) => (11241 / 156250)
  | .inr (.inl ((), .inl (5, false))) => (11241 / 156250)
  | .inr (.inl ((), .inl (5, true))) => (3747 / 78125)
  | .inr (.inl ((), .inl (6, false))) => (3747 / 78125)
  | .inr (.inl ((), .inl (6, true))) => (3747 / 156250)
  | .inr (.inl ((), .inl (7, false))) => (3747 / 156250)
  | .inr (.inl ((), .inr (0, true))) => (1368393 / 1250000)
  | .inr (.inl ((), .inr (1, true))) => (1368393 / 1250000)
  | .inr (.inl ((), .inr (2, true))) => (1368393 / 1250000)
  | .inr (.inl ((), .inr (3, true))) => (1368393 / 1250000)
  | .inr (.inl ((), .inr (4, true))) => (1368393 / 1250000)
  | .inr (.inl ((), .inr (5, true))) => (1368393 / 1250000)
  | .inr (.inl ((), .inr (6, false))) => (51961 / 50000)
  | .inr (.inl ((), .inr (7, false))) => (51961 / 50000)
  | .inr (.inl ((), .inr (8, false))) => (51961 / 50000)
  | .inr (.inl ((), .inr (9, false))) => (51961 / 50000)
  | .inr (.inl ((), .inr (10, false))) => (51961 / 50000)
  | .inr (.inl ((), .inr (11, false))) => (51961 / 50000)
  | _ => 0

def certificate : UpperCertificate Row ℚ where
  multiplier := multipliers
  rowCap i := ((data.linearProblem.rows i).support (multipliers i)).getD 0
  residualBound := 0

def bound : ℚ := (9905782283 / 9506875000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : data.verifyTransportUpper certificate bound = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem payoff_pieces : ∀ h, (payout h).verifyPieces firstGrid.cell lastGrid.cell = true := by
  decide +kernel

theorem witness_gap :
    0 ≤ bound - (DufetelleMath.Examples.ArchivedSPXPrimal.February0939.Fixings01Autocall.highLaw.price DufetelleMath.Examples.ArchivedSPXPrimal.February0939.Fixings01Autocall.contract) ∧ bound - (DufetelleMath.Examples.ArchivedSPXPrimal.February0939.Fixings01Autocall.highLaw.price DufetelleMath.Examples.ArchivedSPXPrimal.February0939.Fixings01Autocall.contract) ≤ (1 / 100000 : ℚ) := by
  rw [DufetelleMath.Examples.ArchivedSPXPrimal.February0939.Fixings01Autocall.high_price]
  decide +kernel

theorem price_bound {Ω : Type*} [MeasurableSpace Ω] (law : FixingLaw fixing0 fixing1 Ω) :
    law.price contract ≤ (bound : ℝ) := by
  have hbound := outerMarket_bounds_laws fixing0 fixing1 firstGrid lastGrid
    (fun (_ : Unit) => ()) payout (fun _ => ()) (fun _ => law) (fun _ => FixingLaw.SameMarginals.refl law)
    first_put_pieces last_put_pieces payoff_pieces accepted
  simpa [payout] using hbound

end High

namespace Low

def payout : Unit → ThresholdPayoff := fun _ => contract.scale (-1)

def data := outerMarket fixing0 fixing1 firstGrid.cell lastGrid.cell (fun (_ : Unit) => ()) payout

private abbrev Row := TransportRows Unit Unit (Fin 12) (Fin 13) Quote Empty

private def multipliers : Row → ℚ
  | .inl ((), .inl false) => (-51961 / 50000)
  | .inl ((), .inr (.inl (⟨5, _⟩, false))) => (455713492119 / 250000000000)
  | .inl ((), .inr (.inr (.inl ⟨4, _⟩))) => (455713492119 / 250000000000)
  | .inl ((), .inr (.inr (.inl ⟨5, _⟩))) => (-455713492119 / 250000000000)
  | .inl ((), .inr (.inr (.inr ⟨1, _⟩))) => (-6759032090909 / 1000000000000)
  | .inl ((), .inr (.inr (.inr ⟨2, _⟩))) => (1559138690909 / 200000000000)
  | .inr (.inl ((), .inl (0, false))) => (33723 / 31250)
  | .inr (.inl ((), .inl (0, true))) => (38696290909 / 200000000000)
  | .inr (.inl ((), .inl (1, false))) => (38696290909 / 200000000000)
  | .inr (.inl ((), .inl (1, true))) => (11241 / 62500)
  | .inr (.inl ((), .inr (0, false))) => (-33723 / 31250)
  | .inr (.inl ((), .inr (1, false))) => (-33723 / 31250)
  | .inr (.inl ((), .inr (2, false))) => (-33723 / 31250)
  | .inr (.inl ((), .inr (3, false))) => (-33723 / 31250)
  | .inr (.inl ((), .inr (4, false))) => (-33723 / 31250)
  | .inr (.inl ((), .inr (5, false))) => (-33723 / 31250)
  | .inr (.inl ((), .inr (6, false))) => (-51961 / 50000)
  | .inr (.inl ((), .inr (7, false))) => (-51961 / 50000)
  | .inr (.inl ((), .inr (8, false))) => (-51961 / 50000)
  | .inr (.inl ((), .inr (9, false))) => (-51961 / 50000)
  | .inr (.inl ((), .inr (10, false))) => (-51961 / 50000)
  | .inr (.inl ((), .inr (11, false))) => (-51961 / 50000)
  | _ => 0

def certificate : UpperCertificate Row ℚ where
  multiplier := multipliers
  rowCap i := ((data.linearProblem.rows i).support (multipliers i)).getD 0
  residualBound := (1 / 2200000000000)

def bound : ℚ := (-584302186375597177 / 573319524121093750)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : data.verifyTransportUpper certificate bound = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem payoff_pieces : ∀ h, (payout h).verifyPieces firstGrid.cell lastGrid.cell = true := by
  decide +kernel

theorem witness_gap :
    0 ≤ bound - (-DufetelleMath.Examples.ArchivedSPXPrimal.February0939.Fixings01Autocall.lowLaw.price DufetelleMath.Examples.ArchivedSPXPrimal.February0939.Fixings01Autocall.contract) ∧ bound - (-DufetelleMath.Examples.ArchivedSPXPrimal.February0939.Fixings01Autocall.lowLaw.price DufetelleMath.Examples.ArchivedSPXPrimal.February0939.Fixings01Autocall.contract) ≤ (1 / 100000 : ℚ) := by
  rw [DufetelleMath.Examples.ArchivedSPXPrimal.February0939.Fixings01Autocall.low_price]
  decide +kernel

theorem price_bound {Ω : Type*} [MeasurableSpace Ω] (law : FixingLaw fixing0 fixing1 Ω) :
    -law.price contract ≤ (bound : ℝ) := by
  have hbound := outerMarket_bounds_laws fixing0 fixing1 firstGrid lastGrid
    (fun (_ : Unit) => ()) payout (fun _ => ()) (fun _ => law) (fun _ => FixingLaw.SameMarginals.refl law)
    first_put_pieces last_put_pieces payoff_pieces accepted
  simpa [payout] using hbound

end Low

namespace Dependence

def payout : Bool → ThresholdPayoff := fun h => if h then contract.scale (-1) else contract

def data := outerMarket fixing0 fixing1 firstGrid.cell lastGrid.cell (fun (_ : Bool) => ()) payout

private abbrev Row := TransportRows Unit Bool (Fin 12) (Fin 13) Quote Empty

private def multipliers : Row → ℚ
  | .inl ((), .inr (.inl (⟨5, _⟩, false))) => (30018750263 / 1000000000000)
  | .inl ((), .inr (.inr (.inl ⟨4, _⟩))) => (30018750263 / 1000000000000)
  | .inl ((), .inr (.inr (.inl ⟨5, _⟩))) => (-1796489713899 / 1000000000000)
  | .inl ((), .inr (.inr (.inr ⟨0, _⟩))) => (456131 / 625000)
  | .inl ((), .inr (.inr (.inr ⟨1, _⟩))) => (-456131 / 312500)
  | .inl ((), .inr (.inr (.inr ⟨2, _⟩))) => (456131 / 625000)
  | .inl ((), .inr (.inr (.inr ⟨5, _⟩))) => (441617740909 / 250000000000)
  | .inr (.inl (false, .inl (0, false))) => (2078401 / 1250000)
  | .inr (.inl (false, .inl (0, true))) => (51961 / 50000)
  | .inr (.inl (false, .inl (1, false))) => (51961 / 50000)
  | .inr (.inl (false, .inl (1, true))) => (51961 / 50000)
  | .inr (.inl (false, .inl (2, false))) => (7559273 / 6250000)
  | .inr (.inl (false, .inl (2, true))) => (298501290909 / 250000000000)
  | .inr (.inl (false, .inl (3, false))) => (298501290909 / 250000000000)
  | .inr (.inl (false, .inl (3, true))) => (1155308872727 / 1000000000000)
  | .inr (.inl (false, .inl (4, false))) => (1155308872727 / 1000000000000)
  | .inr (.inl (false, .inl (4, true))) => (558306290909 / 500000000000)
  | .inr (.inl (false, .inl (5, false))) => (558306290909 / 500000000000)
  | .inr (.inl (false, .inl (5, true))) => (1077916290909 / 1000000000000)
  | .inr (.inl (false, .inl (6, false))) => (1077916290909 / 1000000000000)
  | .inr (.inl (false, .inl (6, true))) => (51961 / 50000)
  | .inr (.inl (false, .inl (7, false))) => (51961 / 50000)
  | .inr (.inl (false, .inl (7, true))) => (51961 / 50000)
  | .inr (.inl (false, .inl (8, false))) => (51961 / 50000)
  | .inr (.inl (false, .inl (8, true))) => (51961 / 50000)
  | .inr (.inl (false, .inl (9, false))) => (51961 / 50000)
  | .inr (.inl (false, .inl (9, true))) => (51961 / 50000)
  | .inr (.inl (false, .inl (10, false))) => (51961 / 50000)
  | .inr (.inl (false, .inl (10, true))) => (51961 / 50000)
  | .inr (.inl (false, .inl (11, false))) => (51961 / 50000)
  | .inr (.inl (false, .inl (11, true))) => (51961 / 50000)
  | .inr (.inl (false, .inl (12, false))) => (51961 / 50000)
  | .inr (.inl (false, .inr (0, false))) => (-2078401 / 1250000)
  | .inr (.inl (false, .inr (0, true))) => (441617740909 / 250000000000)
  | .inr (.inl (false, .inr (1, false))) => (-2078401 / 1250000)
  | .inr (.inl (false, .inr (1, true))) => (441617740909 / 250000000000)
  | .inr (.inl (false, .inr (2, false))) => (-2078401 / 1250000)
  | .inr (.inl (false, .inr (2, true))) => (441617740909 / 250000000000)
  | .inr (.inl (false, .inr (3, false))) => (-2078401 / 1250000)
  | .inr (.inl (false, .inr (3, true))) => (441617740909 / 250000000000)
  | .inr (.inl (false, .inr (4, false))) => (-2078401 / 1250000)
  | .inr (.inl (false, .inr (4, true))) => (441617740909 / 250000000000)
  | .inr (.inl (false, .inr (5, false))) => (-2078401 / 1250000)
  | .inr (.inl (false, .inr (5, true))) => (441617740909 / 250000000000)
  | .inr (.inl (true, .inl (0, false))) => (9979 / 250000)
  | .inr (.inl (true, .inl (0, true))) => (-169147709091 / 200000000000)
  | .inr (.inl (true, .inl (1, false))) => (-169147709091 / 200000000000)
  | .inr (.inl (true, .inl (1, true))) => (-214841 / 250000)
  | .inr (.inl (true, .inl (2, false))) => (-6435173 / 6250000)
  | .inr (.inl (true, .inl (2, true))) => (-1279041 / 1250000)
  | .inr (.inl (true, .inl (3, false))) => (-1279041 / 1250000)
  | .inr (.inl (true, .inl (3, true))) => (-51961 / 50000)
  | .inr (.inl (true, .inl (4, false))) => (-51961 / 50000)
  | .inr (.inl (true, .inl (4, true))) => (-51961 / 50000)
  | .inr (.inl (true, .inl (5, false))) => (-51961 / 50000)
  | .inr (.inl (true, .inl (5, true))) => (-51961 / 50000)
  | .inr (.inl (true, .inl (6, false))) => (-51961 / 50000)
  | .inr (.inl (true, .inl (6, true))) => (-51961 / 50000)
  | .inr (.inl (true, .inl (7, false))) => (-51961 / 50000)
  | .inr (.inl (true, .inl (7, true))) => (-51961 / 50000)
  | .inr (.inl (true, .inl (8, false))) => (-51961 / 50000)
  | .inr (.inl (true, .inl (8, true))) => (-51961 / 50000)
  | .inr (.inl (true, .inl (9, false))) => (-51961 / 50000)
  | .inr (.inl (true, .inl (9, true))) => (-51961 / 50000)
  | .inr (.inl (true, .inl (10, false))) => (-51961 / 50000)
  | .inr (.inl (true, .inl (10, true))) => (-51961 / 50000)
  | .inr (.inl (true, .inl (11, false))) => (-51961 / 50000)
  | .inr (.inl (true, .inl (11, true))) => (-51961 / 50000)
  | .inr (.inl (true, .inl (12, false))) => (-51961 / 50000)
  | .inr (.inl (true, .inr (0, false))) => (-9979 / 250000)
  | .inr (.inl (true, .inr (1, false))) => (-9979 / 250000)
  | .inr (.inl (true, .inr (2, false))) => (-9979 / 250000)
  | .inr (.inl (true, .inr (3, false))) => (-9979 / 250000)
  | .inr (.inl (true, .inr (4, false))) => (-9979 / 250000)
  | .inr (.inl (true, .inr (5, false))) => (-9979 / 250000)
  | _ => 0

def certificate : UpperCertificate Row ℚ where
  multiplier := multipliers
  rowCap i := ((data.linearProblem.rows i).support (multipliers i)).getD 0
  residualBound := (77801 / 114032750000000000)

def bound : ℚ := (18864017132650437023 / 1486758994500000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : data.verifyTransportUpper certificate bound = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem payoff_pieces : ∀ h, (payout h).verifyPieces firstGrid.cell lastGrid.cell = true := by
  decide +kernel

theorem witness_gap :
    0 ≤ bound - (DufetelleMath.Examples.ArchivedSPXPrimal.February0939.Fixings01Autocall.pairLeft.price DufetelleMath.Examples.ArchivedSPXPrimal.February0939.Fixings01Autocall.contract - DufetelleMath.Examples.ArchivedSPXPrimal.February0939.Fixings01Autocall.pairRight.price DufetelleMath.Examples.ArchivedSPXPrimal.February0939.Fixings01Autocall.contract) ∧ bound - (DufetelleMath.Examples.ArchivedSPXPrimal.February0939.Fixings01Autocall.pairLeft.price DufetelleMath.Examples.ArchivedSPXPrimal.February0939.Fixings01Autocall.contract - DufetelleMath.Examples.ArchivedSPXPrimal.February0939.Fixings01Autocall.pairRight.price DufetelleMath.Examples.ArchivedSPXPrimal.February0939.Fixings01Autocall.contract) ≤ (1 / 100000 : ℚ) := by
  rw [DufetelleMath.Examples.ArchivedSPXPrimal.February0939.Fixings01Autocall.price_gap]
  decide +kernel

theorem price_bound {Ω : Type*} [MeasurableSpace Ω] (left right : FixingLaw fixing0 fixing1 Ω)
    (hcommon : left.SameMarginals right) :
    left.price contract - right.price contract ≤ (bound : ℝ) := by
  let laws := fun h : Bool => if h then right else left
  have h (h : Bool) : (laws h).SameMarginals (laws false) := by
    cases h
    · exact FixingLaw.SameMarginals.refl left
    · exact hcommon.symm
  have hbound := outerMarket_bounds_laws fixing0 fixing1 firstGrid lastGrid
    (fun (_ : Bool) => ()) payout (fun _ => false) laws h
    first_put_pieces last_put_pieces payoff_pieces accepted
  simpa [laws, payout, Fintype.sum_bool, sub_eq_add_neg, add_comm] using hbound

end Dependence

end Fixings01Autocall

namespace Fixings01Memory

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

def contract := thresholdContract .memory fixing0 fixing1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem first_put_pieces : ∀ (i : Fin 11) j,
    (firstGrid.cell j).verifyThreshold ((fixing0.puts i).strike / fixing0.forward) = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem last_put_pieces : ∀ (i : Fin 11) j,
    (lastGrid.cell j).verifyThreshold ((fixing1.puts i).strike / fixing1.forward) = true :=
  by decide +kernel

namespace High

def payout : Unit → ThresholdPayoff := fun _ => contract

def data := outerMarket fixing0 fixing1 firstGrid.cell lastGrid.cell (fun (_ : Unit) => ()) payout

private abbrev Row := TransportRows Unit Unit (Fin 13) (Fin 14) Quote Empty

private def multipliers : Row → ℚ
  | .inl ((), .inl false) => (411691 / 400000)
  | .inl ((), .inr (.inl (⟨3, _⟩, false))) => (6318740149 / 500000000000)
  | .inl ((), .inr (.inl (⟨4, _⟩, false))) => (7932928731 / 12500000000)
  | .inl ((), .inr (.inl (⟨5, _⟩, true))) => (7932928731 / 62500000000)
  | .inl ((), .inr (.inl (⟨7, _⟩, true))) => (43066500323 / 50000000000)
  | .inl ((), .inr (.inr (.inl ⟨2, _⟩))) => (6318740149 / 500000000000)
  | .inl ((), .inr (.inr (.inl ⟨3, _⟩))) => (-30462446327 / 40000000000)
  | .inl ((), .inr (.inr (.inl ⟨4, _⟩))) => (7932928731 / 62500000000)
  | .inl ((), .inr (.inr (.inl ⟨5, _⟩))) => (-679002992119 / 500000000000)
  | .inl ((), .inr (.inr (.inl ⟨6, _⟩))) => (43066500323 / 50000000000)
  | .inl ((), .inr (.inr (.inr ⟨0, _⟩))) => (1368393 / 625000)
  | .inl ((), .inr (.inr (.inr ⟨1, _⟩))) => (-3760546688889 / 1000000000000)
  | .inl ((), .inr (.inr (.inr ⟨2, _⟩))) => (2784933161111 / 1000000000000)
  | .inl ((), .inr (.inr (.inr ⟨3, _⟩))) => (-4105179 / 2000000)
  | .inl ((), .inr (.inr (.inr ⟨4, _⟩))) => (1368393 / 4000000)
  | .inl ((), .inr (.inr (.inr ⟨6, _⟩))) => (248337988889 / 500000000000)
  | .inr (.inl ((), .inl (2, false))) => (11241 / 390625)
  | .inr (.inl ((), .inl (2, true))) => (24424888889 / 1000000000000)
  | .inr (.inl ((), .inl (3, false))) => (24424888889 / 1000000000000)
  | .inr (.inl ((), .inl (3, true))) => (13544711111 / 1000000000000)
  | .inr (.inl ((), .inl (4, false))) => (13544711111 / 1000000000000)
  | .inr (.inl ((), .inl (4, true))) => (4840568889 / 1000000000000)
  | .inr (.inl ((), .inl (5, false))) => (34816568889 / 1000000000000)
  | .inr (.inl ((), .inl (5, true))) => (40134533333 / 1000000000000)
  | .inr (.inl ((), .inl (6, false))) => (32640533333 / 1000000000000)
  | .inr (.inl ((), .inl (6, true))) => (5440088889 / 250000000000)
  | .inr (.inl ((), .inl (7, false))) => (5440088889 / 250000000000)
  | .inr (.inl ((), .inl (7, true))) => (5440088889 / 500000000000)
  | .inr (.inl ((), .inl (8, false))) => (5440088889 / 500000000000)
  | .inr (.inl ((), .inr (0, true))) => (27966819899 / 25000000000)
  | .inr (.inl ((), .inr (1, true))) => (27966819899 / 25000000000)
  | .inr (.inl ((), .inr (2, true))) => (27966819899 / 25000000000)
  | .inr (.inl ((), .inr (3, true))) => (27966819899 / 25000000000)
  | .inr (.inl ((), .inr (4, false))) => (1139091 / 2000000)
  | .inr (.inl ((), .inr (4, true))) => (248337988889 / 500000000000)
  | .inr (.inl ((), .inr (5, false))) => (1139091 / 2000000)
  | .inr (.inl ((), .inr (5, true))) => (248337988889 / 500000000000)
  | .inr (.inl ((), .inr (6, false))) => (1139091 / 2000000)
  | .inr (.inl ((), .inr (6, true))) => (248337988889 / 500000000000)
  | .inr (.inl ((), .inr (7, false))) => (411691 / 400000)
  | .inr (.inl ((), .inr (8, false))) => (411691 / 400000)
  | .inr (.inl ((), .inr (9, false))) => (411691 / 400000)
  | .inr (.inl ((), .inr (10, false))) => (411691 / 400000)
  | .inr (.inl ((), .inr (11, false))) => (411691 / 400000)
  | .inr (.inl ((), .inr (12, false))) => (411691 / 400000)
  | _ => 0

def certificate : UpperCertificate Row ℚ where
  multiplier := multipliers
  rowCap i := ((data.linearProblem.rows i).support (multipliers i)).getD 0
  residualBound := (1 / 1000000000000)

def bound : ℚ := (1425210905601311071107 / 1387641728200000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : data.verifyTransportUpper certificate bound = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem payoff_pieces : ∀ h, (payout h).verifyPieces firstGrid.cell lastGrid.cell = true := by
  decide +kernel

theorem witness_gap :
    0 ≤ bound - (DufetelleMath.Examples.ArchivedSPXPrimal.February0939.Fixings01Memory.highLaw.price DufetelleMath.Examples.ArchivedSPXPrimal.February0939.Fixings01Memory.contract) ∧ bound - (DufetelleMath.Examples.ArchivedSPXPrimal.February0939.Fixings01Memory.highLaw.price DufetelleMath.Examples.ArchivedSPXPrimal.February0939.Fixings01Memory.contract) ≤ (1 / 100000 : ℚ) := by
  rw [DufetelleMath.Examples.ArchivedSPXPrimal.February0939.Fixings01Memory.high_price]
  decide +kernel

theorem price_bound {Ω : Type*} [MeasurableSpace Ω] (law : FixingLaw fixing0 fixing1 Ω) :
    law.price contract ≤ (bound : ℝ) := by
  have hbound := outerMarket_bounds_laws fixing0 fixing1 firstGrid lastGrid
    (fun (_ : Unit) => ()) payout (fun _ => ()) (fun _ => law) (fun _ => FixingLaw.SameMarginals.refl law)
    first_put_pieces last_put_pieces payoff_pieces accepted
  simpa [payout] using hbound

end High

namespace Low

def payout : Unit → ThresholdPayoff := fun _ => contract.scale (-1)

def data := outerMarket fixing0 fixing1 firstGrid.cell lastGrid.cell (fun (_ : Unit) => ()) payout

private abbrev Row := TransportRows Unit Unit (Fin 13) (Fin 14) Quote Empty

private def multipliers : Row → ℚ
  | .inl ((), .inl false) => (-411691 / 400000)
  | .inl ((), .inr (.inl (⟨5, _⟩, true))) => (136899 / 100000)
  | .inl ((), .inr (.inl (⟨6, _⟩, false))) => (51596061223 / 125000000000)
  | .inl ((), .inr (.inl (⟨11, _⟩, false))) => (449591269 / 125000000000)
  | .inl ((), .inr (.inr (.inl ⟨3, _⟩))) => (-136899 / 100000)
  | .inl ((), .inr (.inr (.inl ⟨4, _⟩))) => (222719811223 / 125000000000)
  | .inl ((), .inr (.inr (.inl ⟨5, _⟩))) => (-222713906451 / 1000000000000)
  | .inl ((), .inr (.inr (.inl ⟨9, _⟩))) => (449591269 / 125000000000)
  | .inl ((), .inr (.inr (.inl ⟨10, _⟩))) => (-38730262697 / 200000000000)
  | .inl ((), .inr (.inr (.inr ⟨1, _⟩))) => (-1478970212121 / 500000000000)
  | .inl ((), .inr (.inr (.inr ⟨2, _⟩))) => (760909440909 / 200000000000)
  | .inl ((), .inr (.inr (.inr ⟨10, _⟩))) => (190054583333 / 1000000000000)
  | .inr (.inl ((), .inl (0, false))) => (128647 / 125000)
  | .inr (.inl ((), .inl (0, true))) => (28704290909 / 200000000000)
  | .inr (.inl ((), .inl (1, false))) => (28704290909 / 200000000000)
  | .inr (.inl ((), .inl (1, true))) => (16237 / 125000)
  | .inr (.inl ((), .inl (2, false))) => (39135333333 / 1000000000000)
  | .inr (.inl ((), .inl (2, true))) => (3747 / 100000)
  | .inr (.inl ((), .inl (3, false))) => (3747 / 100000)
  | .inr (.inl ((), .inl (3, true))) => (33306666667 / 1000000000000)
  | .inr (.inl ((), .inl (4, false))) => (33306666667 / 1000000000000)
  | .inr (.inl ((), .inl (4, true))) => (3747 / 125000)
  | .inr (.inl ((), .inl (5, false))) => (3747 / 125000)
  | .inr (.inl ((), .inl (5, true))) => (29143333333 / 1000000000000)
  | .inr (.inl ((), .inl (6, false))) => (29143333333 / 1000000000000)
  | .inr (.inl ((), .inl (6, true))) => (1249 / 50000)
  | .inr (.inl ((), .inl (7, false))) => (1249 / 50000)
  | .inr (.inl ((), .inl (7, true))) => (20816666667 / 1000000000000)
  | .inr (.inl ((), .inl (8, false))) => (20816666667 / 1000000000000)
  | .inr (.inl ((), .inl (8, true))) => (16653333333 / 1000000000000)
  | .inr (.inl ((), .inl (9, false))) => (16653333333 / 1000000000000)
  | .inr (.inl ((), .inl (9, true))) => (1249 / 100000)
  | .inr (.inl ((), .inl (10, false))) => (1249 / 100000)
  | .inr (.inl ((), .inl (10, true))) => (8326666667 / 1000000000000)
  | .inr (.inl ((), .inl (11, false))) => (8326666667 / 1000000000000)
  | .inr (.inl ((), .inl (11, true))) => (4163333333 / 1000000000000)
  | .inr (.inl ((), .inl (12, false))) => (4163333333 / 1000000000000)
  | .inr (.inl ((), .inr (0, false))) => (-128647 / 125000)
  | .inr (.inl ((), .inr (1, false))) => (-128647 / 125000)
  | .inr (.inl ((), .inr (2, false))) => (-128647 / 125000)
  | .inr (.inl ((), .inr (3, false))) => (-128647 / 125000)
  | .inr (.inl ((), .inr (4, false))) => (-128647 / 125000)
  | .inr (.inl ((), .inr (5, false))) => (-2118307 / 2000000)
  | .inr (.inl ((), .inr (6, false))) => (-2118307 / 2000000)
  | .inr (.inl ((), .inr (7, false))) => (-1233230833333 / 1000000000000)
  | .inr (.inl ((), .inr (7, true))) => (190054583333 / 1000000000000)
  | .inr (.inl ((), .inr (8, false))) => (-1233230833333 / 1000000000000)
  | .inr (.inl ((), .inr (8, true))) => (190054583333 / 1000000000000)
  | .inr (.inl ((), .inr (9, false))) => (-1233230833333 / 1000000000000)
  | .inr (.inl ((), .inr (9, true))) => (190054583333 / 1000000000000)
  | .inr (.inl ((), .inr (10, false))) => (-1233230833333 / 1000000000000)
  | .inr (.inl ((), .inr (10, true))) => (190054583333 / 1000000000000)
  | .inr (.inl ((), .inr (11, false))) => (-1233230833333 / 1000000000000)
  | .inr (.inl ((), .inr (11, true))) => (190054583333 / 1000000000000)
  | .inr (.inl ((), .inr (12, false))) => (-411691 / 400000)
  | _ => 0

def certificate : UpperCertificate Row ℚ where
  multiplier := multipliers
  rowCap i := ((data.linearProblem.rows i).support (multipliers i)).getD 0
  residualBound := (1 / 2200000000000)

def bound : ℚ := (-14414219941834627434491 / 14310055322062500000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : data.verifyTransportUpper certificate bound = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem payoff_pieces : ∀ h, (payout h).verifyPieces firstGrid.cell lastGrid.cell = true := by
  decide +kernel

theorem witness_gap :
    0 ≤ bound - (-DufetelleMath.Examples.ArchivedSPXPrimal.February0939.Fixings01Memory.lowLaw.price DufetelleMath.Examples.ArchivedSPXPrimal.February0939.Fixings01Memory.contract) ∧ bound - (-DufetelleMath.Examples.ArchivedSPXPrimal.February0939.Fixings01Memory.lowLaw.price DufetelleMath.Examples.ArchivedSPXPrimal.February0939.Fixings01Memory.contract) ≤ (1 / 100000 : ℚ) := by
  rw [DufetelleMath.Examples.ArchivedSPXPrimal.February0939.Fixings01Memory.low_price]
  decide +kernel

theorem price_bound {Ω : Type*} [MeasurableSpace Ω] (law : FixingLaw fixing0 fixing1 Ω) :
    -law.price contract ≤ (bound : ℝ) := by
  have hbound := outerMarket_bounds_laws fixing0 fixing1 firstGrid lastGrid
    (fun (_ : Unit) => ()) payout (fun _ => ()) (fun _ => law) (fun _ => FixingLaw.SameMarginals.refl law)
    first_put_pieces last_put_pieces payoff_pieces accepted
  simpa [payout] using hbound

end Low

namespace Dependence

def payout : Bool → ThresholdPayoff := fun h => if h then contract.scale (-1) else contract

def data := outerMarket fixing0 fixing1 firstGrid.cell lastGrid.cell (fun (_ : Bool) => ()) payout

private abbrev Row := TransportRows Unit Bool (Fin 13) (Fin 14) Quote Empty

private def multipliers : Row → ℚ
  | .inl ((), .inr (.inl (⟨4, _⟩, false))) => (293609886819 / 1000000000000)
  | .inl ((), .inr (.inl (⟨5, _⟩, true))) => (14680494341 / 250000000000)
  | .inl ((), .inr (.inl (⟨6, _⟩, false))) => (21651530613 / 1000000000000)
  | .inl ((), .inr (.inl (⟨11, _⟩, false))) => (154346819 / 500000000000)
  | .inl ((), .inr (.inr (.inl ⟨3, _⟩))) => (-352331864183 / 1000000000000)
  | .inl ((), .inr (.inr (.inl ⟨4, _⟩))) => (80373507977 / 1000000000000)
  | .inl ((), .inr (.inr (.inl ⟨5, _⟩))) => (-323937136763 / 250000000000)
  | .inl ((), .inr (.inr (.inl ⟨9, _⟩))) => (154346819 / 500000000000)
  | .inl ((), .inr (.inr (.inl ⟨10, _⟩))) => (-16620354017 / 1000000000000)
  | .inl ((), .inr (.inr (.inr ⟨0, _⟩))) => (1368393 / 2500000)
  | .inl ((), .inr (.inr (.inr ⟨1, _⟩))) => (-328043020797 / 500000000000)
  | .inl ((), .inr (.inr (.inr ⟨2, _⟩))) => (52331298599 / 125000000000)
  | .inl ((), .inr (.inr (.inr ⟨3, _⟩))) => (-97869962273 / 250000000000)
  | .inl ((), .inr (.inr (.inr ⟨4, _⟩))) => (13049328303 / 200000000000)
  | .inl ((), .inr (.inr (.inr ⟨5, _⟩))) => (396004640909 / 250000000000)
  | .inl ((), .inr (.inr (.inr ⟨10, _⟩))) => (16311660379 / 1000000000000)
  | .inr (.inl (false, .inl (0, false))) => (14968531 / 10000000)
  | .inr (.inl (false, .inl (0, true))) => (411691 / 400000)
  | .inr (.inl (false, .inl (1, false))) => (411691 / 400000)
  | .inr (.inl (false, .inl (1, true))) => (411691 / 400000)
  | .inr (.inl (false, .inl (2, false))) => (561028527391 / 500000000000)
  | .inr (.inl (false, .inl (2, true))) => (555446456719 / 500000000000)
  | .inr (.inl (false, .inl (3, false))) => (555446456719 / 500000000000)
  | .inr (.inl (false, .inl (3, true))) => (1082982560079 / 1000000000000)
  | .inr (.inl (false, .inl (4, false))) => (1082982560079 / 1000000000000)
  | .inr (.inl (false, .inl (4, true))) => (1060654277391 / 1000000000000)
  | .inr (.inl (false, .inl (5, false))) => (55278319 / 50000000)
  | .inr (.inl (false, .inl (5, true))) => (549313240909 / 500000000000)
  | .inr (.inl (false, .inl (6, false))) => (549313240909 / 500000000000)
  | .inr (.inl (false, .inl (6, true))) => (1063926990909 / 1000000000000)
  | .inr (.inl (false, .inl (7, false))) => (1063926990909 / 1000000000000)
  | .inr (.inl (false, .inl (7, true))) => (411691 / 400000)
  | .inr (.inl (false, .inl (8, false))) => (411691 / 400000)
  | .inr (.inl (false, .inl (8, true))) => (411691 / 400000)
  | .inr (.inl (false, .inl (9, false))) => (411691 / 400000)
  | .inr (.inl (false, .inl (9, true))) => (411691 / 400000)
  | .inr (.inl (false, .inl (10, false))) => (411691 / 400000)
  | .inr (.inl (false, .inl (10, true))) => (411691 / 400000)
  | .inr (.inl (false, .inl (11, false))) => (411691 / 400000)
  | .inr (.inl (false, .inl (11, true))) => (411691 / 400000)
  | .inr (.inl (false, .inl (12, false))) => (411691 / 400000)
  | .inr (.inl (false, .inl (12, true))) => (411691 / 400000)
  | .inr (.inl (false, .inl (13, false))) => (411691 / 400000)
  | .inr (.inl (false, .inr (0, false))) => (-14968531 / 10000000)
  | .inr (.inl (false, .inr (0, true))) => (396004640909 / 250000000000)
  | .inr (.inl (false, .inr (1, false))) => (-14968531 / 10000000)
  | .inr (.inl (false, .inr (1, true))) => (396004640909 / 250000000000)
  | .inr (.inl (false, .inr (2, false))) => (-14968531 / 10000000)
  | .inr (.inl (false, .inr (2, true))) => (396004640909 / 250000000000)
  | .inr (.inl (false, .inr (3, false))) => (-14968531 / 10000000)
  | .inr (.inl (false, .inr (3, true))) => (396004640909 / 250000000000)
  | .inr (.inl (false, .inr (4, false))) => (-1198129547821 / 1000000000000)
  | .inr (.inl (false, .inr (4, true))) => (637048508219 / 500000000000)
  | .inr (.inl (false, .inr (5, false))) => (-1198129547821 / 1000000000000)
  | .inr (.inl (false, .inr (5, true))) => (637048508219 / 500000000000)
  | .inr (.inl (false, .inr (6, false))) => (-1198129547821 / 1000000000000)
  | .inr (.inl (false, .inr (6, true))) => (637048508219 / 500000000000)
  | .inr (.inl (true, .inl (0, false))) => (17457328417 / 1000000000000)
  | .inr (.inl (true, .inl (0, true))) => (-868197217037 / 1000000000000)
  | .inr (.inl (true, .inl (1, false))) => (-868197217037 / 1000000000000)
  | .inr (.inl (true, .inl (1, true))) => (-881822671583 / 1000000000000)
  | .inr (.inl (true, .inl (2, false))) => (-194930445273 / 200000000000)
  | .inr (.inl (true, .inl (2, true))) => (-194514344277 / 200000000000)
  | .inr (.inl (true, .inl (3, false))) => (-194514344277 / 200000000000)
  | .inr (.inl (true, .inl (3, true))) => (-981742671583 / 1000000000000)
  | .inr (.inl (true, .inl (4, false))) => (-981742671583 / 1000000000000)
  | .inr (.inl (true, .inl (4, true))) => (-981742671583 / 1000000000000)
  | .inr (.inl (true, .inl (5, false))) => (-64165923387 / 62500000000)
  | .inr (.inl (true, .inl (5, true))) => (-513363119399 / 500000000000)
  | .inr (.inl (true, .inl (6, false))) => (-513363119399 / 500000000000)
  | .inr (.inl (true, .inl (6, true))) => (-513541780913 / 500000000000)
  | .inr (.inl (true, .inl (7, false))) => (-513541780913 / 500000000000)
  | .inr (.inl (true, .inl (7, true))) => (-205488176971 / 200000000000)
  | .inr (.inl (true, .inl (8, false))) => (-205488176971 / 200000000000)
  | .inr (.inl (true, .inl (8, true))) => (-256949551971 / 250000000000)
  | .inr (.inl (true, .inl (9, false))) => (-256949551971 / 250000000000)
  | .inr (.inl (true, .inl (9, true))) => (-1028155530913 / 1000000000000)
  | .inr (.inl (true, .inl (10, false))) => (-1028155530913 / 1000000000000)
  | .inr (.inl (true, .inl (10, true))) => (-514256426971 / 500000000000)
  | .inr (.inl (true, .inl (11, false))) => (-514256426971 / 500000000000)
  | .inr (.inl (true, .inl (11, true))) => (-1028870176971 / 1000000000000)
  | .inr (.inl (true, .inl (12, false))) => (-1028870176971 / 1000000000000)
  | .inr (.inl (true, .inl (12, true))) => (-411691 / 400000)
  | .inr (.inl (true, .inl (13, false))) => (-411691 / 400000)
  | .inr (.inl (true, .inr (0, false))) => (-17457328417 / 1000000000000)
  | .inr (.inl (true, .inr (1, false))) => (-17457328417 / 1000000000000)
  | .inr (.inl (true, .inr (2, false))) => (-17457328417 / 1000000000000)
  | .inr (.inl (true, .inr (3, false))) => (-17457328417 / 1000000000000)
  | .inr (.inl (true, .inr (4, false))) => (-47434828417 / 1000000000000)
  | .inr (.inl (true, .inr (4, true))) => (16311660379 / 1000000000000)
  | .inr (.inl (true, .inr (5, false))) => (-47434828417 / 1000000000000)
  | .inr (.inl (true, .inr (5, true))) => (16311660379 / 1000000000000)
  | .inr (.inl (true, .inr (6, false))) => (-47434828417 / 1000000000000)
  | .inr (.inl (true, .inr (6, true))) => (16311660379 / 1000000000000)
  | .inr (.inl (true, .inr (7, false))) => (-17508828417 / 1000000000000)
  | .inr (.inl (true, .inr (7, true))) => (16311660379 / 1000000000000)
  | .inr (.inl (true, .inr (8, false))) => (-17508828417 / 1000000000000)
  | .inr (.inl (true, .inr (8, true))) => (16311660379 / 1000000000000)
  | .inr (.inl (true, .inr (9, false))) => (-17508828417 / 1000000000000)
  | .inr (.inl (true, .inr (9, true))) => (16311660379 / 1000000000000)
  | .inr (.inl (true, .inr (10, false))) => (-17508828417 / 1000000000000)
  | .inr (.inl (true, .inr (10, true))) => (16311660379 / 1000000000000)
  | .inr (.inl (true, .inr (11, false))) => (-17508828417 / 1000000000000)
  | .inr (.inl (true, .inr (11, true))) => (16311660379 / 1000000000000)
  | _ => 0

def certificate : UpperCertificate Row ℚ where
  multiplier := multipliers
  rowCap i := ((data.linearProblem.rows i).support (multipliers i)).getD 0
  residualBound := (757 / 869200000000000)

def bound : ℚ := (11819507669742859259 / 991172663000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : data.verifyTransportUpper certificate bound = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem payoff_pieces : ∀ h, (payout h).verifyPieces firstGrid.cell lastGrid.cell = true := by
  decide +kernel

theorem witness_gap :
    0 ≤ bound - (DufetelleMath.Examples.ArchivedSPXPrimal.February0939.Fixings01Memory.pairLeft.price DufetelleMath.Examples.ArchivedSPXPrimal.February0939.Fixings01Memory.contract - DufetelleMath.Examples.ArchivedSPXPrimal.February0939.Fixings01Memory.pairRight.price DufetelleMath.Examples.ArchivedSPXPrimal.February0939.Fixings01Memory.contract) ∧ bound - (DufetelleMath.Examples.ArchivedSPXPrimal.February0939.Fixings01Memory.pairLeft.price DufetelleMath.Examples.ArchivedSPXPrimal.February0939.Fixings01Memory.contract - DufetelleMath.Examples.ArchivedSPXPrimal.February0939.Fixings01Memory.pairRight.price DufetelleMath.Examples.ArchivedSPXPrimal.February0939.Fixings01Memory.contract) ≤ (1 / 100000 : ℚ) := by
  rw [DufetelleMath.Examples.ArchivedSPXPrimal.February0939.Fixings01Memory.price_gap]
  decide +kernel

theorem price_bound {Ω : Type*} [MeasurableSpace Ω] (left right : FixingLaw fixing0 fixing1 Ω)
    (hcommon : left.SameMarginals right) :
    left.price contract - right.price contract ≤ (bound : ℝ) := by
  let laws := fun h : Bool => if h then right else left
  have h (h : Bool) : (laws h).SameMarginals (laws false) := by
    cases h
    · exact FixingLaw.SameMarginals.refl left
    · exact hcommon.symm
  have hbound := outerMarket_bounds_laws fixing0 fixing1 firstGrid lastGrid
    (fun (_ : Bool) => ()) payout (fun _ => false) laws h
    first_put_pieces last_put_pieces payoff_pieces accepted
  simpa [laws, payout, Fintype.sum_bool, sub_eq_add_neg, add_comm] using hbound

end Dependence

end Fixings01Memory

namespace Fixings02Autocall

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

def contract := thresholdContract .autocall fixing0 fixing2

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem first_put_pieces : ∀ (i : Fin 11) j,
    (firstGrid.cell j).verifyThreshold ((fixing0.puts i).strike / fixing0.forward) = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem last_put_pieces : ∀ (i : Fin 11) j,
    (lastGrid.cell j).verifyThreshold ((fixing2.puts i).strike / fixing2.forward) = true :=
  by decide +kernel

namespace High

def payout : Unit → ThresholdPayoff := fun _ => contract

def data := outerMarket fixing0 fixing2 firstGrid.cell lastGrid.cell (fun (_ : Unit) => ()) payout

private abbrev Row := TransportRows Unit Unit (Fin 12) (Fin 13) Quote Empty

private def multipliers : Row → ℚ
  | .inl ((), .inl false) => (51961 / 50000)
  | .inl ((), .inr (.inl (⟨6, _⟩, true))) => (50631 / 78125)
  | .inl ((), .inr (.inr (.inl ⟨5, _⟩))) => (-435351 / 250000)
  | .inl ((), .inr (.inr (.inl ⟨6, _⟩))) => (50631 / 78125)
  | .inl ((), .inr (.inr (.inr ⟨0, _⟩))) => (12299931 / 1250000)
  | .inl ((), .inr (.inr (.inr ⟨1, _⟩))) => (-9566613 / 625000)
  | .inl ((), .inr (.inr (.inr ⟨2, _⟩))) => (1366659 / 312500)
  | .inl ((), .inr (.inr (.inr ⟨6, _⟩))) => (1366659 / 1250000)
  | .inr (.inl ((), .inl (2, false))) => (404433 / 3125000)
  | .inr (.inl ((), .inl (2, true))) => (14979 / 125000)
  | .inr (.inl ((), .inl (3, false))) => (14979 / 125000)
  | .inr (.inl ((), .inl (3, true))) => (14979 / 156250)
  | .inr (.inl ((), .inl (4, false))) => (14979 / 156250)
  | .inr (.inl ((), .inl (4, true))) => (44937 / 625000)
  | .inr (.inl ((), .inl (5, false))) => (44937 / 625000)
  | .inr (.inl ((), .inl (5, true))) => (14979 / 312500)
  | .inr (.inl ((), .inl (6, false))) => (14979 / 312500)
  | .inr (.inl ((), .inl (6, true))) => (14979 / 625000)
  | .inr (.inl ((), .inl (7, false))) => (14979 / 625000)
  | .inr (.inl ((), .inr (0, true))) => (1366659 / 1250000)
  | .inr (.inl ((), .inr (1, true))) => (1366659 / 1250000)
  | .inr (.inl ((), .inr (2, true))) => (1366659 / 1250000)
  | .inr (.inl ((), .inr (3, true))) => (1366659 / 1250000)
  | .inr (.inl ((), .inr (4, true))) => (1366659 / 1250000)
  | .inr (.inl ((), .inr (5, true))) => (1366659 / 1250000)
  | .inr (.inl ((), .inr (6, false))) => (51961 / 50000)
  | .inr (.inl ((), .inr (7, false))) => (51961 / 50000)
  | .inr (.inl ((), .inr (8, false))) => (51961 / 50000)
  | .inr (.inl ((), .inr (9, false))) => (51961 / 50000)
  | .inr (.inl ((), .inr (10, false))) => (51961 / 50000)
  | .inr (.inl ((), .inr (11, false))) => (51961 / 50000)
  | _ => 0

def certificate : UpperCertificate Row ℚ where
  multiplier := multipliers
  rowCap i := ((data.linearProblem.rows i).support (multipliers i)).getD 0
  residualBound := 0

def bound : ℚ := (707701161 / 679062500)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : data.verifyTransportUpper certificate bound = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem payoff_pieces : ∀ h, (payout h).verifyPieces firstGrid.cell lastGrid.cell = true := by
  decide +kernel

theorem witness_gap :
    0 ≤ bound - (DufetelleMath.Examples.ArchivedSPXPrimal.February0939.Fixings02Autocall.highLaw.price DufetelleMath.Examples.ArchivedSPXPrimal.February0939.Fixings02Autocall.contract) ∧ bound - (DufetelleMath.Examples.ArchivedSPXPrimal.February0939.Fixings02Autocall.highLaw.price DufetelleMath.Examples.ArchivedSPXPrimal.February0939.Fixings02Autocall.contract) ≤ (1 / 100000 : ℚ) := by
  rw [DufetelleMath.Examples.ArchivedSPXPrimal.February0939.Fixings02Autocall.high_price]
  decide +kernel

theorem price_bound {Ω : Type*} [MeasurableSpace Ω] (law : FixingLaw fixing0 fixing2 Ω) :
    law.price contract ≤ (bound : ℝ) := by
  have hbound := outerMarket_bounds_laws fixing0 fixing2 firstGrid lastGrid
    (fun (_ : Unit) => ()) payout (fun _ => ()) (fun _ => law) (fun _ => FixingLaw.SameMarginals.refl law)
    first_put_pieces last_put_pieces payoff_pieces accepted
  simpa [payout] using hbound

end High

namespace Low

def payout : Unit → ThresholdPayoff := fun _ => contract.scale (-1)

def data := outerMarket fixing0 fixing2 firstGrid.cell lastGrid.cell (fun (_ : Unit) => ()) payout

private abbrev Row := TransportRows Unit Unit (Fin 12) (Fin 13) Quote Empty

private def multipliers : Row → ℚ
  | .inl ((), .inl false) => (-51961 / 50000)
  | .inl ((), .inr (.inl (⟨5, _⟩, false))) => (296326201357 / 1000000000000)
  | .inl ((), .inr (.inl (⟨10, _⟩, false))) => (3826095513 / 250000000000)
  | .inl ((), .inr (.inr (.inl ⟨4, _⟩))) => (296326201357 / 1000000000000)
  | .inl ((), .inr (.inr (.inl ⟨9, _⟩))) => (3826095513 / 250000000000)
  | .inl ((), .inr (.inr (.inl ⟨10, _⟩))) => (-311630583409 / 1000000000000)
  | .inl ((), .inr (.inr (.inr ⟨1, _⟩))) => (-1094964392741 / 250000000000)
  | .inl ((), .inr (.inr (.inr ⟨2, _⟩))) => (63985988711 / 12500000000)
  | .inl ((), .inr (.inr (.inr ⟨10, _⟩))) => (296326201357 / 1000000000000)
  | .inr (.inl ((), .inl (0, false))) => (134811 / 125000)
  | .inr (.inl ((), .inl (0, true))) => (193365272727 / 1000000000000)
  | .inr (.inl ((), .inl (1, false))) => (193365272727 / 1000000000000)
  | .inr (.inl ((), .inl (1, true))) => (44937 / 250000)
  | .inr (.inl ((), .inl (2, false))) => (15264780607 / 250000000000)
  | .inr (.inl ((), .inl (2, true))) => (58460861899 / 1000000000000)
  | .inr (.inl ((), .inl (3, false))) => (58460861899 / 1000000000000)
  | .inr (.inl ((), .inl (3, true))) => (51965210577 / 1000000000000)
  | .inr (.inl ((), .inl (4, false))) => (51965210577 / 1000000000000)
  | .inr (.inl ((), .inl (4, true))) => (9093911851 / 200000000000)
  | .inr (.inl ((), .inl (5, false))) => (9093911851 / 200000000000)
  | .inr (.inl ((), .inl (5, true))) => (38973907933 / 1000000000000)
  | .inr (.inl ((), .inl (6, false))) => (38973907933 / 1000000000000)
  | .inr (.inl ((), .inl (6, true))) => (32478256611 / 1000000000000)
  | .inr (.inl ((), .inl (7, false))) => (32478256611 / 1000000000000)
  | .inr (.inl ((), .inl (7, true))) => (25982605289 / 1000000000000)
  | .inr (.inl ((), .inl (8, false))) => (25982605289 / 1000000000000)
  | .inr (.inl ((), .inl (8, true))) => (9743476983 / 500000000000)
  | .inr (.inl ((), .inl (9, false))) => (9743476983 / 500000000000)
  | .inr (.inl ((), .inl (9, true))) => (3247825661 / 250000000000)
  | .inr (.inl ((), .inl (10, false))) => (3247825661 / 250000000000)
  | .inr (.inl ((), .inl (10, true))) => (3247825661 / 500000000000)
  | .inr (.inl ((), .inl (11, false))) => (3247825661 / 500000000000)
  | .inr (.inl ((), .inr (0, false))) => (-134811 / 125000)
  | .inr (.inl ((), .inr (1, false))) => (-134811 / 125000)
  | .inr (.inl ((), .inr (2, false))) => (-134811 / 125000)
  | .inr (.inl ((), .inr (3, false))) => (-134811 / 125000)
  | .inr (.inl ((), .inr (4, false))) => (-134811 / 125000)
  | .inr (.inl ((), .inr (5, false))) => (-134811 / 125000)
  | .inr (.inl ((), .inr (6, false))) => (-42422091087 / 31250000000)
  | .inr (.inl ((), .inr (6, true))) => (296326201357 / 1000000000000)
  | .inr (.inl ((), .inr (7, false))) => (-42422091087 / 31250000000)
  | .inr (.inl ((), .inr (7, true))) => (296326201357 / 1000000000000)
  | .inr (.inl ((), .inr (8, false))) => (-42422091087 / 31250000000)
  | .inr (.inl ((), .inr (8, true))) => (296326201357 / 1000000000000)
  | .inr (.inl ((), .inr (9, false))) => (-42422091087 / 31250000000)
  | .inr (.inl ((), .inr (9, true))) => (296326201357 / 1000000000000)
  | .inr (.inl ((), .inr (10, false))) => (-42422091087 / 31250000000)
  | .inr (.inl ((), .inr (10, true))) => (296326201357 / 1000000000000)
  | .inr (.inl ((), .inr (11, false))) => (-51961 / 50000)
  | _ => 0

def certificate : UpperCertificate Row ℚ where
  multiplier := multipliers
  rowCap i := ((data.linearProblem.rows i).support (multipliers i)).getD 0
  residualBound := (215809 / 455553000000000000)

def bound : ℚ := (-24933769624038713201 / 24747916725000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : data.verifyTransportUpper certificate bound = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem payoff_pieces : ∀ h, (payout h).verifyPieces firstGrid.cell lastGrid.cell = true := by
  decide +kernel

theorem witness_gap :
    0 ≤ bound - (-DufetelleMath.Examples.ArchivedSPXPrimal.February0939.Fixings02Autocall.lowLaw.price DufetelleMath.Examples.ArchivedSPXPrimal.February0939.Fixings02Autocall.contract) ∧ bound - (-DufetelleMath.Examples.ArchivedSPXPrimal.February0939.Fixings02Autocall.lowLaw.price DufetelleMath.Examples.ArchivedSPXPrimal.February0939.Fixings02Autocall.contract) ≤ (1 / 100000 : ℚ) := by
  rw [DufetelleMath.Examples.ArchivedSPXPrimal.February0939.Fixings02Autocall.low_price]
  decide +kernel

theorem price_bound {Ω : Type*} [MeasurableSpace Ω] (law : FixingLaw fixing0 fixing2 Ω) :
    -law.price contract ≤ (bound : ℝ) := by
  have hbound := outerMarket_bounds_laws fixing0 fixing2 firstGrid lastGrid
    (fun (_ : Unit) => ()) payout (fun _ => ()) (fun _ => law) (fun _ => FixingLaw.SameMarginals.refl law)
    first_put_pieces last_put_pieces payoff_pieces accepted
  simpa [payout] using hbound

end Low

namespace Dependence

def payout : Bool → ThresholdPayoff := fun h => if h then contract.scale (-1) else contract

def data := outerMarket fixing0 fixing2 firstGrid.cell lastGrid.cell (fun (_ : Bool) => ()) payout

private abbrev Row := TransportRows Unit Bool (Fin 12) (Fin 13) Quote Empty

private def multipliers : Row → ℚ
  | .inl ((), .inr (.inl (⟨10, _⟩, false))) => (5854075493 / 500000000000)
  | .inl ((), .inr (.inr (.inl ⟨5, _⟩))) => (-866631872159 / 1000000000000)
  | .inl ((), .inr (.inr (.inl ⟨9, _⟩))) => (5854075493 / 500000000000)
  | .inl ((), .inr (.inr (.inl ⟨10, _⟩))) => (-59600869707 / 250000000000)
  | .inl ((), .inr (.inr (.inr ⟨1, _⟩))) => (-35224734943 / 62500000000)
  | .inl ((), .inr (.inr (.inr ⟨2, _⟩))) => (278920958519 / 1000000000000)
  | .inl ((), .inr (.inr (.inr ⟨6, _⟩))) => (1366659 / 1250000)
  | .inl ((), .inr (.inr (.inr ⟨10, _⟩))) => (226695327841 / 1000000000000)
  | .inr (.inl (false, .inl (0, false))) => (51961 / 50000)
  | .inr (.inl (false, .inl (0, true))) => (51961 / 50000)
  | .inr (.inl (false, .inl (1, false))) => (51961 / 50000)
  | .inr (.inl (false, .inl (1, true))) => (51961 / 50000)
  | .inr (.inl (false, .inl (2, false))) => (7303991 / 6250000)
  | .inr (.inl (false, .inl (2, true))) => (289763 / 250000)
  | .inr (.inl (false, .inl (3, false))) => (289763 / 250000)
  | .inr (.inl (false, .inl (3, true))) => (1418857 / 1250000)
  | .inr (.inl (false, .inl (4, false))) => (1418857 / 1250000)
  | .inr (.inl (false, .inl (4, true))) => (1388899 / 1250000)
  | .inr (.inl (false, .inl (5, false))) => (1388899 / 1250000)
  | .inr (.inl (false, .inl (5, true))) => (1358941 / 1250000)
  | .inr (.inl (false, .inl (6, false))) => (1358941 / 1250000)
  | .inr (.inl (false, .inl (6, true))) => (1328983 / 1250000)
  | .inr (.inl (false, .inl (7, false))) => (1328983 / 1250000)
  | .inr (.inl (false, .inl (7, true))) => (51961 / 50000)
  | .inr (.inl (false, .inl (8, false))) => (51961 / 50000)
  | .inr (.inl (false, .inl (8, true))) => (51961 / 50000)
  | .inr (.inl (false, .inl (9, false))) => (51961 / 50000)
  | .inr (.inl (false, .inl (9, true))) => (51961 / 50000)
  | .inr (.inl (false, .inl (10, false))) => (51961 / 50000)
  | .inr (.inl (false, .inl (10, true))) => (51961 / 50000)
  | .inr (.inl (false, .inl (11, false))) => (51961 / 50000)
  | .inr (.inl (false, .inl (11, true))) => (51961 / 50000)
  | .inr (.inl (false, .inl (12, false))) => (51961 / 50000)
  | .inr (.inl (false, .inr (0, false))) => (-51961 / 50000)
  | .inr (.inl (false, .inr (0, true))) => (1366659 / 1250000)
  | .inr (.inl (false, .inr (1, false))) => (-51961 / 50000)
  | .inr (.inl (false, .inr (1, true))) => (1366659 / 1250000)
  | .inr (.inl (false, .inr (2, false))) => (-51961 / 50000)
  | .inr (.inl (false, .inr (2, true))) => (1366659 / 1250000)
  | .inr (.inl (false, .inr (3, false))) => (-51961 / 50000)
  | .inr (.inl (false, .inr (3, true))) => (1366659 / 1250000)
  | .inr (.inl (false, .inr (4, false))) => (-51961 / 50000)
  | .inr (.inl (false, .inr (4, true))) => (1366659 / 1250000)
  | .inr (.inl (false, .inr (5, false))) => (-51961 / 50000)
  | .inr (.inl (false, .inr (5, true))) => (1366659 / 1250000)
  | .inr (.inl (true, .inl (0, false))) => (9817 / 250000)
  | .inr (.inl (true, .inl (0, true))) => (-845854727273 / 1000000000000)
  | .inr (.inl (true, .inl (1, false))) => (-845854727273 / 1000000000000)
  | .inr (.inl (true, .inl (1, true))) => (-53717 / 62500)
  | .inr (.inl (true, .inl (2, false))) => (-3090283 / 3125000)
  | .inr (.inl (true, .inl (2, true))) => (-494191090909 / 500000000000)
  | .inr (.inl (true, .inl (3, false))) => (-494191090909 / 500000000000)
  | .inr (.inl (true, .inl (3, true))) => (-999465599633 / 1000000000000)
  | .inr (.inl (true, .inl (4, false))) => (-999465599633 / 1000000000000)
  | .inr (.inl (true, .inl (4, true))) => (-502217449839 / 500000000000)
  | .inr (.inl (true, .inl (5, false))) => (-1004434899679 / 1000000000000)
  | .inr (.inl (true, .inl (5, true))) => (-252351049931 / 250000000000)
  | .inr (.inl (true, .inl (6, false))) => (-252351049931 / 250000000000)
  | .inr (.inl (true, .inl (6, true))) => (-101437349977 / 100000000000)
  | .inr (.inl (true, .inl (7, false))) => (-101437349977 / 100000000000)
  | .inr (.inl (true, .inl (7, true))) => (-127417849977 / 125000000000)
  | .inr (.inl (true, .inl (8, false))) => (-127417849977 / 125000000000)
  | .inr (.inl (true, .inl (8, true))) => (-512156049931 / 500000000000)
  | .inr (.inl (true, .inl (9, false))) => (-512156049931 / 500000000000)
  | .inr (.inl (true, .inl (9, true))) => (-257320349977 / 250000000000)
  | .inr (.inl (true, .inl (10, false))) => (-257320349977 / 250000000000)
  | .inr (.inl (true, .inl (10, true))) => (-517125349977 / 500000000000)
  | .inr (.inl (true, .inl (11, false))) => (-517125349977 / 500000000000)
  | .inr (.inl (true, .inl (11, true))) => (-51961 / 50000)
  | .inr (.inl (true, .inl (12, false))) => (-51961 / 50000)
  | .inr (.inl (true, .inr (0, false))) => (-9817 / 250000)
  | .inr (.inl (true, .inr (1, false))) => (-9817 / 250000)
  | .inr (.inl (true, .inr (2, false))) => (-9817 / 250000)
  | .inr (.inl (true, .inr (3, false))) => (-9817 / 250000)
  | .inr (.inl (true, .inr (4, false))) => (-9817 / 250000)
  | .inr (.inl (true, .inr (5, false))) => (-9817 / 250000)
  | .inr (.inl (true, .inr (6, false))) => (-243495702251 / 1000000000000)
  | .inr (.inl (true, .inr (6, true))) => (226695327841 / 1000000000000)
  | .inr (.inl (true, .inr (7, false))) => (-973982809 / 4000000000)
  | .inr (.inl (true, .inr (7, true))) => (226695327841 / 1000000000000)
  | .inr (.inl (true, .inr (8, false))) => (-973982809 / 4000000000)
  | .inr (.inl (true, .inr (8, true))) => (226695327841 / 1000000000000)
  | .inr (.inl (true, .inr (9, false))) => (-973982809 / 4000000000)
  | .inr (.inl (true, .inr (9, true))) => (226695327841 / 1000000000000)
  | .inr (.inl (true, .inr (10, false))) => (-973982809 / 4000000000)
  | .inr (.inl (true, .inr (10, true))) => (226695327841 / 1000000000000)
  | _ => 0

def certificate : UpperCertificate Row ℚ where
  multiplier := multipliers
  rowCap i := ((data.linearProblem.rows i).support (multipliers i)).getD 0
  residualBound := (2777 / 2173000000000000)

def bound : ℚ := (24859197198247557259 / 989916669000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : data.verifyTransportUpper certificate bound = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem payoff_pieces : ∀ h, (payout h).verifyPieces firstGrid.cell lastGrid.cell = true := by
  decide +kernel

theorem witness_gap :
    0 ≤ bound - (DufetelleMath.Examples.ArchivedSPXPrimal.February0939.Fixings02Autocall.pairLeft.price DufetelleMath.Examples.ArchivedSPXPrimal.February0939.Fixings02Autocall.contract - DufetelleMath.Examples.ArchivedSPXPrimal.February0939.Fixings02Autocall.pairRight.price DufetelleMath.Examples.ArchivedSPXPrimal.February0939.Fixings02Autocall.contract) ∧ bound - (DufetelleMath.Examples.ArchivedSPXPrimal.February0939.Fixings02Autocall.pairLeft.price DufetelleMath.Examples.ArchivedSPXPrimal.February0939.Fixings02Autocall.contract - DufetelleMath.Examples.ArchivedSPXPrimal.February0939.Fixings02Autocall.pairRight.price DufetelleMath.Examples.ArchivedSPXPrimal.February0939.Fixings02Autocall.contract) ≤ (1 / 100000 : ℚ) := by
  rw [DufetelleMath.Examples.ArchivedSPXPrimal.February0939.Fixings02Autocall.price_gap]
  decide +kernel

theorem price_bound {Ω : Type*} [MeasurableSpace Ω] (left right : FixingLaw fixing0 fixing2 Ω)
    (hcommon : left.SameMarginals right) :
    left.price contract - right.price contract ≤ (bound : ℝ) := by
  let laws := fun h : Bool => if h then right else left
  have h (h : Bool) : (laws h).SameMarginals (laws false) := by
    cases h
    · exact FixingLaw.SameMarginals.refl left
    · exact hcommon.symm
  have hbound := outerMarket_bounds_laws fixing0 fixing2 firstGrid lastGrid
    (fun (_ : Bool) => ()) payout (fun _ => false) laws h
    first_put_pieces last_put_pieces payoff_pieces accepted
  simpa [laws, payout, Fintype.sum_bool, sub_eq_add_neg, add_comm] using hbound

end Dependence

end Fixings02Autocall

namespace Fixings02Memory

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

def contract := thresholdContract .memory fixing0 fixing2

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem first_put_pieces : ∀ (i : Fin 11) j,
    (firstGrid.cell j).verifyThreshold ((fixing0.puts i).strike / fixing0.forward) = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem last_put_pieces : ∀ (i : Fin 11) j,
    (lastGrid.cell j).verifyThreshold ((fixing2.puts i).strike / fixing2.forward) = true :=
  by decide +kernel

namespace High

def payout : Unit → ThresholdPayoff := fun _ => contract

def data := outerMarket fixing0 fixing2 firstGrid.cell lastGrid.cell (fun (_ : Unit) => ()) payout

private abbrev Row := TransportRows Unit Unit (Fin 13) (Fin 14) Quote Empty

private def multipliers : Row → ℚ
  | .inl ((), .inl false) => (411691 / 400000)
  | .inl ((), .inr (.inl (⟨3, _⟩, false))) => (3532474387 / 100000000000)
  | .inl ((), .inr (.inl (⟨4, _⟩, false))) => (328266690117 / 500000000000)
  | .inl ((), .inr (.inl (⟨5, _⟩, true))) => (131306676047 / 1000000000000)
  | .inl ((), .inr (.inl (⟨7, _⟩, true))) => (102355149387 / 125000000000)
  | .inl ((), .inr (.inr (.inl ⟨2, _⟩))) => (3532474387 / 100000000000)
  | .inl ((), .inr (.inr (.inl ⟨3, _⟩))) => (-787840056281 / 1000000000000)
  | .inl ((), .inr (.inr (.inl ⟨4, _⟩))) => (131306676047 / 1000000000000)
  | .inl ((), .inr (.inr (.inl ⟨5, _⟩))) => (-164360974387 / 125000000000)
  | .inl ((), .inr (.inr (.inl ⟨6, _⟩))) => (102355149387 / 125000000000)
  | .inl ((), .inr (.inr (.inr ⟨0, _⟩))) => (1366659 / 625000)
  | .inl ((), .inr (.inr (.inr ⟨1, _⟩))) => (-1259800888889 / 500000000000)
  | .inl ((), .inr (.inr (.inr ⟨3, _⟩))) => (-195719066667 / 1000000000000)
  | .inl ((), .inr (.inr (.inr ⟨4, _⟩))) => (8154961111 / 250000000000)
  | .inl ((), .inr (.inr (.inr ⟨6, _⟩))) => (2480233 / 5000000)
  | .inr (.inl ((), .inl (2, false))) => (44937 / 1562500)
  | .inr (.inl ((), .inl (2, true))) => (12205111111 / 500000000000)
  | .inr (.inl ((), .inl (3, false))) => (12205111111 / 500000000000)
  | .inr (.inl ((), .inl (3, true))) => (6768288889 / 500000000000)
  | .inr (.inl ((), .inl (4, false))) => (6768288889 / 500000000000)
  | .inr (.inl ((), .inl (4, true))) => (2418831111 / 500000000000)
  | .inr (.inl ((), .inl (5, false))) => (17397831111 / 500000000000)
  | .inr (.inl ((), .inl (5, true))) => (33335980247 / 1000000000000)
  | .inr (.inl ((), .inl (6, false))) => (33335980247 / 1000000000000)
  | .inr (.inl ((), .inl (6, true))) => (21747288889 / 1000000000000)
  | .inr (.inl ((), .inl (7, false))) => (21747288889 / 1000000000000)
  | .inr (.inl ((), .inl (7, true))) => (2718411111 / 250000000000)
  | .inr (.inl ((), .inl (8, false))) => (2718411111 / 250000000000)
  | .inr (.inl ((), .inr (0, true))) => (279313809091 / 250000000000)
  | .inr (.inl ((), .inr (1, true))) => (279313809091 / 250000000000)
  | .inr (.inl ((), .inr (2, true))) => (279313809091 / 250000000000)
  | .inr (.inl ((), .inr (3, true))) => (279313809091 / 250000000000)
  | .inr (.inl ((), .inr (4, false))) => (1138443 / 2000000)
  | .inr (.inl ((), .inr (4, true))) => (2480233 / 5000000)
  | .inr (.inl ((), .inr (5, false))) => (1138443 / 2000000)
  | .inr (.inl ((), .inr (5, true))) => (2480233 / 5000000)
  | .inr (.inl ((), .inr (6, false))) => (1138443 / 2000000)
  | .inr (.inl ((), .inr (6, true))) => (2480233 / 5000000)
  | .inr (.inl ((), .inr (7, false))) => (411691 / 400000)
  | .inr (.inl ((), .inr (8, false))) => (411691 / 400000)
  | .inr (.inl ((), .inr (9, false))) => (411691 / 400000)
  | .inr (.inl ((), .inr (10, false))) => (411691 / 400000)
  | .inr (.inl ((), .inr (11, false))) => (411691 / 400000)
  | .inr (.inl ((), .inr (12, false))) => (411691 / 400000)
  | _ => 0

def certificate : UpperCertificate Row ℚ where
  multiplier := multipliers
  rowCap i := ((data.linearProblem.rows i).support (multipliers i)).getD 0
  residualBound := (4993 / 5423250000000000)

def bound : ℚ := (169405105851693563603 / 164986111500000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : data.verifyTransportUpper certificate bound = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem payoff_pieces : ∀ h, (payout h).verifyPieces firstGrid.cell lastGrid.cell = true := by
  decide +kernel

theorem witness_gap :
    0 ≤ bound - (DufetelleMath.Examples.ArchivedSPXPrimal.February0939.Fixings02Memory.highLaw.price DufetelleMath.Examples.ArchivedSPXPrimal.February0939.Fixings02Memory.contract) ∧ bound - (DufetelleMath.Examples.ArchivedSPXPrimal.February0939.Fixings02Memory.highLaw.price DufetelleMath.Examples.ArchivedSPXPrimal.February0939.Fixings02Memory.contract) ≤ (1 / 100000 : ℚ) := by
  rw [DufetelleMath.Examples.ArchivedSPXPrimal.February0939.Fixings02Memory.high_price]
  decide +kernel

theorem price_bound {Ω : Type*} [MeasurableSpace Ω] (law : FixingLaw fixing0 fixing2 Ω) :
    law.price contract ≤ (bound : ℝ) := by
  have hbound := outerMarket_bounds_laws fixing0 fixing2 firstGrid lastGrid
    (fun (_ : Unit) => ()) payout (fun _ => ()) (fun _ => law) (fun _ => FixingLaw.SameMarginals.refl law)
    first_put_pieces last_put_pieces payoff_pieces accepted
  simpa [payout] using hbound

end High

namespace Low

def payout : Unit → ThresholdPayoff := fun _ => contract.scale (-1)

def data := outerMarket fixing0 fixing2 firstGrid.cell lastGrid.cell (fun (_ : Unit) => ()) payout

private abbrev Row := TransportRows Unit Unit (Fin 13) (Fin 14) Quote Empty

private def multipliers : Row → ℚ
  | .inl ((), .inl false) => (-411691 / 400000)
  | .inl ((), .inr (.inl (⟨5, _⟩, true))) => (136899 / 100000)
  | .inl ((), .inr (.inl (⟨6, _⟩, false))) => (110582768531 / 500000000000)
  | .inl ((), .inr (.inl (⟨11, _⟩, false))) => (5711276729 / 500000000000)
  | .inl ((), .inr (.inr (.inl ⟨3, _⟩))) => (-136899 / 100000)
  | .inl ((), .inr (.inr (.inl ⟨4, _⟩))) => (795077768531 / 500000000000)
  | .inl ((), .inr (.inr (.inl ⟨9, _⟩))) => (5711276729 / 500000000000)
  | .inl ((), .inr (.inr (.inl ⟨10, _⟩))) => (-5814702263 / 25000000000)
  | .inl ((), .inr (.inr (.inr ⟨1, _⟩))) => (-2703377885319 / 1000000000000)
  | .inl ((), .inr (.inr (.inr ⟨2, _⟩))) => (351756007553 / 100000000000)
  | .inl ((), .inr (.inr (.inr ⟨10, _⟩))) => (110582768531 / 500000000000)
  | .inr (.inl ((), .inl (0, false))) => (514279 / 500000)
  | .inr (.inl ((), .inl (0, true))) => (143435272727 / 1000000000000)
  | .inr (.inl ((), .inl (1, false))) => (143435272727 / 1000000000000)
  | .inr (.inl ((), .inl (1, true))) => (64909 / 500000)
  | .inr (.inl ((), .inl (2, false))) => (45571986353 / 1000000000000)
  | .inr (.inl ((), .inl (2, true))) => (43632752891 / 1000000000000)
  | .inr (.inl ((), .inl (3, false))) => (43632752891 / 1000000000000)
  | .inr (.inl ((), .inl (3, true))) => (38784669237 / 1000000000000)
  | .inr (.inl ((), .inl (4, false))) => (38784669237 / 1000000000000)
  | .inr (.inl ((), .inl (4, true))) => (34906202313 / 1000000000000)
  | .inr (.inl ((), .inl (5, false))) => (34906202313 / 1000000000000)
  | .inr (.inl ((), .inl (5, true))) => (16968292791 / 500000000000)
  | .inr (.inl ((), .inl (6, false))) => (16968292791 / 500000000000)
  | .inr (.inl ((), .inl (6, true))) => (3636062741 / 125000000000)
  | .inr (.inl ((), .inl (7, false))) => (3636062741 / 125000000000)
  | .inr (.inl ((), .inl (7, true))) => (24240418273 / 1000000000000)
  | .inr (.inl ((), .inl (8, false))) => (24240418273 / 1000000000000)
  | .inr (.inl ((), .inl (8, true))) => (9696167309 / 500000000000)
  | .inr (.inl ((), .inl (9, false))) => (9696167309 / 500000000000)
  | .inr (.inl ((), .inl (9, true))) => (3636062741 / 250000000000)
  | .inr (.inl ((), .inl (10, false))) => (3636062741 / 250000000000)
  | .inr (.inl ((), .inl (10, true))) => (9696167309 / 1000000000000)
  | .inr (.inl ((), .inl (11, false))) => (9696167309 / 1000000000000)
  | .inr (.inl ((), .inl (11, true))) => (969616731 / 200000000000)
  | .inr (.inl ((), .inl (12, false))) => (969616731 / 200000000000)
  | .inr (.inl ((), .inr (0, false))) => (-514279 / 500000)
  | .inr (.inl ((), .inr (1, false))) => (-514279 / 500000)
  | .inr (.inl ((), .inr (2, false))) => (-514279 / 500000)
  | .inr (.inl ((), .inr (3, false))) => (-514279 / 500000)
  | .inr (.inl ((), .inr (4, false))) => (-514279 / 500000)
  | .inr (.inl ((), .inr (5, false))) => (-2117071 / 2000000)
  | .inr (.inl ((), .inr (6, false))) => (-2117071 / 2000000)
  | .inr (.inl ((), .inr (7, false))) => (-50671343963 / 40000000000)
  | .inr (.inl ((), .inr (7, true))) => (110582768531 / 500000000000)
  | .inr (.inl ((), .inr (8, false))) => (-50671343963 / 40000000000)
  | .inr (.inl ((), .inr (8, true))) => (110582768531 / 500000000000)
  | .inr (.inl ((), .inr (9, false))) => (-50671343963 / 40000000000)
  | .inr (.inl ((), .inr (9, true))) => (110582768531 / 500000000000)
  | .inr (.inl ((), .inr (10, false))) => (-50671343963 / 40000000000)
  | .inr (.inl ((), .inr (10, true))) => (110582768531 / 500000000000)
  | .inr (.inl ((), .inr (11, false))) => (-50671343963 / 40000000000)
  | .inr (.inl ((), .inr (11, true))) => (110582768531 / 500000000000)
  | .inr (.inl ((), .inr (12, false))) => (-411691 / 400000)
  | _ => 0

def certificate : UpperCertificate Row ℚ where
  multiplier := multipliers
  rowCap i := ((data.linearProblem.rows i).support (multipliers i)).getD 0
  residualBound := (2077 / 4745343750000000)

def bound : ℚ := (-164806870690954545811 / 164986111500000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : data.verifyTransportUpper certificate bound = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem payoff_pieces : ∀ h, (payout h).verifyPieces firstGrid.cell lastGrid.cell = true := by
  decide +kernel

theorem witness_gap :
    0 ≤ bound - (-DufetelleMath.Examples.ArchivedSPXPrimal.February0939.Fixings02Memory.lowLaw.price DufetelleMath.Examples.ArchivedSPXPrimal.February0939.Fixings02Memory.contract) ∧ bound - (-DufetelleMath.Examples.ArchivedSPXPrimal.February0939.Fixings02Memory.lowLaw.price DufetelleMath.Examples.ArchivedSPXPrimal.February0939.Fixings02Memory.contract) ≤ (1 / 100000 : ℚ) := by
  rw [DufetelleMath.Examples.ArchivedSPXPrimal.February0939.Fixings02Memory.low_price]
  decide +kernel

theorem price_bound {Ω : Type*} [MeasurableSpace Ω] (law : FixingLaw fixing0 fixing2 Ω) :
    -law.price contract ≤ (bound : ℝ) := by
  have hbound := outerMarket_bounds_laws fixing0 fixing2 firstGrid lastGrid
    (fun (_ : Unit) => ()) payout (fun _ => ()) (fun _ => law) (fun _ => FixingLaw.SameMarginals.refl law)
    first_put_pieces last_put_pieces payoff_pieces accepted
  simpa [payout] using hbound

end Low

namespace Dependence

def payout : Bool → ThresholdPayoff := fun h => if h then contract.scale (-1) else contract

def data := outerMarket fixing0 fixing2 firstGrid.cell lastGrid.cell (fun (_ : Bool) => ()) payout

private abbrev Row := TransportRows Unit Bool (Fin 13) (Fin 14) Quote Empty

private def multipliers : Row → ℚ
  | .inl ((), .inr (.inl (⟨4, _⟩, false))) => (15530215909 / 500000000000)
  | .inl ((), .inr (.inl (⟨5, _⟩, true))) => (326134534091 / 250000000000)
  | .inl ((), .inr (.inl (⟨6, _⟩, false))) => (249150655213 / 250000000000)
  | .inl ((), .inr (.inl (⟨11, _⟩, false))) => (244257937 / 250000000000)
  | .inl ((), .inr (.inr (.inl ⟨3, _⟩))) => (-667799284091 / 500000000000)
  | .inl ((), .inr (.inr (.inl ⟨4, _⟩))) => (71910648663 / 31250000000)
  | .inl ((), .inr (.inr (.inl ⟨5, _⟩))) => (-1010197678103 / 500000000000)
  | .inl ((), .inr (.inr (.inl ⟨9, _⟩))) => (244257937 / 250000000000)
  | .inl ((), .inr (.inr (.inl ⟨10, _⟩))) => (-9947248197 / 500000000000)
  | .inl ((), .inr (.inr (.inr ⟨1, _⟩))) => (-7167546149 / 125000000000)
  | .inl ((), .inr (.inr (.inr ⟨5, _⟩))) => (15530215909 / 500000000000)
  | .inl ((), .inr (.inr (.inr ⟨6, _⟩))) => (5213551 / 5000000)
  | .inl ((), .inr (.inr (.inr ⟨10, _⟩))) => (9458732323 / 500000000000)
  | .inr (.inl (false, .inl (0, false))) => (411691 / 400000)
  | .inr (.inl (false, .inl (0, true))) => (411691 / 400000)
  | .inr (.inl (false, .inl (1, false))) => (411691 / 400000)
  | .inr (.inl (false, .inl (1, true))) => (411691 / 400000)
  | .inr (.inl (false, .inl (2, false))) => (56134823 / 50000000)
  | .inr (.inl (false, .inl (2, true))) => (556776861111 / 500000000000)
  | .inr (.inl (false, .inl (3, false))) => (556776861111 / 500000000000)
  | .inr (.inl (false, .inl (3, true))) => (545348438889 / 500000000000)
  | .inr (.inl (false, .inl (4, false))) => (545348438889 / 500000000000)
  | .inr (.inl (false, .inl (4, true))) => (536205701111 / 500000000000)
  | .inr (.inl (false, .inl (5, false))) => (551933651111 / 500000000000)
  | .inr (.inl (false, .inl (5, true))) => (549579880303 / 500000000000)
  | .inr (.inl (false, .inl (6, false))) => (549579880303 / 500000000000)
  | .inr (.inl (false, .inl (6, true))) => (43024882101 / 40000000000)
  | .inr (.inl (false, .inl (7, false))) => (43024882101 / 40000000000)
  | .inr (.inl (false, .inl (7, true))) => (263021086111 / 250000000000)
  | .inr (.inl (false, .inl (8, false))) => (263021086111 / 250000000000)
  | .inr (.inl (false, .inl (8, true))) => (411691 / 400000)
  | .inr (.inl (false, .inl (9, false))) => (411691 / 400000)
  | .inr (.inl (false, .inl (9, true))) => (411691 / 400000)
  | .inr (.inl (false, .inl (10, false))) => (411691 / 400000)
  | .inr (.inl (false, .inl (10, true))) => (411691 / 400000)
  | .inr (.inl (false, .inl (11, false))) => (411691 / 400000)
  | .inr (.inl (false, .inl (11, true))) => (411691 / 400000)
  | .inr (.inl (false, .inl (12, false))) => (411691 / 400000)
  | .inr (.inl (false, .inl (12, true))) => (411691 / 400000)
  | .inr (.inl (false, .inl (13, false))) => (411691 / 400000)
  | .inr (.inl (false, .inr (0, false))) => (-411691 / 400000)
  | .inr (.inl (false, .inr (0, true))) => (536885315909 / 500000000000)
  | .inr (.inl (false, .inr (1, false))) => (-411691 / 400000)
  | .inr (.inl (false, .inr (1, true))) => (536885315909 / 500000000000)
  | .inr (.inl (false, .inr (2, false))) => (-411691 / 400000)
  | .inr (.inl (false, .inr (2, true))) => (536885315909 / 500000000000)
  | .inr (.inl (false, .inr (3, false))) => (-411691 / 400000)
  | .inr (.inl (false, .inr (3, true))) => (536885315909 / 500000000000)
  | .inr (.inl (false, .inr (4, false))) => (-3997 / 4000)
  | .inr (.inl (false, .inr (4, true))) => (5213551 / 5000000)
  | .inr (.inl (false, .inr (5, false))) => (-3997 / 4000)
  | .inr (.inl (false, .inr (5, true))) => (5213551 / 5000000)
  | .inr (.inl (false, .inr (6, false))) => (-3997 / 4000)
  | .inr (.inl (false, .inr (6, true))) => (5213551 / 5000000)
  | .inr (.inl (true, .inl (0, false))) => (-1339 / 2000000)
  | .inr (.inl (true, .inl (0, true))) => (-885792227273 / 1000000000000)
  | .inr (.inl (true, .inl (1, false))) => (-885792227273 / 1000000000000)
  | .inr (.inl (true, .inl (1, true))) => (-1798819 / 2000000)
  | .inr (.inl (true, .inl (2, false))) => (-49643923 / 50000000)
  | .inr (.inl (true, .inl (2, true))) => (-24820347601 / 25000000000)
  | .inr (.inl (true, .inl (3, false))) => (-24820347601 / 25000000000)
  | .inr (.inl (true, .inl (3, true))) => (-124238681257 / 125000000000)
  | .inr (.inl (true, .inl (4, false))) => (-124238681257 / 125000000000)
  | .inr (.inl (true, .inl (4, true))) => (-994785886869 / 1000000000000)
  | .inr (.inl (true, .inl (5, false))) => (-1026241786869 / 1000000000000)
  | .inr (.inl (true, .inl (5, true))) => (-205264944669 / 200000000000)
  | .inr (.inl (true, .inl (6, false))) => (-205264944669 / 200000000000)
  | .inr (.inl (true, .inl (6, true))) => (-256684851431 / 250000000000)
  | .inr (.inl (true, .inl (7, false))) => (-256684851431 / 250000000000)
  | .inr (.inl (true, .inl (7, true))) => (-1027154088103 / 1000000000000)
  | .inr (.inl (true, .inl (8, false))) => (-1027154088103 / 1000000000000)
  | .inr (.inl (true, .inl (8, true))) => (-1027568770483 / 1000000000000)
  | .inr (.inl (true, .inl (9, false))) => (-1027568770483 / 1000000000000)
  | .inr (.inl (true, .inl (9, true))) => (-513991726431 / 500000000000)
  | .inr (.inl (true, .inl (10, false))) => (-513991726431 / 500000000000)
  | .inr (.inl (true, .inl (10, true))) => (-1028398135241 / 1000000000000)
  | .inr (.inl (true, .inl (11, false))) => (-1028398135241 / 1000000000000)
  | .inr (.inl (true, .inl (11, true))) => (-1028812817621 / 1000000000000)
  | .inr (.inl (true, .inl (12, false))) => (-1028812817621 / 1000000000000)
  | .inr (.inl (true, .inl (12, true))) => (-411691 / 400000)
  | .inr (.inl (true, .inl (13, false))) => (-411691 / 400000)
  | .inr (.inl (true, .inr (0, false))) => (1339 / 2000000)
  | .inr (.inl (true, .inr (1, false))) => (1339 / 2000000)
  | .inr (.inl (true, .inr (2, false))) => (1339 / 2000000)
  | .inr (.inl (true, .inr (3, false))) => (1339 / 2000000)
  | .inr (.inl (true, .inr (4, false))) => (-7327 / 250000)
  | .inr (.inl (true, .inr (5, false))) => (-7327 / 250000)
  | .inr (.inl (true, .inr (6, false))) => (-7327 / 250000)
  | .inr (.inl (true, .inr (7, false))) => (-5079859147 / 250000000000)
  | .inr (.inl (true, .inr (7, true))) => (9458732323 / 500000000000)
  | .inr (.inl (true, .inr (8, false))) => (-5079859147 / 250000000000)
  | .inr (.inl (true, .inr (8, true))) => (9458732323 / 500000000000)
  | .inr (.inl (true, .inr (9, false))) => (-5079859147 / 250000000000)
  | .inr (.inl (true, .inr (9, true))) => (9458732323 / 500000000000)
  | .inr (.inl (true, .inr (10, false))) => (-5079859147 / 250000000000)
  | .inr (.inl (true, .inr (10, true))) => (9458732323 / 500000000000)
  | .inr (.inl (true, .inr (11, false))) => (-5079859147 / 250000000000)
  | .inr (.inl (true, .inr (11, true))) => (9458732323 / 500000000000)
  | _ => 0

def certificate : UpperCertificate Row ℚ where
  multiplier := multipliers
  rowCap i := ((data.linearProblem.rows i).support (multipliers i)).getD 0
  residualBound := (16657 / 21693000000000000)

def bound : ℚ := (11048814034145373743 / 494958334500000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : data.verifyTransportUpper certificate bound = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem payoff_pieces : ∀ h, (payout h).verifyPieces firstGrid.cell lastGrid.cell = true := by
  decide +kernel

theorem witness_gap :
    0 ≤ bound - (DufetelleMath.Examples.ArchivedSPXPrimal.February0939.Fixings02Memory.pairLeft.price DufetelleMath.Examples.ArchivedSPXPrimal.February0939.Fixings02Memory.contract - DufetelleMath.Examples.ArchivedSPXPrimal.February0939.Fixings02Memory.pairRight.price DufetelleMath.Examples.ArchivedSPXPrimal.February0939.Fixings02Memory.contract) ∧ bound - (DufetelleMath.Examples.ArchivedSPXPrimal.February0939.Fixings02Memory.pairLeft.price DufetelleMath.Examples.ArchivedSPXPrimal.February0939.Fixings02Memory.contract - DufetelleMath.Examples.ArchivedSPXPrimal.February0939.Fixings02Memory.pairRight.price DufetelleMath.Examples.ArchivedSPXPrimal.February0939.Fixings02Memory.contract) ≤ (1 / 100000 : ℚ) := by
  rw [DufetelleMath.Examples.ArchivedSPXPrimal.February0939.Fixings02Memory.price_gap]
  decide +kernel

theorem price_bound {Ω : Type*} [MeasurableSpace Ω] (left right : FixingLaw fixing0 fixing2 Ω)
    (hcommon : left.SameMarginals right) :
    left.price contract - right.price contract ≤ (bound : ℝ) := by
  let laws := fun h : Bool => if h then right else left
  have h (h : Bool) : (laws h).SameMarginals (laws false) := by
    cases h
    · exact FixingLaw.SameMarginals.refl left
    · exact hcommon.symm
  have hbound := outerMarket_bounds_laws fixing0 fixing2 firstGrid lastGrid
    (fun (_ : Bool) => ()) payout (fun _ => false) laws h
    first_put_pieces last_put_pieces payoff_pieces accepted
  simpa [laws, payout, Fintype.sum_bool, sub_eq_add_neg, add_comm] using hbound

end Dependence

end Fixings02Memory

namespace Fixings03Autocall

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

def contract := thresholdContract .autocall fixing0 fixing3

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem first_put_pieces : ∀ (i : Fin 11) j,
    (firstGrid.cell j).verifyThreshold ((fixing0.puts i).strike / fixing0.forward) = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem last_put_pieces : ∀ (i : Fin 11) j,
    (lastGrid.cell j).verifyThreshold ((fixing3.puts i).strike / fixing3.forward) = true :=
  by decide +kernel

namespace High

def payout : Unit → ThresholdPayoff := fun _ => contract

def data := outerMarket fixing0 fixing3 firstGrid.cell lastGrid.cell (fun (_ : Unit) => ()) payout

private abbrev Row := TransportRows Unit Unit (Fin 12) (Fin 13) Quote Empty

private def multipliers : Row → ℚ
  | .inl ((), .inl false) => (51961 / 50000)
  | .inl ((), .inr (.inl (⟨6, _⟩, true))) => (171603 / 312500)
  | .inl ((), .inr (.inr (.inl ⟨5, _⟩))) => (-102513 / 62500)
  | .inl ((), .inr (.inr (.inl ⟨6, _⟩))) => (171603 / 312500)
  | .inl ((), .inr (.inr (.inr ⟨0, _⟩))) => (1534329 / 156250)
  | .inl ((), .inr (.inr (.inr ⟨1, _⟩))) => (-1193367 / 78125)
  | .inl ((), .inr (.inr (.inr ⟨2, _⟩))) => (340962 / 78125)
  | .inl ((), .inr (.inr (.inr ⟨6, _⟩))) => (170481 / 156250)
  | .inr (.inl ((), .inl (2, false))) => (80757 / 625000)
  | .inr (.inl ((), .inl (2, true))) => (2991 / 25000)
  | .inr (.inl ((), .inl (3, false))) => (2991 / 25000)
  | .inr (.inl ((), .inl (3, true))) => (2991 / 31250)
  | .inr (.inl ((), .inl (4, false))) => (2991 / 31250)
  | .inr (.inl ((), .inl (4, true))) => (8973 / 125000)
  | .inr (.inl ((), .inl (5, false))) => (8973 / 125000)
  | .inr (.inl ((), .inl (5, true))) => (2991 / 62500)
  | .inr (.inl ((), .inl (6, false))) => (2991 / 62500)
  | .inr (.inl ((), .inl (6, true))) => (2991 / 125000)
  | .inr (.inl ((), .inl (7, false))) => (2991 / 125000)
  | .inr (.inl ((), .inr (0, true))) => (170481 / 156250)
  | .inr (.inl ((), .inr (1, true))) => (170481 / 156250)
  | .inr (.inl ((), .inr (2, true))) => (170481 / 156250)
  | .inr (.inl ((), .inr (3, true))) => (170481 / 156250)
  | .inr (.inl ((), .inr (4, true))) => (170481 / 156250)
  | .inr (.inl ((), .inr (5, true))) => (170481 / 156250)
  | .inr (.inl ((), .inr (6, false))) => (51961 / 50000)
  | .inr (.inl ((), .inr (7, false))) => (51961 / 50000)
  | .inr (.inl ((), .inr (8, false))) => (51961 / 50000)
  | .inr (.inl ((), .inr (9, false))) => (51961 / 50000)
  | .inr (.inl ((), .inr (10, false))) => (51961 / 50000)
  | .inr (.inl ((), .inr (11, false))) => (51961 / 50000)
  | _ => 0

def certificate : UpperCertificate Row ℚ where
  multiplier := multipliers
  rowCap i := ((data.linearProblem.rows i).support (multipliers i)).getD 0
  residualBound := 0

def bound : ℚ := (19810515661 / 19013750000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : data.verifyTransportUpper certificate bound = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem payoff_pieces : ∀ h, (payout h).verifyPieces firstGrid.cell lastGrid.cell = true := by
  decide +kernel

theorem witness_gap :
    0 ≤ bound - (DufetelleMath.Examples.ArchivedSPXPrimal.February0939.Fixings03Autocall.highLaw.price DufetelleMath.Examples.ArchivedSPXPrimal.February0939.Fixings03Autocall.contract) ∧ bound - (DufetelleMath.Examples.ArchivedSPXPrimal.February0939.Fixings03Autocall.highLaw.price DufetelleMath.Examples.ArchivedSPXPrimal.February0939.Fixings03Autocall.contract) ≤ (1 / 100000 : ℚ) := by
  rw [DufetelleMath.Examples.ArchivedSPXPrimal.February0939.Fixings03Autocall.high_price]
  decide +kernel

theorem price_bound {Ω : Type*} [MeasurableSpace Ω] (law : FixingLaw fixing0 fixing3 Ω) :
    law.price contract ≤ (bound : ℝ) := by
  have hbound := outerMarket_bounds_laws fixing0 fixing3 firstGrid lastGrid
    (fun (_ : Unit) => ()) payout (fun _ => ()) (fun _ => law) (fun _ => FixingLaw.SameMarginals.refl law)
    first_put_pieces last_put_pieces payoff_pieces accepted
  simpa [payout] using hbound

end High

namespace Low

def payout : Unit → ThresholdPayoff := fun _ => contract.scale (-1)

def data := outerMarket fixing0 fixing3 firstGrid.cell lastGrid.cell (fun (_ : Unit) => ()) payout

private abbrev Row := TransportRows Unit Unit (Fin 12) (Fin 13) Quote Empty

private def multipliers : Row → ℚ
  | .inl ((), .inl false) => (-51961 / 50000)
  | .inl ((), .inr (.inl (⟨6, _⟩, true))) => (5260039371 / 12500000000)
  | .inl ((), .inr (.inl (⟨10, _⟩, false))) => (7783995679 / 250000000000)
  | .inl ((), .inr (.inr (.inl ⟨6, _⟩))) => (5260039371 / 12500000000)
  | .inl ((), .inr (.inr (.inl ⟨9, _⟩))) => (7783995679 / 250000000000)
  | .inl ((), .inr (.inr (.inl ⟨10, _⟩))) => (-112984783099 / 250000000000)
  | .inl ((), .inr (.inr (.inr ⟨1, _⟩))) => (-1685078674007 / 500000000000)
  | .inl ((), .inr (.inr (.inr ⟨2, _⟩))) => (497821547519 / 125000000000)
  | .inl ((), .inr (.inr (.inr ⟨10, _⟩))) => (5260039371 / 12500000000)
  | .inr (.inl ((), .inl (0, false))) => (26919 / 25000)
  | .inr (.inl ((), .inl (0, true))) => (38611090909 / 200000000000)
  | .inr (.inl ((), .inl (1, false))) => (38611090909 / 200000000000)
  | .inr (.inl ((), .inl (1, true))) => (8973 / 50000)
  | .inr (.inl ((), .inl (2, false))) => (43373780929 / 500000000000)
  | .inr (.inl ((), .inl (2, true))) => (83056176247 / 1000000000000)
  | .inr (.inl ((), .inl (3, false))) => (83056176247 / 1000000000000)
  | .inr (.inl ((), .inl (3, true))) => (3691385611 / 50000000000)
  | .inr (.inl ((), .inl (4, false))) => (3691385611 / 50000000000)
  | .inr (.inl ((), .inl (4, true))) => (1009363253 / 15625000000)
  | .inr (.inl ((), .inl (5, false))) => (1009363253 / 15625000000)
  | .inr (.inl ((), .inl (5, true))) => (11074156833 / 200000000000)
  | .inr (.inl ((), .inl (6, false))) => (11074156833 / 200000000000)
  | .inr (.inl ((), .inl (6, true))) => (46142320137 / 1000000000000)
  | .inr (.inl ((), .inl (7, false))) => (46142320137 / 1000000000000)
  | .inr (.inl ((), .inl (7, true))) => (3691385611 / 100000000000)
  | .inr (.inl ((), .inl (8, false))) => (3691385611 / 100000000000)
  | .inr (.inl ((), .inl (8, true))) => (13842696041 / 500000000000)
  | .inr (.inl ((), .inl (9, false))) => (13842696041 / 500000000000)
  | .inr (.inl ((), .inl (9, true))) => (3691385611 / 200000000000)
  | .inr (.inl ((), .inl (10, false))) => (3691385611 / 200000000000)
  | .inr (.inl ((), .inl (10, true))) => (9228464027 / 1000000000000)
  | .inr (.inl ((), .inl (11, false))) => (9228464027 / 1000000000000)
  | .inr (.inl ((), .inr (0, false))) => (-26919 / 25000)
  | .inr (.inl ((), .inr (1, false))) => (-26919 / 25000)
  | .inr (.inl ((), .inr (2, false))) => (-26919 / 25000)
  | .inr (.inl ((), .inr (3, false))) => (-26919 / 25000)
  | .inr (.inl ((), .inr (4, false))) => (-26919 / 25000)
  | .inr (.inl ((), .inr (5, false))) => (-26919 / 25000)
  | .inr (.inl ((), .inr (6, false))) => (-745707368673 / 500000000000)
  | .inr (.inl ((), .inr (6, true))) => (5260039371 / 12500000000)
  | .inr (.inl ((), .inr (7, false))) => (-745707368673 / 500000000000)
  | .inr (.inl ((), .inr (7, true))) => (5260039371 / 12500000000)
  | .inr (.inl ((), .inr (8, false))) => (-745707368673 / 500000000000)
  | .inr (.inl ((), .inr (8, true))) => (5260039371 / 12500000000)
  | .inr (.inl ((), .inr (9, false))) => (-745707368673 / 500000000000)
  | .inr (.inl ((), .inr (9, true))) => (5260039371 / 12500000000)
  | .inr (.inl ((), .inr (10, false))) => (-745707368673 / 500000000000)
  | .inr (.inl ((), .inr (10, true))) => (5260039371 / 12500000000)
  | .inr (.inl ((), .inr (11, false))) => (-51961 / 50000)
  | _ => 0

def certificate : UpperCertificate Row ℚ where
  multiplier := multipliers
  rowCap i := ((data.linearProblem.rows i).support (multipliers i)).getD 0
  residualBound := (41213 / 56827000000000000)

def bound : ℚ := (-1721001587299884502479 / 1728790994000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : data.verifyTransportUpper certificate bound = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem payoff_pieces : ∀ h, (payout h).verifyPieces firstGrid.cell lastGrid.cell = true := by
  decide +kernel

theorem witness_gap :
    0 ≤ bound - (-DufetelleMath.Examples.ArchivedSPXPrimal.February0939.Fixings03Autocall.lowLaw.price DufetelleMath.Examples.ArchivedSPXPrimal.February0939.Fixings03Autocall.contract) ∧ bound - (-DufetelleMath.Examples.ArchivedSPXPrimal.February0939.Fixings03Autocall.lowLaw.price DufetelleMath.Examples.ArchivedSPXPrimal.February0939.Fixings03Autocall.contract) ≤ (1 / 100000 : ℚ) := by
  rw [DufetelleMath.Examples.ArchivedSPXPrimal.February0939.Fixings03Autocall.low_price]
  decide +kernel

theorem price_bound {Ω : Type*} [MeasurableSpace Ω] (law : FixingLaw fixing0 fixing3 Ω) :
    -law.price contract ≤ (bound : ℝ) := by
  have hbound := outerMarket_bounds_laws fixing0 fixing3 firstGrid lastGrid
    (fun (_ : Unit) => ()) payout (fun _ => ()) (fun _ => law) (fun _ => FixingLaw.SameMarginals.refl law)
    first_put_pieces last_put_pieces payoff_pieces accepted
  simpa [payout] using hbound

end Low

namespace Dependence

def payout : Bool → ThresholdPayoff := fun h => if h then contract.scale (-1) else contract

def data := outerMarket fixing0 fixing3 firstGrid.cell lastGrid.cell (fun (_ : Bool) => ()) payout

private abbrev Row := TransportRows Unit Bool (Fin 12) (Fin 13) Quote Empty

private def multipliers : Row → ℚ
  | .inl ((), .inr (.inl (⟨10, _⟩, false))) => (70777401 / 4000000000)
  | .inl ((), .inr (.inr (.inl ⟨5, _⟩))) => (-850844241691 / 1000000000000)
  | .inl ((), .inr (.inr (.inl ⟨9, _⟩))) => (70777401 / 4000000000)
  | .inl ((), .inr (.inr (.inl ⟨10, _⟩))) => (-401302639 / 1562500000)
  | .inl ((), .inr (.inr (.inr ⟨1, _⟩))) => (-41426663221 / 100000000000)
  | .inl ((), .inr (.inr (.inr ⟨2, _⟩))) => (118361894917 / 1000000000000)
  | .inl ((), .inr (.inr (.inr ⟨6, _⟩))) => (520358349219 / 500000000000)
  | .inl ((), .inr (.inr (.inr ⟨7, _⟩))) => (49266881963 / 1000000000000)
  | .inl ((), .inr (.inr (.inr ⟨10, _⟩))) => (23913933871 / 100000000000)
  | .inr (.inl (false, .inl (0, false))) => (51961 / 50000)
  | .inr (.inl (false, .inl (0, true))) => (51961 / 50000)
  | .inr (.inl (false, .inl (1, false))) => (51961 / 50000)
  | .inr (.inl (false, .inl (1, true))) => (51961 / 50000)
  | .inr (.inl (false, .inl (2, false))) => (23387639957 / 20000000000)
  | .inr (.inl (false, .inl (2, true))) => (1159820401869 / 1000000000000)
  | .inr (.inl (false, .inl (3, false))) => (1159820401869 / 1000000000000)
  | .inr (.inl (false, .inl (3, true))) => (283979102979 / 250000000000)
  | .inr (.inl (false, .inl (4, false))) => (283979102979 / 250000000000)
  | .inr (.inl (false, .inl (4, true))) => (1112012421963 / 1000000000000)
  | .inr (.inl (false, .inl (5, false))) => (1112012421963 / 1000000000000)
  | .inr (.inl (false, .inl (5, true))) => (1088108432009 / 1000000000000)
  | .inr (.inl (false, .inl (6, false))) => (1088108432009 / 1000000000000)
  | .inr (.inl (false, .inl (6, true))) => (133025555257 / 125000000000)
  | .inr (.inl (false, .inl (7, false))) => (133025555257 / 125000000000)
  | .inr (.inl (false, .inl (7, true))) => (1040300452103 / 1000000000000)
  | .inr (.inl (false, .inl (8, false))) => (1040300452103 / 1000000000000)
  | .inr (.inl (false, .inl (8, true))) => (51961 / 50000)
  | .inr (.inl (false, .inl (9, false))) => (51961 / 50000)
  | .inr (.inl (false, .inl (9, true))) => (51961 / 50000)
  | .inr (.inl (false, .inl (10, false))) => (51961 / 50000)
  | .inr (.inl (false, .inl (10, true))) => (51961 / 50000)
  | .inr (.inl (false, .inl (11, false))) => (51961 / 50000)
  | .inr (.inl (false, .inl (11, true))) => (51961 / 50000)
  | .inr (.inl (false, .inl (12, false))) => (51961 / 50000)
  | .inr (.inl (false, .inr (0, false))) => (-51961 / 50000)
  | .inr (.inl (false, .inr (0, true))) => (1089983580401 / 1000000000000)
  | .inr (.inl (false, .inr (1, false))) => (-51961 / 50000)
  | .inr (.inl (false, .inr (1, true))) => (1089983580401 / 1000000000000)
  | .inr (.inl (false, .inr (2, false))) => (-51961 / 50000)
  | .inr (.inl (false, .inr (2, true))) => (1089983580401 / 1000000000000)
  | .inr (.inl (false, .inr (3, false))) => (-51961 / 50000)
  | .inr (.inl (false, .inr (3, true))) => (1089983580401 / 1000000000000)
  | .inr (.inl (false, .inr (4, false))) => (-51961 / 50000)
  | .inr (.inl (false, .inr (4, true))) => (1089983580401 / 1000000000000)
  | .inr (.inl (false, .inr (5, false))) => (-51961 / 50000)
  | .inr (.inl (false, .inr (5, true))) => (1089983580401 / 1000000000000)
  | .inr (.inl (true, .inl (0, false))) => (1877 / 50000)
  | .inr (.inl (true, .inl (0, true))) => (-169232909091 / 200000000000)
  | .inr (.inl (true, .inl (1, false))) => (-169232909091 / 200000000000)
  | .inr (.inl (true, .inl (1, true))) => (-10747 / 12500)
  | .inr (.inl (true, .inl (2, false))) => (-19798439957 / 20000000000)
  | .inr (.inl (true, .inl (2, true))) => (-989424038233 / 1000000000000)
  | .inr (.inl (true, .inl (3, false))) => (-989424038233 / 1000000000000)
  | .inr (.inl (true, .inl (3, true))) => (-99726425349 / 100000000000)
  | .inr (.inl (true, .inl (4, false))) => (-99726425349 / 100000000000)
  | .inr (.inl (true, .inl (4, true))) => (-250627180451 / 250000000000)
  | .inr (.inl (true, .inl (5, false))) => (-250627180451 / 250000000000)
  | .inr (.inl (true, .inl (5, true))) => (-1007753190117 / 1000000000000)
  | .inr (.inl (true, .inl (6, false))) => (-1007753190117 / 1000000000000)
  | .inr (.inl (true, .inl (6, true))) => (-1012997658431 / 1000000000000)
  | .inr (.inl (true, .inl (7, false))) => (-1012997658431 / 1000000000000)
  | .inr (.inl (true, .inl (7, true))) => (-203648425349 / 200000000000)
  | .inr (.inl (true, .inl (8, false))) => (-203648425349 / 200000000000)
  | .inr (.inl (true, .inl (8, true))) => (-1023486595059 / 1000000000000)
  | .inr (.inl (true, .inl (9, false))) => (-1023486595059 / 1000000000000)
  | .inr (.inl (true, .inl (9, true))) => (-257182765843 / 250000000000)
  | .inr (.inl (true, .inl (10, false))) => (-257182765843 / 250000000000)
  | .inr (.inl (true, .inl (10, true))) => (-516987765843 / 500000000000)
  | .inr (.inl (true, .inl (11, false))) => (-516987765843 / 500000000000)
  | .inr (.inl (true, .inl (11, true))) => (-51961 / 50000)
  | .inr (.inl (true, .inl (12, false))) => (-51961 / 50000)
  | .inr (.inl (true, .inr (0, false))) => (-1877 / 50000)
  | .inr (.inl (true, .inr (1, false))) => (-1877 / 50000)
  | .inr (.inl (true, .inr (2, false))) => (-1877 / 50000)
  | .inr (.inl (true, .inr (3, false))) => (-1877 / 50000)
  | .inr (.inl (true, .inr (4, false))) => (-1877 / 50000)
  | .inr (.inl (true, .inr (5, false))) => (-1877 / 50000)
  | .inr (.inl (true, .inr (6, false))) => (-2055831579 / 8000000000)
  | .inr (.inl (true, .inr (6, true))) => (23913933871 / 100000000000)
  | .inr (.inl (true, .inr (7, false))) => (-2055831579 / 8000000000)
  | .inr (.inl (true, .inr (7, true))) => (23913933871 / 100000000000)
  | .inr (.inl (true, .inr (8, false))) => (-2055831579 / 8000000000)
  | .inr (.inl (true, .inr (8, true))) => (23913933871 / 100000000000)
  | .inr (.inl (true, .inr (9, false))) => (-2055831579 / 8000000000)
  | .inr (.inl (true, .inr (9, true))) => (23913933871 / 100000000000)
  | .inr (.inl (true, .inr (10, false))) => (-2055831579 / 8000000000)
  | .inr (.inl (true, .inr (10, true))) => (23913933871 / 100000000000)
  | _ => 0

def certificate : UpperCertificate Row ℚ where
  multiplier := multipliers
  rowCap i := ((data.linearProblem.rows i).support (multipliers i)).getD 0
  residualBound := (1 / 2200000000000)

def bound : ℚ := (2087234388131585043619 / 57050102802000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : data.verifyTransportUpper certificate bound = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem payoff_pieces : ∀ h, (payout h).verifyPieces firstGrid.cell lastGrid.cell = true := by
  decide +kernel

theorem witness_gap :
    0 ≤ bound - (DufetelleMath.Examples.ArchivedSPXPrimal.February0939.Fixings03Autocall.pairLeft.price DufetelleMath.Examples.ArchivedSPXPrimal.February0939.Fixings03Autocall.contract - DufetelleMath.Examples.ArchivedSPXPrimal.February0939.Fixings03Autocall.pairRight.price DufetelleMath.Examples.ArchivedSPXPrimal.February0939.Fixings03Autocall.contract) ∧ bound - (DufetelleMath.Examples.ArchivedSPXPrimal.February0939.Fixings03Autocall.pairLeft.price DufetelleMath.Examples.ArchivedSPXPrimal.February0939.Fixings03Autocall.contract - DufetelleMath.Examples.ArchivedSPXPrimal.February0939.Fixings03Autocall.pairRight.price DufetelleMath.Examples.ArchivedSPXPrimal.February0939.Fixings03Autocall.contract) ≤ (1 / 100000 : ℚ) := by
  rw [DufetelleMath.Examples.ArchivedSPXPrimal.February0939.Fixings03Autocall.price_gap]
  decide +kernel

theorem price_bound {Ω : Type*} [MeasurableSpace Ω] (left right : FixingLaw fixing0 fixing3 Ω)
    (hcommon : left.SameMarginals right) :
    left.price contract - right.price contract ≤ (bound : ℝ) := by
  let laws := fun h : Bool => if h then right else left
  have h (h : Bool) : (laws h).SameMarginals (laws false) := by
    cases h
    · exact FixingLaw.SameMarginals.refl left
    · exact hcommon.symm
  have hbound := outerMarket_bounds_laws fixing0 fixing3 firstGrid lastGrid
    (fun (_ : Bool) => ()) payout (fun _ => false) laws h
    first_put_pieces last_put_pieces payoff_pieces accepted
  simpa [laws, payout, Fintype.sum_bool, sub_eq_add_neg, add_comm] using hbound

end Dependence

end Fixings03Autocall

namespace Fixings03Memory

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

def contract := thresholdContract .memory fixing0 fixing3

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem first_put_pieces : ∀ (i : Fin 11) j,
    (firstGrid.cell j).verifyThreshold ((fixing0.puts i).strike / fixing0.forward) = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem last_put_pieces : ∀ (i : Fin 11) j,
    (lastGrid.cell j).verifyThreshold ((fixing3.puts i).strike / fixing3.forward) = true :=
  by decide +kernel

namespace High

def payout : Unit → ThresholdPayoff := fun _ => contract

def data := outerMarket fixing0 fixing3 firstGrid.cell lastGrid.cell (fun (_ : Unit) => ()) payout

private abbrev Row := TransportRows Unit Unit (Fin 13) (Fin 14) Quote Empty

private def multipliers : Row → ℚ
  | .inl ((), .inl false) => (411691 / 400000)
  | .inl ((), .inr (.inl (⟨3, _⟩, false))) => (26382681699 / 500000000000)
  | .inl ((), .inr (.inl (⟨4, _⟩, false))) => (84087034061 / 125000000000)
  | .inl ((), .inr (.inl (⟨5, _⟩, true))) => (67269627249 / 500000000000)
  | .inl ((), .inr (.inl (⟨7, _⟩, true))) => (734491979607 / 1000000000000)
  | .inl ((), .inr (.inr (.inl ⟨2, _⟩))) => (26382681699 / 500000000000)
  | .inl ((), .inr (.inr (.inl ⟨3, _⟩))) => (-403617763493 / 500000000000)
  | .inl ((), .inr (.inr (.inl ⟨4, _⟩))) => (67269627249 / 500000000000)
  | .inl ((), .inr (.inr (.inl ⟨5, _⟩))) => (-614759145359 / 500000000000)
  | .inl ((), .inr (.inr (.inl ⟨6, _⟩))) => (734491979607 / 1000000000000)
  | .inl ((), .inr (.inr (.inr ⟨0, _⟩))) => (170481 / 78125)
  | .inl ((), .inr (.inr (.inr ⟨1, _⟩))) => (-100576774321 / 40000000000)
  | .inl ((), .inr (.inr (.inr ⟨3, _⟩))) => (-24414562963 / 125000000000)
  | .inl ((), .inr (.inr (.inr ⟨4, _⟩))) => (32552750617 / 1000000000000)
  | .inl ((), .inr (.inr (.inr ⟨6, _⟩))) => (495026311111 / 1000000000000)
  | .inr (.inl ((), .inl (2, false))) => (8973 / 312500)
  | .inr (.inl ((), .inl (2, true))) => (24371111111 / 1000000000000)
  | .inr (.inl ((), .inl (3, false))) => (24371111111 / 1000000000000)
  | .inr (.inl ((), .inl (3, true))) => (13514888889 / 1000000000000)
  | .inr (.inl ((), .inl (4, false))) => (13514888889 / 1000000000000)
  | .inr (.inl ((), .inl (4, true))) => (4829911111 / 1000000000000)
  | .inr (.inl ((), .inl (5, false))) => (34739911111 / 1000000000000)
  | .inr (.inl ((), .inl (5, true))) => (32568666667 / 1000000000000)
  | .inr (.inl ((), .inl (6, false))) => (32568666667 / 1000000000000)
  | .inr (.inl ((), .inl (6, true))) => (5428111111 / 250000000000)
  | .inr (.inl ((), .inl (7, false))) => (5428111111 / 250000000000)
  | .inr (.inl ((), .inl (7, true))) => (5428111111 / 500000000000)
  | .inr (.inl ((), .inl (8, false))) => (5428111111 / 500000000000)
  | .inr (.inl ((), .inr (0, true))) => (557478610101 / 500000000000)
  | .inr (.inl ((), .inr (1, true))) => (557478610101 / 500000000000)
  | .inr (.inl ((), .inr (2, true))) => (557478610101 / 500000000000)
  | .inr (.inl ((), .inr (3, true))) => (557478610101 / 500000000000)
  | .inr (.inl ((), .inr (4, false))) => (227343 / 400000)
  | .inr (.inl ((), .inr (4, true))) => (495026311111 / 1000000000000)
  | .inr (.inl ((), .inr (5, false))) => (227343 / 400000)
  | .inr (.inl ((), .inr (5, true))) => (495026311111 / 1000000000000)
  | .inr (.inl ((), .inr (6, false))) => (227343 / 400000)
  | .inr (.inl ((), .inr (6, true))) => (495026311111 / 1000000000000)
  | .inr (.inl ((), .inr (7, false))) => (411691 / 400000)
  | .inr (.inl ((), .inr (8, false))) => (411691 / 400000)
  | .inr (.inl ((), .inr (9, false))) => (411691 / 400000)
  | .inr (.inl ((), .inr (10, false))) => (411691 / 400000)
  | .inr (.inl ((), .inr (11, false))) => (411691 / 400000)
  | .inr (.inl ((), .inr (12, false))) => (411691 / 400000)
  | _ => 0

def certificate : UpperCertificate Row ℚ where
  multiplier := multipliers
  rowCap i := ((data.linearProblem.rows i).support (multipliers i)).getD 0
  residualBound := (1 / 1000000000000)

def bound : ℚ := (1774011122467120241931 / 1728790994000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : data.verifyTransportUpper certificate bound = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem payoff_pieces : ∀ h, (payout h).verifyPieces firstGrid.cell lastGrid.cell = true := by
  decide +kernel

theorem witness_gap :
    0 ≤ bound - (DufetelleMath.Examples.ArchivedSPXPrimal.February0939.Fixings03Memory.highLaw.price DufetelleMath.Examples.ArchivedSPXPrimal.February0939.Fixings03Memory.contract) ∧ bound - (DufetelleMath.Examples.ArchivedSPXPrimal.February0939.Fixings03Memory.highLaw.price DufetelleMath.Examples.ArchivedSPXPrimal.February0939.Fixings03Memory.contract) ≤ (1 / 100000 : ℚ) := by
  rw [DufetelleMath.Examples.ArchivedSPXPrimal.February0939.Fixings03Memory.high_price]
  decide +kernel

theorem price_bound {Ω : Type*} [MeasurableSpace Ω] (law : FixingLaw fixing0 fixing3 Ω) :
    law.price contract ≤ (bound : ℝ) := by
  have hbound := outerMarket_bounds_laws fixing0 fixing3 firstGrid lastGrid
    (fun (_ : Unit) => ()) payout (fun _ => ()) (fun _ => law) (fun _ => FixingLaw.SameMarginals.refl law)
    first_put_pieces last_put_pieces payoff_pieces accepted
  simpa [payout] using hbound

end High

namespace Low

def payout : Unit → ThresholdPayoff := fun _ => contract.scale (-1)

def data := outerMarket fixing0 fixing3 firstGrid.cell lastGrid.cell (fun (_ : Unit) => ()) payout

private abbrev Row := TransportRows Unit Unit (Fin 13) (Fin 14) Quote Empty

private def multipliers : Row → ℚ
  | .inl ((), .inl false) => (-411691 / 400000)
  | .inl ((), .inr (.inl (⟨5, _⟩, true))) => (136899 / 100000)
  | .inl ((), .inr (.inl (⟨7, _⟩, true))) => (310053679279 / 1000000000000)
  | .inl ((), .inr (.inl (⟨11, _⟩, false))) => (22941429993 / 1000000000000)
  | .inl ((), .inr (.inr (.inl ⟨3, _⟩))) => (-136899 / 100000)
  | .inl ((), .inr (.inr (.inl ⟨4, _⟩))) => (136899 / 100000)
  | .inl ((), .inr (.inr (.inl ⟨6, _⟩))) => (310053679279 / 1000000000000)
  | .inl ((), .inr (.inr (.inl ⟨9, _⟩))) => (22941429993 / 1000000000000)
  | .inl ((), .inr (.inr (.inl ⟨10, _⟩))) => (-41624388659 / 125000000000)
  | .inl ((), .inr (.inr (.inr ⟨1, _⟩))) => (-1983073111219 / 1000000000000)
  | .inl ((), .inr (.inr (.inr ⟨2, _⟩))) => (1353118806879 / 500000000000)
  | .inl ((), .inr (.inr (.inr ⟨10, _⟩))) => (310053679279 / 1000000000000)
  | .inr (.inl ((), .inl (0, false))) => (102691 / 100000)
  | .inr (.inl ((), .inl (0, true))) => (28641090909 / 200000000000)
  | .inr (.inl ((), .inl (1, false))) => (28641090909 / 200000000000)
  | .inr (.inl ((), .inl (1, true))) => (12961 / 100000)
  | .inr (.inl ((), .inl (2, false))) => (63916823681 / 1000000000000)
  | .inr (.inl ((), .inl (2, true))) => (15299239711 / 250000000000)
  | .inr (.inl ((), .inl (3, false))) => (15299239711 / 250000000000)
  | .inr (.inl ((), .inl (3, true))) => (217589187 / 4000000000)
  | .inr (.inl ((), .inl (4, false))) => (217589187 / 4000000000)
  | .inr (.inl ((), .inl (4, true))) => (1958302683 / 40000000000)
  | .inr (.inl ((), .inl (5, false))) => (1958302683 / 40000000000)
  | .inr (.inl ((), .inl (5, true))) => (1487426083 / 31250000000)
  | .inr (.inl ((), .inl (6, false))) => (1487426083 / 31250000000)
  | .inr (.inl ((), .inl (6, true))) => (40797972563 / 1000000000000)
  | .inr (.inl ((), .inl (7, false))) => (40797972563 / 1000000000000)
  | .inr (.inl ((), .inl (7, true))) => (33998310469 / 1000000000000)
  | .inr (.inl ((), .inl (8, false))) => (33998310469 / 1000000000000)
  | .inr (.inl ((), .inl (8, true))) => (217589187 / 8000000000)
  | .inr (.inl ((), .inl (9, false))) => (217589187 / 8000000000)
  | .inr (.inl ((), .inl (9, true))) => (20398986281 / 1000000000000)
  | .inr (.inl ((), .inl (10, false))) => (20398986281 / 1000000000000)
  | .inr (.inl ((), .inl (10, true))) => (3399831047 / 250000000000)
  | .inr (.inl ((), .inl (11, false))) => (3399831047 / 250000000000)
  | .inr (.inl ((), .inl (11, true))) => (3399831047 / 500000000000)
  | .inr (.inl ((), .inl (12, false))) => (3399831047 / 500000000000)
  | .inr (.inl ((), .inr (0, false))) => (-102691 / 100000)
  | .inr (.inl ((), .inr (1, false))) => (-102691 / 100000)
  | .inr (.inl ((), .inr (2, false))) => (-102691 / 100000)
  | .inr (.inl ((), .inr (3, false))) => (-102691 / 100000)
  | .inr (.inl ((), .inr (4, false))) => (-102691 / 100000)
  | .inr (.inl ((), .inr (5, false))) => (-84551 / 80000)
  | .inr (.inl ((), .inr (6, false))) => (-84551 / 80000)
  | .inr (.inl ((), .inr (7, false))) => (-681205471297 / 500000000000)
  | .inr (.inl ((), .inr (7, true))) => (310053679279 / 1000000000000)
  | .inr (.inl ((), .inr (8, false))) => (-681205471297 / 500000000000)
  | .inr (.inl ((), .inr (8, true))) => (310053679279 / 1000000000000)
  | .inr (.inl ((), .inr (9, false))) => (-681205471297 / 500000000000)
  | .inr (.inl ((), .inr (9, true))) => (310053679279 / 1000000000000)
  | .inr (.inl ((), .inr (10, false))) => (-681205471297 / 500000000000)
  | .inr (.inl ((), .inr (10, true))) => (310053679279 / 1000000000000)
  | .inr (.inl ((), .inr (11, false))) => (-681205471297 / 500000000000)
  | .inr (.inl ((), .inr (11, true))) => (310053679279 / 1000000000000)
  | .inr (.inl ((), .inr (12, false))) => (-411691 / 400000)
  | _ => 0

def certificate : UpperCertificate Row ℚ where
  multiplier := multipliers
  rowCap i := ((data.linearProblem.rows i).support (multipliers i)).getD 0
  residualBound := (63957 / 113654000000000000)

def bound : ℚ := (-5124678366004230994211 / 5186372982000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : data.verifyTransportUpper certificate bound = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem payoff_pieces : ∀ h, (payout h).verifyPieces firstGrid.cell lastGrid.cell = true := by
  decide +kernel

theorem witness_gap :
    0 ≤ bound - (-DufetelleMath.Examples.ArchivedSPXPrimal.February0939.Fixings03Memory.lowLaw.price DufetelleMath.Examples.ArchivedSPXPrimal.February0939.Fixings03Memory.contract) ∧ bound - (-DufetelleMath.Examples.ArchivedSPXPrimal.February0939.Fixings03Memory.lowLaw.price DufetelleMath.Examples.ArchivedSPXPrimal.February0939.Fixings03Memory.contract) ≤ (1 / 100000 : ℚ) := by
  rw [DufetelleMath.Examples.ArchivedSPXPrimal.February0939.Fixings03Memory.low_price]
  decide +kernel

theorem price_bound {Ω : Type*} [MeasurableSpace Ω] (law : FixingLaw fixing0 fixing3 Ω) :
    -law.price contract ≤ (bound : ℝ) := by
  have hbound := outerMarket_bounds_laws fixing0 fixing3 firstGrid lastGrid
    (fun (_ : Unit) => ()) payout (fun _ => ()) (fun _ => law) (fun _ => FixingLaw.SameMarginals.refl law)
    first_put_pieces last_put_pieces payoff_pieces accepted
  simpa [payout] using hbound

end Low

namespace Dependence

def payout : Bool → ThresholdPayoff := fun h => if h then contract.scale (-1) else contract

def data := outerMarket fixing0 fixing3 firstGrid.cell lastGrid.cell (fun (_ : Bool) => ()) payout

private abbrev Row := TransportRows Unit Bool (Fin 13) (Fin 14) Quote Empty

private def multipliers : Row → ℚ
  | .inl ((), .inr (.inl (⟨4, _⟩, false))) => (55578524817 / 125000000000)
  | .inl ((), .inr (.inl (⟨5, _⟩, true))) => (237231753609 / 200000000000)
  | .inl ((), .inr (.inl (⟨11, _⟩, false))) => (15352664257 / 1000000000000)
  | .inl ((), .inr (.inr (.inl ⟨3, _⟩))) => (-1273143414061 / 1000000000000)
  | .inl ((), .inr (.inr (.inl ⟨4, _⟩))) => (237231753609 / 200000000000)
  | .inl ((), .inr (.inr (.inl ⟨5, _⟩))) => (-97291270483 / 125000000000)
  | .inl ((), .inr (.inr (.inl ⟨9, _⟩))) => (15352664257 / 1000000000000)
  | .inl ((), .inr (.inr (.inl ⟨10, _⟩))) => (-55711022739 / 250000000000)
  | .inl ((), .inr (.inr (.inr ⟨1, _⟩))) => (334168217573 / 500000000000)
  | .inl ((), .inr (.inr (.inr ⟨3, _⟩))) => (-43939963997 / 40000000000)
  | .inl ((), .inr (.inr (.inr ⟨4, _⟩))) => (183083183321 / 1000000000000)
  | .inl ((), .inr (.inr (.inr ⟨5, _⟩))) => (679567547 / 7812500000)
  | .inl ((), .inr (.inr (.inr ⟨6, _⟩))) => (492910795281 / 500000000000)
  | .inl ((), .inr (.inr (.inr ⟨10, _⟩))) => (103745713349 / 500000000000)
  | .inr (.inl (false, .inl (0, false))) => (411691 / 400000)
  | .inr (.inl (false, .inl (0, true))) => (411691 / 400000)
  | .inr (.inl (false, .inl (1, false))) => (411691 / 400000)
  | .inr (.inl (false, .inl (1, true))) => (411691 / 400000)
  | .inr (.inl (false, .inl (2, false))) => (1116063639143 / 1000000000000)
  | .inr (.inl (false, .inl (2, true))) => (138426972123 / 125000000000)
  | .inr (.inl (false, .inl (3, false))) => (138426972123 / 125000000000)
  | .inr (.inl (false, .inl (3, true))) => (1085796121587 / 1000000000000)
  | .inr (.inl (false, .inl (4, false))) => (1085796121587 / 1000000000000)
  | .inr (.inl (false, .inl (4, true))) => (106850039727 / 100000000000)
  | .inr (.inl (false, .inl (5, false))) => (1102607172627 / 1000000000000)
  | .inr (.inl (false, .inl (5, true))) => (219580343303 / 200000000000)
  | .inr (.inl (false, .inl (6, false))) => (219580343303 / 200000000000)
  | .inr (.inl (false, .inl (6, true))) => (268593608989 / 250000000000)
  | .inr (.inl (false, .inl (7, false))) => (268593608989 / 250000000000)
  | .inr (.inl (false, .inl (7, true))) => (1050847155397 / 1000000000000)
  | .inr (.inl (false, .inl (8, false))) => (1050847155397 / 1000000000000)
  | .inr (.inl (false, .inl (8, true))) => (411691 / 400000)
  | .inr (.inl (false, .inl (9, false))) => (411691 / 400000)
  | .inr (.inl (false, .inl (9, true))) => (411691 / 400000)
  | .inr (.inl (false, .inl (10, false))) => (411691 / 400000)
  | .inr (.inl (false, .inl (10, true))) => (411691 / 400000)
  | .inr (.inl (false, .inl (11, false))) => (411691 / 400000)
  | .inr (.inl (false, .inl (11, true))) => (411691 / 400000)
  | .inr (.inl (false, .inl (12, false))) => (411691 / 400000)
  | .inr (.inl (false, .inl (12, true))) => (411691 / 400000)
  | .inr (.inl (false, .inl (13, false))) => (411691 / 400000)
  | .inr (.inl (false, .inr (0, false))) => (-411691 / 400000)
  | .inr (.inl (false, .inr (0, true))) => (536403118289 / 500000000000)
  | .inr (.inl (false, .inr (1, false))) => (-411691 / 400000)
  | .inr (.inl (false, .inr (1, true))) => (536403118289 / 500000000000)
  | .inr (.inl (false, .inr (2, false))) => (-411691 / 400000)
  | .inr (.inl (false, .inr (2, true))) => (536403118289 / 500000000000)
  | .inr (.inl (false, .inr (3, false))) => (-411691 / 400000)
  | .inr (.inl (false, .inr (3, true))) => (536403118289 / 500000000000)
  | .inr (.inl (false, .inr (4, false))) => (-148068588769 / 250000000000)
  | .inr (.inl (false, .inr (4, true))) => (314089019021 / 500000000000)
  | .inr (.inl (false, .inr (5, false))) => (-945224492859 / 1000000000000)
  | .inr (.inl (false, .inr (5, true))) => (492910795281 / 500000000000)
  | .inr (.inl (false, .inr (6, false))) => (-945224492859 / 1000000000000)
  | .inr (.inl (false, .inr (6, true))) => (492910795281 / 500000000000)
  | .inr (.inl (true, .inl (0, false))) => (-927 / 400000)
  | .inr (.inl (true, .inl (0, true))) => (-177204409091 / 200000000000)
  | .inr (.inl (true, .inl (1, false))) => (-177204409091 / 200000000000)
  | .inr (.inl (true, .inl (1, true))) => (-359847 / 400000)
  | .inr (.inl (true, .inl (2, false))) => (-986453639143 / 1000000000000)
  | .inr (.inl (true, .inl (2, true))) => (-246717353337 / 250000000000)
  | .inr (.inl (true, .inl (3, false))) => (-246717353337 / 250000000000)
  | .inr (.inl (true, .inl (3, true))) => (-973251832261 / 1000000000000)
  | .inr (.inl (true, .inl (4, false))) => (-973251832261 / 1000000000000)
  | .inr (.inl (true, .inl (4, true))) => (-962357767391 / 1000000000000)
  | .inr (.inl (true, .inl (5, false))) => (-249116135687 / 250000000000)
  | .inr (.inl (true, .inl (5, true))) => (-498687312447 / 500000000000)
  | .inr (.inl (true, .inl (6, false))) => (-498687312447 / 500000000000)
  | .inr (.inl (true, .inl (6, true))) => (-1001925035623 / 1000000000000)
  | .inr (.inl (true, .inl (7, false))) => (-1001925035623 / 1000000000000)
  | .inr (.inl (true, .inl (7, true))) => (-1006475446353 / 1000000000000)
  | .inr (.inl (true, .inl (8, false))) => (-1006475446353 / 1000000000000)
  | .inr (.inl (true, .inl (8, true))) => (-505512928541 / 500000000000)
  | .inr (.inl (true, .inl (9, false))) => (-505512928541 / 500000000000)
  | .inr (.inl (true, .inl (9, true))) => (-253894066953 / 250000000000)
  | .inr (.inl (true, .inl (10, false))) => (-253894066953 / 250000000000)
  | .inr (.inl (true, .inl (10, true))) => (-1020126678541 / 1000000000000)
  | .inr (.inl (true, .inl (11, false))) => (-1020126678541 / 1000000000000)
  | .inr (.inl (true, .inl (11, true))) => (-1024677089271 / 1000000000000)
  | .inr (.inl (true, .inl (12, false))) => (-1024677089271 / 1000000000000)
  | .inr (.inl (true, .inl (12, true))) => (-411691 / 400000)
  | .inr (.inl (true, .inl (13, false))) => (-411691 / 400000)
  | .inr (.inl (true, .inr (0, false))) => (927 / 400000)
  | .inr (.inl (true, .inr (1, false))) => (927 / 400000)
  | .inr (.inl (true, .inr (2, false))) => (927 / 400000)
  | .inr (.inl (true, .inr (3, false))) => (927 / 400000)
  | .inr (.inl (true, .inr (4, false))) => (-1383 / 50000)
  | .inr (.inl (true, .inr (5, false))) => (-1383 / 50000)
  | .inr (.inl (true, .inr (6, false))) => (-1383 / 50000)
  | .inr (.inl (true, .inr (7, false))) => (-222970125743 / 1000000000000)
  | .inr (.inl (true, .inr (7, true))) => (103745713349 / 500000000000)
  | .inr (.inl (true, .inr (8, false))) => (-222970125743 / 1000000000000)
  | .inr (.inl (true, .inr (8, true))) => (103745713349 / 500000000000)
  | .inr (.inl (true, .inr (9, false))) => (-222970125743 / 1000000000000)
  | .inr (.inl (true, .inr (9, true))) => (103745713349 / 500000000000)
  | .inr (.inl (true, .inr (10, false))) => (-222970125743 / 1000000000000)
  | .inr (.inl (true, .inr (10, true))) => (103745713349 / 500000000000)
  | .inr (.inl (true, .inr (11, false))) => (-222970125743 / 1000000000000)
  | .inr (.inl (true, .inr (11, true))) => (103745713349 / 500000000000)
  | _ => 0

def certificate : UpperCertificate Row ℚ where
  multiplier := multipliers
  rowCap i := ((data.linearProblem.rows i).support (multipliers i)).getD 0
  residualBound := (219521 / 130380000000000000)

def bound : ℚ := (1688759071177521493667 / 51863729820000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : data.verifyTransportUpper certificate bound = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem payoff_pieces : ∀ h, (payout h).verifyPieces firstGrid.cell lastGrid.cell = true := by
  decide +kernel

theorem witness_gap :
    0 ≤ bound - (DufetelleMath.Examples.ArchivedSPXPrimal.February0939.Fixings03Memory.pairLeft.price DufetelleMath.Examples.ArchivedSPXPrimal.February0939.Fixings03Memory.contract - DufetelleMath.Examples.ArchivedSPXPrimal.February0939.Fixings03Memory.pairRight.price DufetelleMath.Examples.ArchivedSPXPrimal.February0939.Fixings03Memory.contract) ∧ bound - (DufetelleMath.Examples.ArchivedSPXPrimal.February0939.Fixings03Memory.pairLeft.price DufetelleMath.Examples.ArchivedSPXPrimal.February0939.Fixings03Memory.contract - DufetelleMath.Examples.ArchivedSPXPrimal.February0939.Fixings03Memory.pairRight.price DufetelleMath.Examples.ArchivedSPXPrimal.February0939.Fixings03Memory.contract) ≤ (1 / 100000 : ℚ) := by
  rw [DufetelleMath.Examples.ArchivedSPXPrimal.February0939.Fixings03Memory.price_gap]
  decide +kernel

theorem price_bound {Ω : Type*} [MeasurableSpace Ω] (left right : FixingLaw fixing0 fixing3 Ω)
    (hcommon : left.SameMarginals right) :
    left.price contract - right.price contract ≤ (bound : ℝ) := by
  let laws := fun h : Bool => if h then right else left
  have h (h : Bool) : (laws h).SameMarginals (laws false) := by
    cases h
    · exact FixingLaw.SameMarginals.refl left
    · exact hcommon.symm
  have hbound := outerMarket_bounds_laws fixing0 fixing3 firstGrid lastGrid
    (fun (_ : Bool) => ()) payout (fun _ => false) laws h
    first_put_pieces last_put_pieces payoff_pieces accepted
  simpa [laws, payout, Fintype.sum_bool, sub_eq_add_neg, add_comm] using hbound

end Dependence

end Fixings03Memory

namespace Fixings12Autocall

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

def contract := thresholdContract .autocall fixing1 fixing2

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem first_put_pieces : ∀ (i : Fin 11) j,
    (firstGrid.cell j).verifyThreshold ((fixing1.puts i).strike / fixing1.forward) = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem last_put_pieces : ∀ (i : Fin 11) j,
    (lastGrid.cell j).verifyThreshold ((fixing2.puts i).strike / fixing2.forward) = true :=
  by decide +kernel

namespace High

def payout : Unit → ThresholdPayoff := fun _ => contract

def data := outerMarket fixing1 fixing2 firstGrid.cell lastGrid.cell (fun (_ : Unit) => ()) payout

private abbrev Row := TransportRows Unit Unit (Fin 12) (Fin 13) Quote Empty

private def multipliers : Row → ℚ
  | .inl ((), .inl false) => (16237 / 15625)
  | .inl ((), .inr (.inl (⟨6, _⟩, true))) => (417983 / 625000)
  | .inl ((), .inr (.inr (.inl ⟨5, _⟩))) => (-17621 / 10000)
  | .inl ((), .inr (.inr (.inl ⟨6, _⟩))) => (417983 / 625000)
  | .inl ((), .inr (.inr (.inr ⟨0, _⟩))) => (12299931 / 1250000)
  | .inl ((), .inr (.inr (.inr ⟨1, _⟩))) => (-9566613 / 625000)
  | .inl ((), .inr (.inr (.inr ⟨2, _⟩))) => (1366659 / 312500)
  | .inl ((), .inr (.inr (.inr ⟨6, _⟩))) => (1366659 / 1250000)
  | .inr (.inl ((), .inl (2, false))) => (404433 / 3125000)
  | .inr (.inl ((), .inl (2, true))) => (14979 / 125000)
  | .inr (.inl ((), .inl (3, false))) => (14979 / 125000)
  | .inr (.inl ((), .inl (3, true))) => (14979 / 156250)
  | .inr (.inl ((), .inl (4, false))) => (14979 / 156250)
  | .inr (.inl ((), .inl (4, true))) => (44937 / 625000)
  | .inr (.inl ((), .inl (5, false))) => (44937 / 625000)
  | .inr (.inl ((), .inl (5, true))) => (14979 / 312500)
  | .inr (.inl ((), .inl (6, false))) => (14979 / 312500)
  | .inr (.inl ((), .inl (6, true))) => (14979 / 625000)
  | .inr (.inl ((), .inl (7, false))) => (14979 / 625000)
  | .inr (.inl ((), .inr (0, true))) => (1366659 / 1250000)
  | .inr (.inl ((), .inr (1, true))) => (1366659 / 1250000)
  | .inr (.inl ((), .inr (2, true))) => (1366659 / 1250000)
  | .inr (.inl ((), .inr (3, true))) => (1366659 / 1250000)
  | .inr (.inl ((), .inr (4, true))) => (1366659 / 1250000)
  | .inr (.inl ((), .inr (5, true))) => (1366659 / 1250000)
  | .inr (.inl ((), .inr (6, false))) => (16237 / 15625)
  | .inr (.inl ((), .inr (7, false))) => (16237 / 15625)
  | .inr (.inl ((), .inr (8, false))) => (16237 / 15625)
  | .inr (.inl ((), .inr (9, false))) => (16237 / 15625)
  | .inr (.inl ((), .inr (10, false))) => (16237 / 15625)
  | .inr (.inl ((), .inr (11, false))) => (16237 / 15625)
  | _ => 0

def certificate : UpperCertificate Row ℚ where
  multiplier := multipliers
  rowCap i := ((data.linearProblem.rows i).support (multipliers i)).getD 0
  residualBound := 0

def bound : ℚ := (2360810373 / 2280655000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : data.verifyTransportUpper certificate bound = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem payoff_pieces : ∀ h, (payout h).verifyPieces firstGrid.cell lastGrid.cell = true := by
  decide +kernel

theorem witness_gap :
    0 ≤ bound - (DufetelleMath.Examples.ArchivedSPXPrimal.February0939.Fixings12Autocall.highLaw.price DufetelleMath.Examples.ArchivedSPXPrimal.February0939.Fixings12Autocall.contract) ∧ bound - (DufetelleMath.Examples.ArchivedSPXPrimal.February0939.Fixings12Autocall.highLaw.price DufetelleMath.Examples.ArchivedSPXPrimal.February0939.Fixings12Autocall.contract) ≤ (1 / 100000 : ℚ) := by
  rw [DufetelleMath.Examples.ArchivedSPXPrimal.February0939.Fixings12Autocall.high_price]
  decide +kernel

theorem price_bound {Ω : Type*} [MeasurableSpace Ω] (law : FixingLaw fixing1 fixing2 Ω) :
    law.price contract ≤ (bound : ℝ) := by
  have hbound := outerMarket_bounds_laws fixing1 fixing2 firstGrid lastGrid
    (fun (_ : Unit) => ()) payout (fun _ => ()) (fun _ => law) (fun _ => FixingLaw.SameMarginals.refl law)
    first_put_pieces last_put_pieces payoff_pieces accepted
  simpa [payout] using hbound

end High

namespace Low

def payout : Unit → ThresholdPayoff := fun _ => contract.scale (-1)

def data := outerMarket fixing1 fixing2 firstGrid.cell lastGrid.cell (fun (_ : Unit) => ()) payout

private abbrev Row := TransportRows Unit Unit (Fin 12) (Fin 13) Quote Empty

private def multipliers : Row → ℚ
  | .inl ((), .inl false) => (-16237 / 15625)
  | .inl ((), .inr (.inl (⟨5, _⟩, false))) => (1794943046437 / 1000000000000)
  | .inl ((), .inr (.inr (.inl ⟨4, _⟩))) => (1794943046437 / 1000000000000)
  | .inl ((), .inr (.inr (.inl ⟨5, _⟩))) => (-1794943046437 / 1000000000000)
  | .inl ((), .inr (.inr (.inr ⟨1, _⟩))) => (-3375233590909 / 500000000000)
  | .inl ((), .inr (.inr (.inr ⟨2, _⟩))) => (7785814909091 / 1000000000000)
  | .inr (.inl ((), .inl (0, false))) => (134811 / 125000)
  | .inr (.inl ((), .inl (0, true))) => (193365272727 / 1000000000000)
  | .inr (.inl ((), .inl (1, false))) => (193365272727 / 1000000000000)
  | .inr (.inl ((), .inl (1, true))) => (44937 / 250000)
  | .inr (.inl ((), .inr (0, false))) => (-134811 / 125000)
  | .inr (.inl ((), .inr (1, false))) => (-134811 / 125000)
  | .inr (.inl ((), .inr (2, false))) => (-134811 / 125000)
  | .inr (.inl ((), .inr (3, false))) => (-134811 / 125000)
  | .inr (.inl ((), .inr (4, false))) => (-134811 / 125000)
  | .inr (.inl ((), .inr (5, false))) => (-134811 / 125000)
  | .inr (.inl ((), .inr (6, false))) => (-16237 / 15625)
  | .inr (.inl ((), .inr (7, false))) => (-16237 / 15625)
  | .inr (.inl ((), .inr (8, false))) => (-16237 / 15625)
  | .inr (.inl ((), .inr (9, false))) => (-16237 / 15625)
  | .inr (.inl ((), .inr (10, false))) => (-16237 / 15625)
  | .inr (.inl ((), .inr (11, false))) => (-16237 / 15625)
  | _ => 0

def certificate : UpperCertificate Row ℚ where
  multiplier := multipliers
  rowCap i := ((data.linearProblem.rows i).support (multipliers i)).getD 0
  residualBound := (3 / 11000000000000)

def bound : ℚ := (-22162912255466911839709 / 21977983652625000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : data.verifyTransportUpper certificate bound = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem payoff_pieces : ∀ h, (payout h).verifyPieces firstGrid.cell lastGrid.cell = true := by
  decide +kernel

theorem witness_gap :
    0 ≤ bound - (-DufetelleMath.Examples.ArchivedSPXPrimal.February0939.Fixings12Autocall.lowLaw.price DufetelleMath.Examples.ArchivedSPXPrimal.February0939.Fixings12Autocall.contract) ∧ bound - (-DufetelleMath.Examples.ArchivedSPXPrimal.February0939.Fixings12Autocall.lowLaw.price DufetelleMath.Examples.ArchivedSPXPrimal.February0939.Fixings12Autocall.contract) ≤ (1 / 100000 : ℚ) := by
  rw [DufetelleMath.Examples.ArchivedSPXPrimal.February0939.Fixings12Autocall.low_price]
  decide +kernel

theorem price_bound {Ω : Type*} [MeasurableSpace Ω] (law : FixingLaw fixing1 fixing2 Ω) :
    -law.price contract ≤ (bound : ℝ) := by
  have hbound := outerMarket_bounds_laws fixing1 fixing2 firstGrid lastGrid
    (fun (_ : Unit) => ()) payout (fun _ => ()) (fun _ => law) (fun _ => FixingLaw.SameMarginals.refl law)
    first_put_pieces last_put_pieces payoff_pieces accepted
  simpa [payout] using hbound

end Low

namespace Dependence

def payout : Bool → ThresholdPayoff := fun h => if h then contract.scale (-1) else contract

def data := outerMarket fixing1 fixing2 firstGrid.cell lastGrid.cell (fun (_ : Bool) => ()) payout

private abbrev Row := TransportRows Unit Bool (Fin 12) (Fin 13) Quote Empty

private def multipliers : Row → ℚ
  | .inl ((), .inr (.inl (⟨5, _⟩, false))) => (51819028823 / 1000000000000)
  | .inl ((), .inr (.inr (.inl ⟨4, _⟩))) => (51819028823 / 1000000000000)
  | .inl ((), .inr (.inr (.inl ⟨5, _⟩))) => (-7093951391 / 3906250000)
  | .inl ((), .inr (.inr (.inr ⟨0, _⟩))) => (455553 / 625000)
  | .inl ((), .inr (.inr (.inr ⟨1, _⟩))) => (-455553 / 312500)
  | .inl ((), .inr (.inr (.inr ⟨2, _⟩))) => (455553 / 625000)
  | .inl ((), .inr (.inr (.inr ⟨5, _⟩))) => (1764232527273 / 1000000000000)
  | .inr (.inl (false, .inl (0, false))) => (519467 / 312500)
  | .inr (.inl (false, .inl (0, true))) => (16237 / 15625)
  | .inr (.inl (false, .inl (1, false))) => (16237 / 15625)
  | .inr (.inl (false, .inl (1, true))) => (16237 / 15625)
  | .inr (.inl (false, .inl (2, false))) => (7558309 / 6250000)
  | .inr (.inl (false, .inl (2, true))) => (596930109091 / 500000000000)
  | .inr (.inl (false, .inl (3, false))) => (596930109091 / 500000000000)
  | .inr (.inl (false, .inl (3, true))) => (288796790909 / 250000000000)
  | .inr (.inl (false, .inl (4, false))) => (288796790909 / 250000000000)
  | .inr (.inl (false, .inl (4, true))) => (1116514109091 / 1000000000000)
  | .inr (.inl (false, .inl (5, false))) => (1116514109091 / 1000000000000)
  | .inr (.inl (false, .inl (5, true))) => (215568210909 / 200000000000)
  | .inr (.inl (false, .inl (6, false))) => (215568210909 / 200000000000)
  | .inr (.inl (false, .inl (6, true))) => (16237 / 15625)
  | .inr (.inl (false, .inl (7, false))) => (16237 / 15625)
  | .inr (.inl (false, .inl (7, true))) => (16237 / 15625)
  | .inr (.inl (false, .inl (8, false))) => (16237 / 15625)
  | .inr (.inl (false, .inl (8, true))) => (16237 / 15625)
  | .inr (.inl (false, .inl (9, false))) => (16237 / 15625)
  | .inr (.inl (false, .inl (9, true))) => (16237 / 15625)
  | .inr (.inl (false, .inl (10, false))) => (16237 / 15625)
  | .inr (.inl (false, .inl (10, true))) => (16237 / 15625)
  | .inr (.inl (false, .inl (11, false))) => (16237 / 15625)
  | .inr (.inl (false, .inl (11, true))) => (16237 / 15625)
  | .inr (.inl (false, .inl (12, false))) => (16237 / 15625)
  | .inr (.inl (false, .inr (0, false))) => (-519467 / 312500)
  | .inr (.inl (false, .inr (0, true))) => (1764232527273 / 1000000000000)
  | .inr (.inl (false, .inr (1, false))) => (-519467 / 312500)
  | .inr (.inl (false, .inr (1, true))) => (1764232527273 / 1000000000000)
  | .inr (.inl (false, .inr (2, false))) => (-519467 / 312500)
  | .inr (.inl (false, .inr (2, true))) => (1764232527273 / 1000000000000)
  | .inr (.inl (false, .inr (3, false))) => (-519467 / 312500)
  | .inr (.inl (false, .inr (3, true))) => (1764232527273 / 1000000000000)
  | .inr (.inl (false, .inr (4, false))) => (-519467 / 312500)
  | .inr (.inl (false, .inr (4, true))) => (1764232527273 / 1000000000000)
  | .inr (.inl (false, .inr (5, false))) => (-519467 / 312500)
  | .inr (.inl (false, .inr (5, true))) => (1764232527273 / 1000000000000)
  | .inr (.inl (true, .inl (0, false))) => (983 / 25000)
  | .inr (.inl (true, .inl (0, true))) => (-845802727273 / 1000000000000)
  | .inr (.inl (true, .inl (1, false))) => (-845802727273 / 1000000000000)
  | .inr (.inl (true, .inl (1, true))) => (-42971 / 50000)
  | .inr (.inl (true, .inl (2, false))) => (-16237 / 15625)
  | .inr (.inl (true, .inl (2, true))) => (-319747 / 312500)
  | .inr (.inl (true, .inl (3, false))) => (-319747 / 312500)
  | .inr (.inl (true, .inl (3, true))) => (-16237 / 15625)
  | .inr (.inl (true, .inl (4, false))) => (-16237 / 15625)
  | .inr (.inl (true, .inl (4, true))) => (-16237 / 15625)
  | .inr (.inl (true, .inl (5, false))) => (-16237 / 15625)
  | .inr (.inl (true, .inl (5, true))) => (-16237 / 15625)
  | .inr (.inl (true, .inl (6, false))) => (-16237 / 15625)
  | .inr (.inl (true, .inl (6, true))) => (-16237 / 15625)
  | .inr (.inl (true, .inl (7, false))) => (-16237 / 15625)
  | .inr (.inl (true, .inl (7, true))) => (-16237 / 15625)
  | .inr (.inl (true, .inl (8, false))) => (-16237 / 15625)
  | .inr (.inl (true, .inl (8, true))) => (-16237 / 15625)
  | .inr (.inl (true, .inl (9, false))) => (-16237 / 15625)
  | .inr (.inl (true, .inl (9, true))) => (-16237 / 15625)
  | .inr (.inl (true, .inl (10, false))) => (-16237 / 15625)
  | .inr (.inl (true, .inl (10, true))) => (-16237 / 15625)
  | .inr (.inl (true, .inl (11, false))) => (-16237 / 15625)
  | .inr (.inl (true, .inl (11, true))) => (-16237 / 15625)
  | .inr (.inl (true, .inl (12, false))) => (-16237 / 15625)
  | .inr (.inl (true, .inr (0, false))) => (-983 / 25000)
  | .inr (.inl (true, .inr (1, false))) => (-983 / 25000)
  | .inr (.inl (true, .inr (2, false))) => (-983 / 25000)
  | .inr (.inl (true, .inr (3, false))) => (-983 / 25000)
  | .inr (.inl (true, .inr (4, false))) => (-983 / 25000)
  | .inr (.inl (true, .inr (5, false))) => (-983 / 25000)
  | _ => 0

def certificate : UpperCertificate Row ℚ where
  multiplier := multipliers
  rowCap i := ((data.linearProblem.rows i).support (multipliers i)).getD 0
  residualBound := (3 / 11000000000000)

def bound : ℚ := (405325459754839583363 / 27210836903250000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : data.verifyTransportUpper certificate bound = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem payoff_pieces : ∀ h, (payout h).verifyPieces firstGrid.cell lastGrid.cell = true := by
  decide +kernel

theorem witness_gap :
    0 ≤ bound - (DufetelleMath.Examples.ArchivedSPXPrimal.February0939.Fixings12Autocall.pairLeft.price DufetelleMath.Examples.ArchivedSPXPrimal.February0939.Fixings12Autocall.contract - DufetelleMath.Examples.ArchivedSPXPrimal.February0939.Fixings12Autocall.pairRight.price DufetelleMath.Examples.ArchivedSPXPrimal.February0939.Fixings12Autocall.contract) ∧ bound - (DufetelleMath.Examples.ArchivedSPXPrimal.February0939.Fixings12Autocall.pairLeft.price DufetelleMath.Examples.ArchivedSPXPrimal.February0939.Fixings12Autocall.contract - DufetelleMath.Examples.ArchivedSPXPrimal.February0939.Fixings12Autocall.pairRight.price DufetelleMath.Examples.ArchivedSPXPrimal.February0939.Fixings12Autocall.contract) ≤ (1 / 100000 : ℚ) := by
  rw [DufetelleMath.Examples.ArchivedSPXPrimal.February0939.Fixings12Autocall.price_gap]
  decide +kernel

theorem price_bound {Ω : Type*} [MeasurableSpace Ω] (left right : FixingLaw fixing1 fixing2 Ω)
    (hcommon : left.SameMarginals right) :
    left.price contract - right.price contract ≤ (bound : ℝ) := by
  let laws := fun h : Bool => if h then right else left
  have h (h : Bool) : (laws h).SameMarginals (laws false) := by
    cases h
    · exact FixingLaw.SameMarginals.refl left
    · exact hcommon.symm
  have hbound := outerMarket_bounds_laws fixing1 fixing2 firstGrid lastGrid
    (fun (_ : Bool) => ()) payout (fun _ => false) laws h
    first_put_pieces last_put_pieces payoff_pieces accepted
  simpa [laws, payout, Fintype.sum_bool, sub_eq_add_neg, add_comm] using hbound

end Dependence

end Fixings12Autocall

namespace Fixings12Memory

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

def contract := thresholdContract .memory fixing1 fixing2

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem first_put_pieces : ∀ (i : Fin 11) j,
    (firstGrid.cell j).verifyThreshold ((fixing1.puts i).strike / fixing1.forward) = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem last_put_pieces : ∀ (i : Fin 11) j,
    (lastGrid.cell j).verifyThreshold ((fixing2.puts i).strike / fixing2.forward) = true :=
  by decide +kernel

namespace High

def payout : Unit → ThresholdPayoff := fun _ => contract

def data := outerMarket fixing1 fixing2 firstGrid.cell lastGrid.cell (fun (_ : Unit) => ()) payout

private abbrev Row := TransportRows Unit Unit (Fin 13) (Fin 14) Quote Empty

private def multipliers : Row → ℚ
  | .inl ((), .inl false) => (128647 / 125000)
  | .inl ((), .inr (.inl (⟨3, _⟩, false))) => (309193704243 / 500000000000)
  | .inl ((), .inr (.inl (⟨4, _⟩, false))) => (1020345937897 / 1000000000000)
  | .inl ((), .inr (.inl (⟨5, _⟩, true))) => (204069187579 / 1000000000000)
  | .inl ((), .inr (.inl (⟨7, _⟩, true))) => (630497997377 / 1000000000000)
  | .inl ((), .inr (.inr (.inl ⟨2, _⟩))) => (309193704243 / 500000000000)
  | .inl ((), .inr (.inr (.inl ⟨3, _⟩))) => (-1224415125477 / 1000000000000)
  | .inl ((), .inr (.inr (.inl ⟨4, _⟩))) => (204069187579 / 1000000000000)
  | .inl ((), .inr (.inr (.inl ⟨5, _⟩))) => (-659742345747 / 500000000000)
  | .inl ((), .inr (.inr (.inl ⟨6, _⟩))) => (630497997377 / 1000000000000)
  | .inl ((), .inr (.inr (.inr ⟨0, _⟩))) => (3923115247059 / 1000000000000)
  | .inl ((), .inr (.inr (.inr ⟨1, _⟩))) => (-4609786130719 / 1000000000000)
  | .inl ((), .inr (.inr (.inr ⟨3, _⟩))) => (-485129207843 / 1000000000000)
  | .inl ((), .inr (.inr (.inr ⟨4, _⟩))) => (241406698693 / 500000000000)
  | .inl ((), .inr (.inr (.inr ⟨6, _⟩))) => (344493347059 / 500000000000)
  | .inr (.inl ((), .inl (2, false))) => (12899562353 / 250000000000)
  | .inr (.inl ((), .inl (2, true))) => (5694630719 / 125000000000)
  | .inr (.inl ((), .inl (3, false))) => (5694630719 / 125000000000)
  | .inr (.inl ((), .inl (3, true))) => (30454036601 / 1000000000000)
  | .inr (.inl ((), .inl (4, false))) => (30454036601 / 1000000000000)
  | .inr (.inl ((), .inl (4, true))) => (18371629281 / 1000000000000)
  | .inr (.inl ((), .inl (5, false))) => (29451520523 / 500000000000)
  | .inr (.inl ((), .inl (5, true))) => (27060101961 / 500000000000)
  | .inr (.inl ((), .inl (6, false))) => (27060101961 / 500000000000)
  | .inr (.inl ((), .inl (6, true))) => (30206018301 / 1000000000000)
  | .inr (.inl ((), .inl (7, false))) => (30206018301 / 1000000000000)
  | .inr (.inl ((), .inl (7, true))) => (302060183 / 20000000000)
  | .inr (.inl ((), .inl (8, false))) => (302060183 / 20000000000)
  | .inr (.inl ((), .inr (0, true))) => (1090945223529 / 1000000000000)
  | .inr (.inl ((), .inr (1, true))) => (1090945223529 / 1000000000000)
  | .inr (.inl ((), .inr (2, true))) => (1090945223529 / 1000000000000)
  | .inr (.inl ((), .inr (3, true))) => (1090945223529 / 1000000000000)
  | .inr (.inl ((), .inr (4, false))) => (75779717647 / 200000000000)
  | .inr (.inl ((), .inr (4, true))) => (344493347059 / 500000000000)
  | .inr (.inl ((), .inr (5, false))) => (75779717647 / 200000000000)
  | .inr (.inl ((), .inr (5, true))) => (344493347059 / 500000000000)
  | .inr (.inl ((), .inr (6, false))) => (75779717647 / 200000000000)
  | .inr (.inl ((), .inr (6, true))) => (344493347059 / 500000000000)
  | .inr (.inl ((), .inr (7, false))) => (128647 / 125000)
  | .inr (.inl ((), .inr (8, false))) => (128647 / 125000)
  | .inr (.inl ((), .inr (9, false))) => (128647 / 125000)
  | .inr (.inl ((), .inr (10, false))) => (128647 / 125000)
  | .inr (.inl ((), .inr (11, false))) => (128647 / 125000)
  | .inr (.inl ((), .inr (12, false))) => (128647 / 125000)
  | _ => 0

def certificate : UpperCertificate Row ℚ where
  multiplier := multipliers
  rowCap i := ((data.linearProblem.rows i).support (multipliers i)).getD 0
  residualBound := (1 / 1000000000000)

def bound : ℚ := (60091046008080557861 / 58897915375000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : data.verifyTransportUpper certificate bound = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem payoff_pieces : ∀ h, (payout h).verifyPieces firstGrid.cell lastGrid.cell = true := by
  decide +kernel

theorem witness_gap :
    0 ≤ bound - (DufetelleMath.Examples.ArchivedSPXPrimal.February0939.Fixings12Memory.highLaw.price DufetelleMath.Examples.ArchivedSPXPrimal.February0939.Fixings12Memory.contract) ∧ bound - (DufetelleMath.Examples.ArchivedSPXPrimal.February0939.Fixings12Memory.highLaw.price DufetelleMath.Examples.ArchivedSPXPrimal.February0939.Fixings12Memory.contract) ≤ (1 / 100000 : ℚ) := by
  rw [DufetelleMath.Examples.ArchivedSPXPrimal.February0939.Fixings12Memory.high_price]
  decide +kernel

theorem price_bound {Ω : Type*} [MeasurableSpace Ω] (law : FixingLaw fixing1 fixing2 Ω) :
    law.price contract ≤ (bound : ℝ) := by
  have hbound := outerMarket_bounds_laws fixing1 fixing2 firstGrid lastGrid
    (fun (_ : Unit) => ()) payout (fun _ => ()) (fun _ => law) (fun _ => FixingLaw.SameMarginals.refl law)
    first_put_pieces last_put_pieces payoff_pieces accepted
  simpa [payout] using hbound

end High

namespace Low

def payout : Unit → ThresholdPayoff := fun _ => contract.scale (-1)

def data := outerMarket fixing1 fixing2 firstGrid.cell lastGrid.cell (fun (_ : Unit) => ()) payout

private abbrev Row := TransportRows Unit Unit (Fin 13) (Fin 14) Quote Empty

private def multipliers : Row → ℚ
  | .inl ((), .inl false) => (-128647 / 125000)
  | .inl ((), .inr (.inl (⟨5, _⟩, true))) => (1368393 / 1000000)
  | .inl ((), .inr (.inl (⟨6, _⟩, false))) => (386784375037 / 1000000000000)
  | .inl ((), .inr (.inr (.inl ⟨3, _⟩))) => (-1368393 / 1000000)
  | .inl ((), .inr (.inr (.inl ⟨4, _⟩))) => (1755177375037 / 1000000000000)
  | .inl ((), .inr (.inr (.inl ⟨5, _⟩))) => (-98052471519 / 500000000000)
  | .inl ((), .inr (.inr (.inl ⟨10, _⟩))) => (-95339715999 / 500000000000)
  | .inl ((), .inr (.inr (.inr ⟨1, _⟩))) => (-147674981811 / 50000000000)
  | .inl ((), .inr (.inr (.inr ⟨2, _⟩))) => (1899083965747 / 500000000000)
  | .inl ((), .inr (.inr (.inr ⟨9, _⟩))) => (6232910387 / 1000000000000)
  | .inl ((), .inr (.inr (.inr ⟨10, _⟩))) => (184446521611 / 1000000000000)
  | .inr (.inl ((), .inl (0, false))) => (514279 / 500000)
  | .inr (.inl ((), .inl (0, true))) => (143435272727 / 1000000000000)
  | .inr (.inl ((), .inl (1, false))) => (143435272727 / 1000000000000)
  | .inr (.inl ((), .inl (1, true))) => (64909 / 500000)
  | .inr (.inl ((), .inl (2, false))) => (7830716229 / 200000000000)
  | .inr (.inl ((), .inl (2, true))) => (37481657301 / 1000000000000)
  | .inr (.inl ((), .inl (3, false))) => (37481657301 / 1000000000000)
  | .inr (.inl ((), .inl (3, true))) => (33301847689 / 1000000000000)
  | .inr (.inl ((), .inl (4, false))) => (33301847689 / 1000000000000)
  | .inr (.inl ((), .inl (4, true))) => (14979 / 500000)
  | .inr (.inl ((), .inl (5, false))) => (14979 / 500000)
  | .inr (.inl ((), .inl (5, true))) => (14561019039 / 500000000000)
  | .inr (.inl ((), .inl (6, false))) => (14561019039 / 500000000000)
  | .inr (.inl ((), .inl (6, true))) => (12471114233 / 500000000000)
  | .inr (.inl ((), .inl (7, false))) => (12471114233 / 500000000000)
  | .inr (.inl ((), .inl (7, true))) => (4152483771 / 200000000000)
  | .inr (.inl ((), .inl (8, false))) => (4152483771 / 200000000000)
  | .inr (.inl ((), .inl (8, true))) => (16582609243 / 1000000000000)
  | .inr (.inl ((), .inl (9, false))) => (16582609243 / 1000000000000)
  | .inr (.inl ((), .inl (9, true))) => (775174977 / 62500000000)
  | .inr (.inl ((), .inl (10, false))) => (775174977 / 62500000000)
  | .inr (.inl ((), .inl (10, true))) => (411149501 / 50000000000)
  | .inr (.inl ((), .inl (11, false))) => (411149501 / 50000000000)
  | .inr (.inl ((), .inl (11, true))) => (4043180409 / 1000000000000)
  | .inr (.inl ((), .inl (12, false))) => (4043180409 / 1000000000000)
  | .inr (.inl ((), .inr (0, false))) => (-514279 / 500000)
  | .inr (.inl ((), .inr (1, false))) => (-514279 / 500000)
  | .inr (.inl ((), .inr (2, false))) => (-514279 / 500000)
  | .inr (.inl ((), .inr (3, false))) => (-514279 / 500000)
  | .inr (.inl ((), .inr (4, false))) => (-514279 / 500000)
  | .inr (.inl ((), .inr (5, false))) => (-529267 / 500000)
  | .inr (.inl ((), .inr (6, false))) => (-529267 / 500000)
  | .inr (.inl ((), .inr (7, false))) => (-7711562761 / 6250000000)
  | .inr (.inl ((), .inr (7, true))) => (95339715999 / 500000000000)
  | .inr (.inl ((), .inr (8, false))) => (-7711562761 / 6250000000)
  | .inr (.inl ((), .inr (8, true))) => (95339715999 / 500000000000)
  | .inr (.inl ((), .inr (9, false))) => (-7711562761 / 6250000000)
  | .inr (.inl ((), .inr (9, true))) => (95339715999 / 500000000000)
  | .inr (.inl ((), .inr (10, false))) => (-7711562761 / 6250000000)
  | .inr (.inl ((), .inr (10, true))) => (95339715999 / 500000000000)
  | .inr (.inl ((), .inr (11, false))) => (-7711562761 / 6250000000)
  | .inr (.inl ((), .inr (11, true))) => (95339715999 / 500000000000)
  | .inr (.inl ((), .inr (12, false))) => (-128647 / 125000)
  | _ => 0

def certificate : UpperCertificate Row ℚ where
  multiplier := multipliers
  rowCap i := ((data.linearProblem.rows i).support (multipliers i)).getD 0
  residualBound := (21121 / 18981375000000000)

def bound : ℚ := (-5754844487437602451171 / 5771995706750000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : data.verifyTransportUpper certificate bound = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem payoff_pieces : ∀ h, (payout h).verifyPieces firstGrid.cell lastGrid.cell = true := by
  decide +kernel

theorem witness_gap :
    0 ≤ bound - (-DufetelleMath.Examples.ArchivedSPXPrimal.February0939.Fixings12Memory.lowLaw.price DufetelleMath.Examples.ArchivedSPXPrimal.February0939.Fixings12Memory.contract) ∧ bound - (-DufetelleMath.Examples.ArchivedSPXPrimal.February0939.Fixings12Memory.lowLaw.price DufetelleMath.Examples.ArchivedSPXPrimal.February0939.Fixings12Memory.contract) ≤ (1 / 100000 : ℚ) := by
  rw [DufetelleMath.Examples.ArchivedSPXPrimal.February0939.Fixings12Memory.low_price]
  decide +kernel

theorem price_bound {Ω : Type*} [MeasurableSpace Ω] (law : FixingLaw fixing1 fixing2 Ω) :
    -law.price contract ≤ (bound : ℝ) := by
  have hbound := outerMarket_bounds_laws fixing1 fixing2 firstGrid lastGrid
    (fun (_ : Unit) => ()) payout (fun _ => ()) (fun _ => law) (fun _ => FixingLaw.SameMarginals.refl law)
    first_put_pieces last_put_pieces payoff_pieces accepted
  simpa [payout] using hbound

end Low

namespace Dependence

def payout : Bool → ThresholdPayoff := fun h => if h then contract.scale (-1) else contract

def data := outerMarket fixing1 fixing2 firstGrid.cell lastGrid.cell (fun (_ : Bool) => ()) payout

private abbrev Row := TransportRows Unit Bool (Fin 13) (Fin 14) Quote Empty

private def multipliers : Row → ℚ
  | .inl ((), .inr (.inl (⟨4, _⟩, false))) => (228914873341 / 1000000000000)
  | .inl ((), .inr (.inl (⟨5, _⟩, true))) => (2271662343 / 40000000000)
  | .inl ((), .inr (.inl (⟨6, _⟩, false))) => (9346592809 / 250000000000)
  | .inl ((), .inr (.inr (.inl ⟨3, _⟩))) => (-69934779803 / 200000000000)
  | .inl ((), .inr (.inr (.inl ⟨4, _⟩))) => (23544482453 / 250000000000)
  | .inl ((), .inr (.inr (.inl ⟨5, _⟩))) => (-655122058467 / 500000000000)
  | .inl ((), .inr (.inr (.inl ⟨10, _⟩))) => (-1016952571 / 62500000000)
  | .inl ((), .inr (.inr (.inr ⟨0, _⟩))) => (1366659 / 2500000)
  | .inl ((), .inr (.inr (.inr ⟨1, _⟩))) => (-468964977481 / 1000000000000)
  | .inl ((), .inr (.inr (.inr ⟨3, _⟩))) => (-22552767277 / 200000000000)
  | .inl ((), .inr (.inr (.inr ⟨4, _⟩))) => (18793972731 / 1000000000000)
  | .inl ((), .inr (.inr (.inr ⟨5, _⟩))) => (1582011327273 / 1000000000000)
  | .inl ((), .inr (.inr (.inr ⟨9, _⟩))) => (531872719 / 1000000000000)
  | .inl ((), .inr (.inr (.inr ⟨10, _⟩))) => (15739368417 / 1000000000000)
  | .inr (.inl (false, .inl (0, false))) => (1870651 / 1250000)
  | .inr (.inl (false, .inl (0, true))) => (128647 / 125000)
  | .inr (.inl (false, .inl (1, false))) => (128647 / 125000)
  | .inr (.inl (false, .inl (1, true))) => (128647 / 125000)
  | .inr (.inl (false, .inl (2, false))) => (112507085763 / 100000000000)
  | .inr (.inl (false, .inl (2, true))) => (559978909091 / 500000000000)
  | .inr (.inl (false, .inl (3, false))) => (278337311891 / 250000000000)
  | .inr (.inl (false, .inl (3, true))) => (542022611201 / 500000000000)
  | .inr (.inl (false, .inl (4, false))) => (542022611201 / 500000000000)
  | .inr (.inl (false, .inl (4, true))) => (1060602002271 / 1000000000000)
  | .inr (.inl (false, .inl (5, false))) => (13818363 / 12500000)
  | .inr (.inl (false, .inl (5, true))) => (1098533309091 / 1000000000000)
  | .inr (.inl (false, .inl (6, false))) => (1098533309091 / 1000000000000)
  | .inr (.inl (false, .inl (6, true))) => (212770930909 / 200000000000)
  | .inr (.inl (false, .inl (7, false))) => (212770930909 / 200000000000)
  | .inr (.inl (false, .inl (7, true))) => (128647 / 125000)
  | .inr (.inl (false, .inl (8, false))) => (128647 / 125000)
  | .inr (.inl (false, .inl (8, true))) => (128647 / 125000)
  | .inr (.inl (false, .inl (9, false))) => (128647 / 125000)
  | .inr (.inl (false, .inl (9, true))) => (128647 / 125000)
  | .inr (.inl (false, .inl (10, false))) => (128647 / 125000)
  | .inr (.inl (false, .inl (10, true))) => (128647 / 125000)
  | .inr (.inl (false, .inl (11, false))) => (128647 / 125000)
  | .inr (.inl (false, .inl (11, true))) => (128647 / 125000)
  | .inr (.inl (false, .inl (12, false))) => (128647 / 125000)
  | .inr (.inl (false, .inl (12, true))) => (128647 / 125000)
  | .inr (.inl (false, .inl (13, false))) => (128647 / 125000)
  | .inr (.inl (false, .inr (0, false))) => (-1870651 / 1250000)
  | .inr (.inl (false, .inr (0, true))) => (1582011327273 / 1000000000000)
  | .inr (.inl (false, .inr (1, false))) => (-1870651 / 1250000)
  | .inr (.inl (false, .inr (1, true))) => (1582011327273 / 1000000000000)
  | .inr (.inl (false, .inr (2, false))) => (-1870651 / 1250000)
  | .inr (.inl (false, .inr (2, true))) => (1582011327273 / 1000000000000)
  | .inr (.inl (false, .inr (3, false))) => (-1870651 / 1250000)
  | .inr (.inl (false, .inr (3, true))) => (1582011327273 / 1000000000000)
  | .inr (.inl (false, .inr (4, false))) => (-314233563519 / 250000000000)
  | .inr (.inl (false, .inr (4, true))) => (334206303199 / 250000000000)
  | .inr (.inl (false, .inr (5, false))) => (-1198322045429 / 1000000000000)
  | .inr (.inl (false, .inr (5, true))) => (1272857745697 / 1000000000000)
  | .inr (.inl (false, .inr (6, false))) => (-1198322045429 / 1000000000000)
  | .inr (.inl (false, .inr (6, true))) => (1272857745697 / 1000000000000)
  | .inr (.inl (true, .inl (0, false))) => (16847442669 / 1000000000000)
  | .inr (.inl (true, .inl (0, true))) => (-217068821151 / 250000000000)
  | .inr (.inl (true, .inl (1, false))) => (-217068821151 / 250000000000)
  | .inr (.inl (true, .inl (1, true))) => (-881892557331 / 1000000000000)
  | .inr (.inl (true, .inl (2, false))) => (-977787414961 / 1000000000000)
  | .inr (.inl (true, .inl (2, true))) => (-981752557331 / 1000000000000)
  | .inr (.inl (true, .inl (3, false))) => (-981752557331 / 1000000000000)
  | .inr (.inl (true, .inl (3, true))) => (-981752557331 / 1000000000000)
  | .inr (.inl (true, .inl (4, false))) => (-195763082967 / 200000000000)
  | .inr (.inl (true, .inl (4, true))) => (-981752557331 / 1000000000000)
  | .inr (.inl (true, .inl (5, false))) => (-51330979753 / 50000000000)
  | .inr (.inl (true, .inl (5, true))) => (-1026690930169 / 1000000000000)
  | .inr (.inl (true, .inl (6, false))) => (-128284869351 / 125000000000)
  | .inr (.inl (true, .inl (6, true))) => (-64190475357 / 62500000000)
  | .inr (.inl (true, .inl (7, false))) => (-64190475357 / 62500000000)
  | .inr (.inl (true, .inl (7, true))) => (-128425535157 / 125000000000)
  | .inr (.inl (true, .inl (8, false))) => (-128425535157 / 125000000000)
  | .inr (.inl (true, .inl (8, true))) => (-321175299 / 312500000)
  | .inr (.inl (true, .inl (9, false))) => (-321175299 / 312500000)
  | .inr (.inl (true, .inl (9, true))) => (-128514704043 / 125000000000)
  | .inr (.inl (true, .inl (10, false))) => (-128514704043 / 125000000000)
  | .inr (.inl (true, .inl (10, true))) => (-1028474307887 / 1000000000000)
  | .inr (.inl (true, .inl (11, false))) => (-1028474307887 / 1000000000000)
  | .inr (.inl (true, .inl (11, true))) => (-1028830983431 / 1000000000000)
  | .inr (.inl (true, .inl (12, false))) => (-1028830983431 / 1000000000000)
  | .inr (.inl (true, .inl (12, true))) => (-128647 / 125000)
  | .inr (.inl (true, .inl (13, false))) => (-128647 / 125000)
  | .inr (.inl (true, .inr (0, false))) => (-16847442669 / 1000000000000)
  | .inr (.inl (true, .inr (1, false))) => (-16847442669 / 1000000000000)
  | .inr (.inl (true, .inr (2, false))) => (-16847442669 / 1000000000000)
  | .inr (.inl (true, .inr (3, false))) => (-16847442669 / 1000000000000)
  | .inr (.inl (true, .inr (4, false))) => (-46823442669 / 1000000000000)
  | .inr (.inl (true, .inr (4, true))) => (1016952571 / 62500000000)
  | .inr (.inl (true, .inr (5, false))) => (-46823442669 / 1000000000000)
  | .inr (.inl (true, .inr (5, true))) => (1016952571 / 62500000000)
  | .inr (.inl (true, .inr (6, false))) => (-46823442669 / 1000000000000)
  | .inr (.inl (true, .inr (6, true))) => (1016952571 / 62500000000)
  | .inr (.inl (true, .inr (7, false))) => (-17465442669 / 1000000000000)
  | .inr (.inl (true, .inr (7, true))) => (1016952571 / 62500000000)
  | .inr (.inl (true, .inr (8, false))) => (-17465442669 / 1000000000000)
  | .inr (.inl (true, .inr (8, true))) => (1016952571 / 62500000000)
  | .inr (.inl (true, .inr (9, false))) => (-17465442669 / 1000000000000)
  | .inr (.inl (true, .inr (9, true))) => (3254248227 / 200000000000)
  | .inr (.inl (true, .inr (10, false))) => (-17465442669 / 1000000000000)
  | .inr (.inl (true, .inr (10, true))) => (3254248227 / 200000000000)
  | .inr (.inl (true, .inr (11, false))) => (-17465442669 / 1000000000000)
  | .inr (.inl (true, .inr (11, true))) => (3254248227 / 200000000000)
  | _ => 0

def certificate : UpperCertificate Row ℚ where
  multiplier := multipliers
  rowCap i := ((data.linearProblem.rows i).support (multipliers i)).getD 0
  residualBound := (196043 / 151851000000000000)

def bound : ℚ := (720300334167168197213 / 51947961360750000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : data.verifyTransportUpper certificate bound = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem payoff_pieces : ∀ h, (payout h).verifyPieces firstGrid.cell lastGrid.cell = true := by
  decide +kernel

theorem witness_gap :
    0 ≤ bound - (DufetelleMath.Examples.ArchivedSPXPrimal.February0939.Fixings12Memory.pairLeft.price DufetelleMath.Examples.ArchivedSPXPrimal.February0939.Fixings12Memory.contract - DufetelleMath.Examples.ArchivedSPXPrimal.February0939.Fixings12Memory.pairRight.price DufetelleMath.Examples.ArchivedSPXPrimal.February0939.Fixings12Memory.contract) ∧ bound - (DufetelleMath.Examples.ArchivedSPXPrimal.February0939.Fixings12Memory.pairLeft.price DufetelleMath.Examples.ArchivedSPXPrimal.February0939.Fixings12Memory.contract - DufetelleMath.Examples.ArchivedSPXPrimal.February0939.Fixings12Memory.pairRight.price DufetelleMath.Examples.ArchivedSPXPrimal.February0939.Fixings12Memory.contract) ≤ (1 / 100000 : ℚ) := by
  rw [DufetelleMath.Examples.ArchivedSPXPrimal.February0939.Fixings12Memory.price_gap]
  decide +kernel

theorem price_bound {Ω : Type*} [MeasurableSpace Ω] (left right : FixingLaw fixing1 fixing2 Ω)
    (hcommon : left.SameMarginals right) :
    left.price contract - right.price contract ≤ (bound : ℝ) := by
  let laws := fun h : Bool => if h then right else left
  have h (h : Bool) : (laws h).SameMarginals (laws false) := by
    cases h
    · exact FixingLaw.SameMarginals.refl left
    · exact hcommon.symm
  have hbound := outerMarket_bounds_laws fixing1 fixing2 firstGrid lastGrid
    (fun (_ : Bool) => ()) payout (fun _ => false) laws h
    first_put_pieces last_put_pieces payoff_pieces accepted
  simpa [laws, payout, Fintype.sum_bool, sub_eq_add_neg, add_comm] using hbound

end Dependence

end Fixings12Memory

namespace Fixings13Autocall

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

def contract := thresholdContract .autocall fixing1 fixing3

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem first_put_pieces : ∀ (i : Fin 11) j,
    (firstGrid.cell j).verifyThreshold ((fixing1.puts i).strike / fixing1.forward) = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem last_put_pieces : ∀ (i : Fin 11) j,
    (lastGrid.cell j).verifyThreshold ((fixing3.puts i).strike / fixing3.forward) = true :=
  by decide +kernel

namespace High

def payout : Unit → ThresholdPayoff := fun _ => contract

def data := outerMarket fixing1 fixing3 firstGrid.cell lastGrid.cell (fun (_ : Unit) => ()) payout

private abbrev Row := TransportRows Unit Unit (Fin 12) (Fin 13) Quote Empty

private def multipliers : Row → ℚ
  | .inl ((), .inl false) => (16237 / 15625)
  | .inl ((), .inr (.inr (.inl ⟨5, _⟩))) => (-539063909091 / 500000000000)
  | .inl ((), .inr (.inr (.inr ⟨0, _⟩))) => (2668611 / 250000)
  | .inl ((), .inr (.inr (.inr ⟨1, _⟩))) => (-3290720109091 / 200000000000)
  | .inl ((), .inr (.inr (.inr ⟨2, _⟩))) => (4701028727273 / 1000000000000)
  | .inl ((), .inr (.inr (.inr ⟨6, _⟩))) => (123837909091 / 250000000000)
  | .inl ((), .inr (.inr (.inr ⟨7, _⟩))) => (291388090909 / 500000000000)
  | .inr (.inl ((), .inl (2, false))) => (8778634607 / 62500000000)
  | .inr (.inl ((), .inl (2, true))) => (26200111861 / 200000000000)
  | .inr (.inl ((), .inl (3, false))) => (26200111861 / 200000000000)
  | .inr (.inl ((), .inl (3, true))) => (13419571661 / 125000000000)
  | .inr (.inl ((), .inl (4, false))) => (13419571661 / 125000000000)
  | .inr (.inl ((), .inl (4, true))) => (8371258727 / 100000000000)
  | .inr (.inl ((), .inl (5, false))) => (8371258727 / 100000000000)
  | .inr (.inl ((), .inl (5, true))) => (60068601253 / 1000000000000)
  | .inr (.inl ((), .inl (6, false))) => (60068601253 / 1000000000000)
  | .inr (.inl ((), .inl (6, true))) => (9106153809 / 250000000000)
  | .inr (.inl ((), .inl (7, false))) => (9106153809 / 250000000000)
  | .inr (.inl ((), .inl (7, true))) => (6390314609 / 500000000000)
  | .inr (.inl ((), .inl (8, false))) => (6390314609 / 500000000000)
  | .inr (.inl ((), .inr (0, true))) => (539063909091 / 500000000000)
  | .inr (.inl ((), .inr (1, true))) => (539063909091 / 500000000000)
  | .inr (.inl ((), .inr (2, true))) => (539063909091 / 500000000000)
  | .inr (.inl ((), .inr (3, true))) => (539063909091 / 500000000000)
  | .inr (.inl ((), .inr (4, true))) => (539063909091 / 500000000000)
  | .inr (.inl ((), .inr (5, true))) => (539063909091 / 500000000000)
  | .inr (.inl ((), .inr (6, false))) => (16237 / 15625)
  | .inr (.inl ((), .inr (7, false))) => (16237 / 15625)
  | .inr (.inl ((), .inr (8, false))) => (16237 / 15625)
  | .inr (.inl ((), .inr (9, false))) => (16237 / 15625)
  | .inr (.inl ((), .inr (10, false))) => (16237 / 15625)
  | .inr (.inl ((), .inr (11, false))) => (16237 / 15625)
  | _ => 0

def certificate : UpperCertificate Row ℚ where
  multiplier := multipliers
  rowCap i := ((data.linearProblem.rows i).support (multipliers i)).getD 0
  residualBound := (131 / 454616000000000)

def bound : ℚ := (21456878706467139740979 / 20736445069600000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : data.verifyTransportUpper certificate bound = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem payoff_pieces : ∀ h, (payout h).verifyPieces firstGrid.cell lastGrid.cell = true := by
  decide +kernel

theorem witness_gap :
    0 ≤ bound - (DufetelleMath.Examples.ArchivedSPXPrimal.February0939.Fixings13Autocall.highLaw.price DufetelleMath.Examples.ArchivedSPXPrimal.February0939.Fixings13Autocall.contract) ∧ bound - (DufetelleMath.Examples.ArchivedSPXPrimal.February0939.Fixings13Autocall.highLaw.price DufetelleMath.Examples.ArchivedSPXPrimal.February0939.Fixings13Autocall.contract) ≤ (1 / 100000 : ℚ) := by
  rw [DufetelleMath.Examples.ArchivedSPXPrimal.February0939.Fixings13Autocall.high_price]
  decide +kernel

theorem price_bound {Ω : Type*} [MeasurableSpace Ω] (law : FixingLaw fixing1 fixing3 Ω) :
    law.price contract ≤ (bound : ℝ) := by
  have hbound := outerMarket_bounds_laws fixing1 fixing3 firstGrid lastGrid
    (fun (_ : Unit) => ()) payout (fun _ => ()) (fun _ => law) (fun _ => FixingLaw.SameMarginals.refl law)
    first_put_pieces last_put_pieces payoff_pieces accepted
  simpa [payout] using hbound

end High

namespace Low

def payout : Unit → ThresholdPayoff := fun _ => contract.scale (-1)

def data := outerMarket fixing1 fixing3 firstGrid.cell lastGrid.cell (fun (_ : Unit) => ()) payout

private abbrev Row := TransportRows Unit Unit (Fin 12) (Fin 13) Quote Empty

private def multipliers : Row → ℚ
  | .inl ((), .inl false) => (-16237 / 15625)
  | .inl ((), .inr (.inl (⟨5, _⟩, false))) => (28340999473 / 100000000000)
  | .inl ((), .inr (.inl (⟨10, _⟩, false))) => (15600535221 / 1000000000000)
  | .inl ((), .inr (.inr (.inl ⟨4, _⟩))) => (28340999473 / 100000000000)
  | .inl ((), .inr (.inr (.inl ⟨9, _⟩))) => (15600535221 / 1000000000000)
  | .inl ((), .inr (.inr (.inl ⟨10, _⟩))) => (-9344079061 / 31250000000)
  | .inl ((), .inr (.inr (.inr ⟨1, _⟩))) => (-1117325646903 / 250000000000)
  | .inl ((), .inr (.inr (.inr ⟨2, _⟩))) => (52191107747 / 10000000000)
  | .inl ((), .inr (.inr (.inr ⟨10, _⟩))) => (28340999473 / 100000000000)
  | .inr (.inl ((), .inl (0, false))) => (26919 / 25000)
  | .inr (.inl ((), .inl (0, true))) => (38611090909 / 200000000000)
  | .inr (.inl ((), .inl (1, false))) => (38611090909 / 200000000000)
  | .inr (.inl ((), .inl (1, true))) => (8973 / 50000)
  | .inr (.inl ((), .inl (2, false))) => (58424291899 / 1000000000000)
  | .inr (.inl ((), .inl (2, true))) => (55938151819 / 1000000000000)
  | .inr (.inl ((), .inl (3, false))) => (55938151819 / 1000000000000)
  | .inr (.inl ((), .inl (3, true))) => (3107675101 / 62500000000)
  | .inr (.inl ((), .inl (4, false))) => (3107675101 / 62500000000)
  | .inr (.inl ((), .inl (4, true))) => (21753725707 / 500000000000)
  | .inr (.inl ((), .inl (5, false))) => (21753725707 / 500000000000)
  | .inr (.inl ((), .inl (5, true))) => (9323025303 / 250000000000)
  | .inr (.inl ((), .inl (6, false))) => (9323025303 / 250000000000)
  | .inr (.inl ((), .inl (6, true))) => (3107675101 / 100000000000)
  | .inr (.inl ((), .inl (7, false))) => (3107675101 / 100000000000)
  | .inr (.inl ((), .inl (7, true))) => (3107675101 / 125000000000)
  | .inr (.inl ((), .inl (8, false))) => (3107675101 / 125000000000)
  | .inr (.inl ((), .inl (8, true))) => (9323025303 / 500000000000)
  | .inr (.inl ((), .inl (9, false))) => (9323025303 / 500000000000)
  | .inr (.inl ((), .inl (9, true))) => (3107675101 / 250000000000)
  | .inr (.inl ((), .inl (10, false))) => (3107675101 / 250000000000)
  | .inr (.inl ((), .inl (10, true))) => (3107675101 / 500000000000)
  | .inr (.inl ((), .inl (11, false))) => (3107675101 / 500000000000)
  | .inr (.inl ((), .inr (0, false))) => (-26919 / 25000)
  | .inr (.inl ((), .inr (1, false))) => (-26919 / 25000)
  | .inr (.inl ((), .inr (2, false))) => (-26919 / 25000)
  | .inr (.inl ((), .inr (3, false))) => (-26919 / 25000)
  | .inr (.inl ((), .inr (4, false))) => (-26919 / 25000)
  | .inr (.inl ((), .inr (5, false))) => (-26919 / 25000)
  | .inr (.inl ((), .inr (6, false))) => (-1343720159901 / 1000000000000)
  | .inr (.inl ((), .inr (6, true))) => (28340999473 / 100000000000)
  | .inr (.inl ((), .inr (7, false))) => (-1343720159901 / 1000000000000)
  | .inr (.inl ((), .inr (7, true))) => (28340999473 / 100000000000)
  | .inr (.inl ((), .inr (8, false))) => (-1343720159901 / 1000000000000)
  | .inr (.inl ((), .inr (8, true))) => (28340999473 / 100000000000)
  | .inr (.inl ((), .inr (9, false))) => (-1343720159901 / 1000000000000)
  | .inr (.inl ((), .inr (9, true))) => (28340999473 / 100000000000)
  | .inr (.inl ((), .inr (10, false))) => (-1343720159901 / 1000000000000)
  | .inr (.inl ((), .inr (10, true))) => (28340999473 / 100000000000)
  | .inr (.inl ((), .inr (11, false))) => (-16237 / 15625)
  | _ => 0

def certificate : UpperCertificate Row ℚ where
  multiplier := multipliers
  rowCap i := ((data.linearProblem.rows i).support (multipliers i)).getD 0
  residualBound := (1177 / 1140327500000000)

def bound : ℚ := (-10303194058108818858883 / 10368222534800000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : data.verifyTransportUpper certificate bound = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem payoff_pieces : ∀ h, (payout h).verifyPieces firstGrid.cell lastGrid.cell = true := by
  decide +kernel

theorem witness_gap :
    0 ≤ bound - (-DufetelleMath.Examples.ArchivedSPXPrimal.February0939.Fixings13Autocall.lowLaw.price DufetelleMath.Examples.ArchivedSPXPrimal.February0939.Fixings13Autocall.contract) ∧ bound - (-DufetelleMath.Examples.ArchivedSPXPrimal.February0939.Fixings13Autocall.lowLaw.price DufetelleMath.Examples.ArchivedSPXPrimal.February0939.Fixings13Autocall.contract) ≤ (1 / 100000 : ℚ) := by
  rw [DufetelleMath.Examples.ArchivedSPXPrimal.February0939.Fixings13Autocall.low_price]
  decide +kernel

theorem price_bound {Ω : Type*} [MeasurableSpace Ω] (law : FixingLaw fixing1 fixing3 Ω) :
    -law.price contract ≤ (bound : ℝ) := by
  have hbound := outerMarket_bounds_laws fixing1 fixing3 firstGrid lastGrid
    (fun (_ : Unit) => ()) payout (fun _ => ()) (fun _ => law) (fun _ => FixingLaw.SameMarginals.refl law)
    first_put_pieces last_put_pieces payoff_pieces accepted
  simpa [payout] using hbound

end Low

namespace Dependence

def payout : Bool → ThresholdPayoff := fun h => if h then contract.scale (-1) else contract

def data := outerMarket fixing1 fixing3 firstGrid.cell lastGrid.cell (fun (_ : Bool) => ()) payout

private abbrev Row := TransportRows Unit Bool (Fin 12) (Fin 13) Quote Empty

private def multipliers : Row → ℚ
  | .inl ((), .inr (.inl (⟨10, _⟩, false))) => (13112290223 / 1000000000000)
  | .inl ((), .inr (.inr (.inl ⟨5, _⟩))) => (-851555394303 / 1000000000000)
  | .inl ((), .inr (.inr (.inl ⟨9, _⟩))) => (13112290223 / 1000000000000)
  | .inl ((), .inr (.inr (.inl ⟨10, _⟩))) => (-251319124183 / 1000000000000)
  | .inl ((), .inr (.inr (.inr ⟨1, _⟩))) => (-412651232567 / 1000000000000)
  | .inl ((), .inr (.inr (.inr ⟨2, _⟩))) => (58950176081 / 500000000000)
  | .inl ((), .inr (.inr (.inr ⟨6, _⟩))) => (1030534500107 / 1000000000000)
  | .inl ((), .inr (.inr (.inr ⟨7, _⟩))) => (14806932039 / 250000000000)
  | .inl ((), .inr (.inr (.inr ⟨10, _⟩))) => (5955170849 / 25000000000)
  | .inr (.inl (false, .inl (0, false))) => (16237 / 15625)
  | .inr (.inl (false, .inl (0, true))) => (16237 / 15625)
  | .inr (.inl (false, .inl (1, false))) => (16237 / 15625)
  | .inr (.inl (false, .inl (1, true))) => (16237 / 15625)
  | .inr (.inl (false, .inl (2, false))) => (73095139467 / 62500000000)
  | .inr (.inl (false, .inl (2, true))) => (231992515449 / 200000000000)
  | .inr (.inl (false, .inl (3, false))) => (231992515449 / 200000000000)
  | .inr (.inl (false, .inl (3, true))) => (284015860419 / 250000000000)
  | .inr (.inl (false, .inl (4, false))) => (284015860419 / 250000000000)
  | .inr (.inl (false, .inl (4, true))) => (1112164306107 / 1000000000000)
  | .inr (.inl (false, .inl (5, false))) => (1112164306107 / 1000000000000)
  | .inr (.inl (false, .inl (5, true))) => (544132585269 / 500000000000)
  | .inr (.inl (false, .inl (6, false))) => (544132585269 / 500000000000)
  | .inr (.inl (false, .inl (6, true))) => (1064366034969 / 1000000000000)
  | .inr (.inl (false, .inl (7, false))) => (1064366034969 / 1000000000000)
  | .inr (.inl (false, .inl (7, true))) => (5202334497 / 5000000000)
  | .inr (.inl (false, .inl (8, false))) => (5202334497 / 5000000000)
  | .inr (.inl (false, .inl (8, true))) => (16237 / 15625)
  | .inr (.inl (false, .inl (9, false))) => (16237 / 15625)
  | .inr (.inl (false, .inl (9, true))) => (16237 / 15625)
  | .inr (.inl (false, .inl (10, false))) => (16237 / 15625)
  | .inr (.inl (false, .inl (10, true))) => (16237 / 15625)
  | .inr (.inl (false, .inl (11, false))) => (16237 / 15625)
  | .inr (.inl (false, .inl (11, true))) => (16237 / 15625)
  | .inr (.inl (false, .inl (12, false))) => (16237 / 15625)
  | .inr (.inl (false, .inr (0, false))) => (-16237 / 15625)
  | .inr (.inl (false, .inr (0, true))) => (1089762228263 / 1000000000000)
  | .inr (.inl (false, .inr (1, false))) => (-16237 / 15625)
  | .inr (.inl (false, .inr (1, true))) => (1089762228263 / 1000000000000)
  | .inr (.inl (false, .inr (2, false))) => (-16237 / 15625)
  | .inr (.inl (false, .inr (2, true))) => (1089762228263 / 1000000000000)
  | .inr (.inl (false, .inr (3, false))) => (-16237 / 15625)
  | .inr (.inl (false, .inr (3, true))) => (1089762228263 / 1000000000000)
  | .inr (.inl (false, .inr (4, false))) => (-16237 / 15625)
  | .inr (.inl (false, .inr (4, true))) => (1089762228263 / 1000000000000)
  | .inr (.inl (false, .inr (5, false))) => (-16237 / 15625)
  | .inr (.inl (false, .inr (5, true))) => (1089762228263 / 1000000000000)
  | .inr (.inl (true, .inl (0, false))) => (4699 / 125000)
  | .inr (.inl (true, .inl (0, true))) => (-169222509091 / 200000000000)
  | .inr (.inl (true, .inl (1, false))) => (-169222509091 / 200000000000)
  | .inr (.inl (true, .inl (1, true))) => (-214927 / 250000)
  | .inr (.inl (true, .inl (2, false))) => (-61878889467 / 62500000000)
  | .inr (.inl (true, .inl (2, true))) => (-123695776701 / 125000000000)
  | .inr (.inl (true, .inl (3, false))) => (-248037959661 / 250000000000)
  | .inr (.inl (true, .inl (3, true))) => (-249343964143 / 250000000000)
  | .inr (.inl (true, .inl (4, false))) => (-249343964143 / 250000000000)
  | .inr (.inl (true, .inl (4, true))) => (-1002599874501 / 1000000000000)
  | .inr (.inl (true, .inl (5, false))) => (-1002599874501 / 1000000000000)
  | .inr (.inl (true, .inl (5, true))) => (-1007823892429 / 1000000000000)
  | .inr (.inl (true, .inl (6, false))) => (-1007823892429 / 1000000000000)
  | .inr (.inl (true, .inl (6, true))) => (-506523955179 / 500000000000)
  | .inr (.inl (true, .inl (7, false))) => (-506523955179 / 500000000000)
  | .inr (.inl (true, .inl (7, true))) => (-509135964143 / 500000000000)
  | .inr (.inl (true, .inl (8, false))) => (-509135964143 / 500000000000)
  | .inr (.inl (true, .inl (8, true))) => (-204699189243 / 200000000000)
  | .inr (.inl (true, .inl (9, false))) => (-204699189243 / 200000000000)
  | .inr (.inl (true, .inl (9, true))) => (-1028719964143 / 1000000000000)
  | .inr (.inl (true, .inl (10, false))) => (-1028719964143 / 1000000000000)
  | .inr (.inl (true, .inl (10, true))) => (-129242997759 / 125000000000)
  | .inr (.inl (true, .inl (11, false))) => (-129242997759 / 125000000000)
  | .inr (.inl (true, .inl (11, true))) => (-16237 / 15625)
  | .inr (.inl (true, .inl (12, false))) => (-16237 / 15625)
  | .inr (.inl (true, .inr (0, false))) => (-4699 / 125000)
  | .inr (.inl (true, .inr (1, false))) => (-4699 / 125000)
  | .inr (.inl (true, .inr (2, false))) => (-4699 / 125000)
  | .inr (.inl (true, .inr (3, false))) => (-4699 / 125000)
  | .inr (.inl (true, .inr (4, false))) => (-4699 / 125000)
  | .inr (.inl (true, .inr (5, false))) => (-4699 / 125000)
  | .inr (.inl (true, .inr (6, false))) => (-7999277453 / 31250000000)
  | .inr (.inl (true, .inr (6, true))) => (5955170849 / 25000000000)
  | .inr (.inl (true, .inr (7, false))) => (-7999277453 / 31250000000)
  | .inr (.inl (true, .inr (7, true))) => (5955170849 / 25000000000)
  | .inr (.inl (true, .inr (8, false))) => (-7999277453 / 31250000000)
  | .inr (.inl (true, .inr (8, true))) => (5955170849 / 25000000000)
  | .inr (.inl (true, .inr (9, false))) => (-7999277453 / 31250000000)
  | .inr (.inl (true, .inr (9, true))) => (5955170849 / 25000000000)
  | .inr (.inl (true, .inr (10, false))) => (-7999277453 / 31250000000)
  | .inr (.inl (true, .inr (10, true))) => (5955170849 / 25000000000)
  | _ => 0

def certificate : UpperCertificate Row ℚ where
  multiplier := multipliers
  rowCap i := ((data.linearProblem.rows i).support (multipliers i)).getD 0
  residualBound := (143291 / 227308000000000000)

def bound : ℚ := (3159713762303344382563 / 103682225348000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : data.verifyTransportUpper certificate bound = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem payoff_pieces : ∀ h, (payout h).verifyPieces firstGrid.cell lastGrid.cell = true := by
  decide +kernel

theorem witness_gap :
    0 ≤ bound - (DufetelleMath.Examples.ArchivedSPXPrimal.February0939.Fixings13Autocall.pairLeft.price DufetelleMath.Examples.ArchivedSPXPrimal.February0939.Fixings13Autocall.contract - DufetelleMath.Examples.ArchivedSPXPrimal.February0939.Fixings13Autocall.pairRight.price DufetelleMath.Examples.ArchivedSPXPrimal.February0939.Fixings13Autocall.contract) ∧ bound - (DufetelleMath.Examples.ArchivedSPXPrimal.February0939.Fixings13Autocall.pairLeft.price DufetelleMath.Examples.ArchivedSPXPrimal.February0939.Fixings13Autocall.contract - DufetelleMath.Examples.ArchivedSPXPrimal.February0939.Fixings13Autocall.pairRight.price DufetelleMath.Examples.ArchivedSPXPrimal.February0939.Fixings13Autocall.contract) ≤ (1 / 100000 : ℚ) := by
  rw [DufetelleMath.Examples.ArchivedSPXPrimal.February0939.Fixings13Autocall.price_gap]
  decide +kernel

theorem price_bound {Ω : Type*} [MeasurableSpace Ω] (left right : FixingLaw fixing1 fixing3 Ω)
    (hcommon : left.SameMarginals right) :
    left.price contract - right.price contract ≤ (bound : ℝ) := by
  let laws := fun h : Bool => if h then right else left
  have h (h : Bool) : (laws h).SameMarginals (laws false) := by
    cases h
    · exact FixingLaw.SameMarginals.refl left
    · exact hcommon.symm
  have hbound := outerMarket_bounds_laws fixing1 fixing3 firstGrid lastGrid
    (fun (_ : Bool) => ()) payout (fun _ => false) laws h
    first_put_pieces last_put_pieces payoff_pieces accepted
  simpa [laws, payout, Fintype.sum_bool, sub_eq_add_neg, add_comm] using hbound

end Dependence

end Fixings13Autocall

namespace Fixings13Memory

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

def contract := thresholdContract .memory fixing1 fixing3

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem first_put_pieces : ∀ (i : Fin 11) j,
    (firstGrid.cell j).verifyThreshold ((fixing1.puts i).strike / fixing1.forward) = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem last_put_pieces : ∀ (i : Fin 11) j,
    (lastGrid.cell j).verifyThreshold ((fixing3.puts i).strike / fixing3.forward) = true :=
  by decide +kernel

namespace High

def payout : Unit → ThresholdPayoff := fun _ => contract

def data := outerMarket fixing1 fixing3 firstGrid.cell lastGrid.cell (fun (_ : Unit) => ()) payout

private abbrev Row := TransportRows Unit Unit (Fin 13) (Fin 14) Quote Empty

private def multipliers : Row → ℚ
  | .inl ((), .inl false) => (128647 / 125000)
  | .inl ((), .inr (.inl (⟨3, _⟩, false))) => (39355302251 / 62500000000)
  | .inl ((), .inr (.inl (⟨4, _⟩, false))) => (515408300361 / 500000000000)
  | .inl ((), .inr (.inl (⟨5, _⟩, true))) => (12885207509 / 62500000000)
  | .inl ((), .inr (.inr (.inl ⟨2, _⟩))) => (39355302251 / 62500000000)
  | .inl ((), .inr (.inr (.inl ⟨3, _⟩))) => (-618489960433 / 500000000000)
  | .inl ((), .inr (.inr (.inl ⟨4, _⟩))) => (12885207509 / 62500000000)
  | .inl ((), .inr (.inr (.inl ⟨5, _⟩))) => (-5401897703 / 8000000000)
  | .inl ((), .inr (.inr (.inr ⟨0, _⟩))) => (4728980813023 / 1000000000000)
  | .inl ((), .inr (.inr (.inr ⟨1, _⟩))) => (-2790020427591 / 500000000000)
  | .inl ((), .inr (.inr (.inr ⟨3, _⟩))) => (-135185361253 / 500000000000)
  | .inl ((), .inr (.inr (.inr ⟨4, _⟩))) => (44619355179 / 100000000000)
  | .inl ((), .inr (.inr (.inr ⟨6, _⟩))) => (15035209323 / 125000000000)
  | .inl ((), .inr (.inr (.inr ⟨7, _⟩))) => (554955538291 / 1000000000000)
  | .inr (.inl ((), .inl (2, false))) => (2489024867 / 40000000000)
  | .inr (.inl ((), .inl (2, true))) => (56302279767 / 1000000000000)
  | .inr (.inl ((), .inl (3, false))) => (56302279767 / 1000000000000)
  | .inr (.inl ((), .inl (3, true))) => (10373481249 / 250000000000)
  | .inr (.inl ((), .inl (4, false))) => (10373481249 / 250000000000)
  | .inr (.inl ((), .inl (4, true))) => (1482362059 / 50000000000)
  | .inr (.inl ((), .inl (5, false))) => (8764213971 / 125000000000)
  | .inr (.inl ((), .inl (5, true))) => (65392629049 / 1000000000000)
  | .inr (.inl ((), .inl (6, false))) => (65392629049 / 1000000000000)
  | .inr (.inl ((), .inl (6, true))) => (8357443091 / 200000000000)
  | .inr (.inl ((), .inl (7, false))) => (8357443091 / 200000000000)
  | .inr (.inl ((), .inl (7, true))) => (5395772137 / 200000000000)
  | .inr (.inl ((), .inl (8, false))) => (5395772137 / 200000000000)
  | .inr (.inl ((), .inl (8, true))) => (6085252957 / 500000000000)
  | .inr (.inl ((), .inl (9, false))) => (6085252957 / 500000000000)
  | .inr (.inl ((), .inr (0, true))) => (53818448879 / 50000000000)
  | .inr (.inl ((), .inr (1, true))) => (53818448879 / 50000000000)
  | .inr (.inl ((), .inr (2, true))) => (53818448879 / 50000000000)
  | .inr (.inl ((), .inr (3, true))) => (53818448879 / 50000000000)
  | .inr (.inl ((), .inr (4, false))) => (94584882353 / 250000000000)
  | .inr (.inl ((), .inr (4, true))) => (5401897703 / 8000000000)
  | .inr (.inl ((), .inr (5, false))) => (94584882353 / 250000000000)
  | .inr (.inl ((), .inr (5, true))) => (5401897703 / 8000000000)
  | .inr (.inl ((), .inr (6, false))) => (94584882353 / 250000000000)
  | .inr (.inl ((), .inr (6, true))) => (5401897703 / 8000000000)
  | .inr (.inl ((), .inr (7, false))) => (128647 / 125000)
  | .inr (.inl ((), .inr (8, false))) => (128647 / 125000)
  | .inr (.inl ((), .inr (9, false))) => (128647 / 125000)
  | .inr (.inl ((), .inr (10, false))) => (128647 / 125000)
  | .inr (.inl ((), .inr (11, false))) => (128647 / 125000)
  | .inr (.inl ((), .inr (12, false))) => (128647 / 125000)
  | _ => 0

def certificate : UpperCertificate Row ℚ where
  multiplier := multipliers
  rowCap i := ((data.linearProblem.rows i).support (multipliers i)).getD 0
  residualBound := (51327 / 56827000000000000)

def bound : ℚ := (105696509789859802438293 / 103682225348000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : data.verifyTransportUpper certificate bound = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem payoff_pieces : ∀ h, (payout h).verifyPieces firstGrid.cell lastGrid.cell = true := by
  decide +kernel

theorem witness_gap :
    0 ≤ bound - (DufetelleMath.Examples.ArchivedSPXPrimal.February0939.Fixings13Memory.highLaw.price DufetelleMath.Examples.ArchivedSPXPrimal.February0939.Fixings13Memory.contract) ∧ bound - (DufetelleMath.Examples.ArchivedSPXPrimal.February0939.Fixings13Memory.highLaw.price DufetelleMath.Examples.ArchivedSPXPrimal.February0939.Fixings13Memory.contract) ≤ (1 / 100000 : ℚ) := by
  rw [DufetelleMath.Examples.ArchivedSPXPrimal.February0939.Fixings13Memory.high_price]
  decide +kernel

theorem price_bound {Ω : Type*} [MeasurableSpace Ω] (law : FixingLaw fixing1 fixing3 Ω) :
    law.price contract ≤ (bound : ℝ) := by
  have hbound := outerMarket_bounds_laws fixing1 fixing3 firstGrid lastGrid
    (fun (_ : Unit) => ()) payout (fun _ => ()) (fun _ => law) (fun _ => FixingLaw.SameMarginals.refl law)
    first_put_pieces last_put_pieces payoff_pieces accepted
  simpa [payout] using hbound

end High

namespace Low

def payout : Unit → ThresholdPayoff := fun _ => contract.scale (-1)

def data := outerMarket fixing1 fixing3 firstGrid.cell lastGrid.cell (fun (_ : Unit) => ()) payout

private abbrev Row := TransportRows Unit Unit (Fin 13) (Fin 14) Quote Empty

private def multipliers : Row → ℚ
  | .inl ((), .inl false) => (-128647 / 125000)
  | .inl ((), .inr (.inl (⟨5, _⟩, true))) => (1368393 / 1000000)
  | .inl ((), .inr (.inl (⟨6, _⟩, false))) => (52227142437 / 250000000000)
  | .inl ((), .inr (.inl (⟨11, _⟩, false))) => (143744291 / 12500000000)
  | .inl ((), .inr (.inr (.inl ⟨3, _⟩))) => (-1368393 / 1000000)
  | .inl ((), .inr (.inr (.inl ⟨4, _⟩))) => (394325392437 / 250000000000)
  | .inl ((), .inr (.inr (.inl ⟨9, _⟩))) => (143744291 / 12500000000)
  | .inl ((), .inr (.inr (.inl ⟨10, _⟩))) => (-55102028257 / 250000000000)
  | .inl ((), .inr (.inr (.inr ⟨1, _⟩))) => (-2792233987469 / 1000000000000)
  | .inl ((), .inr (.inr (.inr ⟨2, _⟩))) => (3616543599539 / 1000000000000)
  | .inl ((), .inr (.inr (.inr ⟨10, _⟩))) => (52227142437 / 250000000000)
  | .inr (.inl ((), .inl (0, false))) => (102691 / 100000)
  | .inr (.inl ((), .inl (0, true))) => (28641090909 / 200000000000)
  | .inr (.inl ((), .inl (1, false))) => (28641090909 / 200000000000)
  | .inr (.inl ((), .inl (1, true))) => (12961 / 100000)
  | .inr (.inl ((), .inl (2, false))) => (1345812547 / 31250000000)
  | .inr (.inl ((), .inl (2, true))) => (8246681139 / 200000000000)
  | .inr (.inl ((), .inl (3, false))) => (8246681139 / 200000000000)
  | .inr (.inl ((), .inl (3, true))) => (36651916173 / 1000000000000)
  | .inr (.inl ((), .inl (4, false))) => (36651916173 / 1000000000000)
  | .inr (.inl ((), .inl (4, true))) => (8246681139 / 250000000000)
  | .inr (.inl ((), .inl (5, false))) => (8246681139 / 250000000000)
  | .inr (.inl ((), .inl (5, true))) => (8017606663 / 250000000000)
  | .inr (.inl ((), .inl (6, false))) => (8017606663 / 250000000000)
  | .inr (.inl ((), .inl (6, true))) => (2748893713 / 100000000000)
  | .inr (.inl ((), .inl (7, false))) => (2748893713 / 100000000000)
  | .inr (.inl ((), .inl (7, true))) => (2863430951 / 125000000000)
  | .inr (.inl ((), .inl (8, false))) => (2863430951 / 125000000000)
  | .inr (.inl ((), .inl (8, true))) => (18325958087 / 1000000000000)
  | .inr (.inl ((), .inl (9, false))) => (18325958087 / 1000000000000)
  | .inr (.inl ((), .inl (9, true))) => (2748893713 / 200000000000)
  | .inr (.inl ((), .inl (10, false))) => (2748893713 / 200000000000)
  | .inr (.inl ((), .inl (10, true))) => (9162979043 / 1000000000000)
  | .inr (.inl ((), .inl (11, false))) => (9162979043 / 1000000000000)
  | .inr (.inl ((), .inl (11, true))) => (2290744761 / 500000000000)
  | .inr (.inl ((), .inl (12, false))) => (2290744761 / 500000000000)
  | .inr (.inl ((), .inr (0, false))) => (-102691 / 100000)
  | .inr (.inl ((), .inr (1, false))) => (-102691 / 100000)
  | .inr (.inl ((), .inr (2, false))) => (-102691 / 100000)
  | .inr (.inl ((), .inr (3, false))) => (-102691 / 100000)
  | .inr (.inl ((), .inr (4, false))) => (-102691 / 100000)
  | .inr (.inl ((), .inr (5, false))) => (-528443 / 500000)
  | .inr (.inl ((), .inr (6, false))) => (-528443 / 500000)
  | .inr (.inl ((), .inr (7, false))) => (-1253668986563 / 1000000000000)
  | .inr (.inl ((), .inr (7, true))) => (52227142437 / 250000000000)
  | .inr (.inl ((), .inr (8, false))) => (-1253668986563 / 1000000000000)
  | .inr (.inl ((), .inr (8, true))) => (52227142437 / 250000000000)
  | .inr (.inl ((), .inr (9, false))) => (-1253668986563 / 1000000000000)
  | .inr (.inl ((), .inr (9, true))) => (52227142437 / 250000000000)
  | .inr (.inl ((), .inr (10, false))) => (-1253668986563 / 1000000000000)
  | .inr (.inl ((), .inr (10, true))) => (52227142437 / 250000000000)
  | .inr (.inl ((), .inr (11, false))) => (-1253668986563 / 1000000000000)
  | .inr (.inl ((), .inr (11, true))) => (52227142437 / 250000000000)
  | .inr (.inl ((), .inr (12, false))) => (-128647 / 125000)
  | _ => 0

def certificate : UpperCertificate Row ℚ where
  multiplier := multipliers
  rowCap i := ((data.linearProblem.rows i).support (multipliers i)).getD 0
  residualBound := (13257 / 11365400000000000)

def bound : ℚ := (-20439546541774549411643 / 20736445069600000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : data.verifyTransportUpper certificate bound = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem payoff_pieces : ∀ h, (payout h).verifyPieces firstGrid.cell lastGrid.cell = true := by
  decide +kernel

theorem witness_gap :
    0 ≤ bound - (-DufetelleMath.Examples.ArchivedSPXPrimal.February0939.Fixings13Memory.lowLaw.price DufetelleMath.Examples.ArchivedSPXPrimal.February0939.Fixings13Memory.contract) ∧ bound - (-DufetelleMath.Examples.ArchivedSPXPrimal.February0939.Fixings13Memory.lowLaw.price DufetelleMath.Examples.ArchivedSPXPrimal.February0939.Fixings13Memory.contract) ≤ (1 / 100000 : ℚ) := by
  rw [DufetelleMath.Examples.ArchivedSPXPrimal.February0939.Fixings13Memory.low_price]
  decide +kernel

theorem price_bound {Ω : Type*} [MeasurableSpace Ω] (law : FixingLaw fixing1 fixing3 Ω) :
    -law.price contract ≤ (bound : ℝ) := by
  have hbound := outerMarket_bounds_laws fixing1 fixing3 firstGrid lastGrid
    (fun (_ : Unit) => ()) payout (fun _ => ()) (fun _ => law) (fun _ => FixingLaw.SameMarginals.refl law)
    first_put_pieces last_put_pieces payoff_pieces accepted
  simpa [payout] using hbound

end Low

namespace Dependence

def payout : Bool → ThresholdPayoff := fun h => if h then contract.scale (-1) else contract

def data := outerMarket fixing1 fixing3 firstGrid.cell lastGrid.cell (fun (_ : Bool) => ()) payout

private abbrev Row := TransportRows Unit Bool (Fin 13) (Fin 14) Quote Empty

private def multipliers : Row → ℚ
  | .inl ((), .inr (.inl (⟨4, _⟩, false))) => (420045581919 / 1000000000000)
  | .inl ((), .inr (.inl (⟨5, _⟩, true))) => (397789 / 312500)
  | .inl ((), .inr (.inl (⟨6, _⟩, false))) => (506605983909 / 500000000000)
  | .inl ((), .inr (.inl (⟨11, _⟩, false))) => (870668921 / 1000000000000)
  | .inl ((), .inr (.inr (.inl ⟨3, _⟩))) => (-1303232533333 / 1000000000000)
  | .inl ((), .inr (.inr (.inl ⟨4, _⟩))) => (1143068383909 / 500000000000)
  | .inl ((), .inr (.inr (.inl ⟨5, _⟩))) => (-2037960311701 / 1000000000000)
  | .inl ((), .inr (.inr (.inl ⟨9, _⟩))) => (870668921 / 1000000000000)
  | .inl ((), .inr (.inr (.inl ⟨10, _⟩))) => (-333756723 / 20000000000)
  | .inl ((), .inr (.inr (.inr ⟨1, _⟩))) => (-13368057463 / 250000000000)
  | .inl ((), .inr (.inr (.inr ⟨3, _⟩))) => (-3 / 1000000000000)
  | .inl ((), .inr (.inr (.inr ⟨6, _⟩))) => (267718311111 / 250000000000)
  | .inl ((), .inr (.inr (.inr ⟨10, _⟩))) => (3954291807 / 250000000000)
  | .inr (.inl (false, .inl (0, false))) => (128647 / 125000)
  | .inr (.inl (false, .inl (0, true))) => (128647 / 125000)
  | .inr (.inl (false, .inl (1, false))) => (128647 / 125000)
  | .inr (.inl (false, .inl (1, true))) => (128647 / 125000)
  | .inr (.inl (false, .inl (2, false))) => (1403119 / 1250000)
  | .inr (.inl (false, .inl (2, true))) => (1113367111111 / 1000000000000)
  | .inr (.inl (false, .inl (3, false))) => (1113367111111 / 1000000000000)
  | .inr (.inl (false, .inl (3, true))) => (1090546888889 / 1000000000000)
  | .inr (.inl (false, .inl (4, false))) => (1090546888889 / 1000000000000)
  | .inr (.inl (false, .inl (4, true))) => (1072290711111 / 1000000000000)
  | .inr (.inl (false, .inl (5, false))) => (276081911111 / 250000000000)
  | .inr (.inl (false, .inl (5, true))) => (1099630666667 / 1000000000000)
  | .inr (.inl (false, .inl (6, false))) => (1099630666667 / 1000000000000)
  | .inr (.inl (false, .inl (6, true))) => (538072888889 / 500000000000)
  | .inr (.inl (false, .inl (7, false))) => (538072888889 / 500000000000)
  | .inr (.inl (false, .inl (7, true))) => (1052660888889 / 1000000000000)
  | .inr (.inl (false, .inl (8, false))) => (1052660888889 / 1000000000000)
  | .inr (.inl (false, .inl (8, true))) => (128647 / 125000)
  | .inr (.inl (false, .inl (9, false))) => (128647 / 125000)
  | .inr (.inl (false, .inl (9, true))) => (128647 / 125000)
  | .inr (.inl (false, .inl (10, false))) => (128647 / 125000)
  | .inr (.inl (false, .inl (10, true))) => (128647 / 125000)
  | .inr (.inl (false, .inl (11, false))) => (128647 / 125000)
  | .inr (.inl (false, .inl (11, true))) => (128647 / 125000)
  | .inr (.inl (false, .inl (12, false))) => (128647 / 125000)
  | .inr (.inl (false, .inl (12, true))) => (128647 / 125000)
  | .inr (.inl (false, .inl (13, false))) => (128647 / 125000)
  | .inr (.inl (false, .inr (0, false))) => (-128647 / 125000)
  | .inr (.inl (false, .inr (0, true))) => (267718311111 / 250000000000)
  | .inr (.inl (false, .inr (1, false))) => (-128647 / 125000)
  | .inr (.inl (false, .inr (1, true))) => (267718311111 / 250000000000)
  | .inr (.inl (false, .inr (2, false))) => (-128647 / 125000)
  | .inr (.inl (false, .inr (2, true))) => (267718311111 / 250000000000)
  | .inr (.inl (false, .inr (3, false))) => (-128647 / 125000)
  | .inr (.inl (false, .inr (3, true))) => (267718311111 / 250000000000)
  | .inr (.inl (false, .inr (4, false))) => (-614576744839 / 1000000000000)
  | .inr (.inl (false, .inr (4, true))) => (26033106501 / 40000000000)
  | .inr (.inl (false, .inr (5, false))) => (-1249 / 1250)
  | .inr (.inl (false, .inr (5, true))) => (130070688889 / 125000000000)
  | .inr (.inl (false, .inr (6, false))) => (-1249 / 1250)
  | .inr (.inl (false, .inr (6, true))) => (1040565511111 / 1000000000000)
  | .inr (.inl (true, .inl (0, false))) => (-1133 / 500000)
  | .inr (.inl (true, .inl (0, true))) => (-177194109091 / 200000000000)
  | .inr (.inl (true, .inl (1, false))) => (-177194109091 / 200000000000)
  | .inr (.inl (true, .inl (1, true))) => (-449783 / 500000)
  | .inr (.inl (true, .inl (2, false))) => (-2482213 / 2500000)
  | .inr (.inl (true, .inl (2, true))) => (-39712829899 / 40000000000)
  | .inr (.inl (true, .inl (3, false))) => (-39712829899 / 40000000000)
  | .inr (.inl (true, .inl (3, true))) => (-248458073513 / 250000000000)
  | .inr (.inl (true, .inl (4, false))) => (-248458073513 / 250000000000)
  | .inr (.inl (true, .inl (4, true))) => (-994641531313 / 1000000000000)
  | .inr (.inl (true, .inl (5, false))) => (-513339232323 / 500000000000)
  | .inr (.inl (true, .inl (5, true))) => (-256686960157 / 250000000000)
  | .inr (.inl (true, .inl (6, false))) => (-256686960157 / 250000000000)
  | .inr (.inl (true, .inl (6, true))) => (-1027094720539 / 1000000000000)
  | .inr (.inl (true, .inl (7, false))) => (-1027094720539 / 1000000000000)
  | .inr (.inl (true, .inl (7, true))) => (-1027441600449 / 1000000000000)
  | .inr (.inl (true, .inl (8, false))) => (-1027441600449 / 1000000000000)
  | .inr (.inl (true, .inl (8, true))) => (-1027788480359 / 1000000000000)
  | .inr (.inl (true, .inl (9, false))) => (-1027788480359 / 1000000000000)
  | .inr (.inl (true, .inl (9, true))) => (-1028135360269 / 1000000000000)
  | .inr (.inl (true, .inl (10, false))) => (-1028135360269 / 1000000000000)
  | .inr (.inl (true, .inl (10, true))) => (-51424112009 / 50000000000)
  | .inr (.inl (true, .inl (11, false))) => (-51424112009 / 50000000000)
  | .inr (.inl (true, .inl (11, true))) => (-102882912009 / 100000000000)
  | .inr (.inl (true, .inl (12, false))) => (-102882912009 / 100000000000)
  | .inr (.inl (true, .inl (12, true))) => (-128647 / 125000)
  | .inr (.inl (true, .inl (13, false))) => (-128647 / 125000)
  | .inr (.inl (true, .inr (0, false))) => (1133 / 500000)
  | .inr (.inl (true, .inr (1, false))) => (1133 / 500000)
  | .inr (.inl (true, .inr (2, false))) => (1133 / 500000)
  | .inr (.inl (true, .inr (3, false))) => (1133 / 500000)
  | .inr (.inl (true, .inr (4, false))) => (-2771 / 100000)
  | .inr (.inl (true, .inr (5, false))) => (-2771 / 100000)
  | .inr (.inl (true, .inr (6, false))) => (-2771 / 100000)
  | .inr (.inl (true, .inr (7, false))) => (-16997115601 / 1000000000000)
  | .inr (.inl (true, .inr (7, true))) => (3954291807 / 250000000000)
  | .inr (.inl (true, .inr (8, false))) => (-16997115601 / 1000000000000)
  | .inr (.inl (true, .inr (8, true))) => (3954291807 / 250000000000)
  | .inr (.inl (true, .inr (9, false))) => (-16997115601 / 1000000000000)
  | .inr (.inl (true, .inr (9, true))) => (3954291807 / 250000000000)
  | .inr (.inl (true, .inr (10, false))) => (-16997115601 / 1000000000000)
  | .inr (.inl (true, .inr (10, true))) => (3954291807 / 250000000000)
  | .inr (.inl (true, .inr (11, false))) => (-16997115601 / 1000000000000)
  | .inr (.inl (true, .inr (11, true))) => (3954291807 / 250000000000)
  | _ => 0

def certificate : UpperCertificate Row ℚ where
  multiplier := multipliers
  rowCap i := ((data.linearProblem.rows i).support (multipliers i)).getD 0
  residualBound := (2897103 / 2280655000000000000)

def bound : ℚ := (7042422477807811675871 / 259205563370000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : data.verifyTransportUpper certificate bound = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem payoff_pieces : ∀ h, (payout h).verifyPieces firstGrid.cell lastGrid.cell = true := by
  decide +kernel

theorem witness_gap :
    0 ≤ bound - (DufetelleMath.Examples.ArchivedSPXPrimal.February0939.Fixings13Memory.pairLeft.price DufetelleMath.Examples.ArchivedSPXPrimal.February0939.Fixings13Memory.contract - DufetelleMath.Examples.ArchivedSPXPrimal.February0939.Fixings13Memory.pairRight.price DufetelleMath.Examples.ArchivedSPXPrimal.February0939.Fixings13Memory.contract) ∧ bound - (DufetelleMath.Examples.ArchivedSPXPrimal.February0939.Fixings13Memory.pairLeft.price DufetelleMath.Examples.ArchivedSPXPrimal.February0939.Fixings13Memory.contract - DufetelleMath.Examples.ArchivedSPXPrimal.February0939.Fixings13Memory.pairRight.price DufetelleMath.Examples.ArchivedSPXPrimal.February0939.Fixings13Memory.contract) ≤ (1 / 100000 : ℚ) := by
  rw [DufetelleMath.Examples.ArchivedSPXPrimal.February0939.Fixings13Memory.price_gap]
  decide +kernel

theorem price_bound {Ω : Type*} [MeasurableSpace Ω] (left right : FixingLaw fixing1 fixing3 Ω)
    (hcommon : left.SameMarginals right) :
    left.price contract - right.price contract ≤ (bound : ℝ) := by
  let laws := fun h : Bool => if h then right else left
  have h (h : Bool) : (laws h).SameMarginals (laws false) := by
    cases h
    · exact FixingLaw.SameMarginals.refl left
    · exact hcommon.symm
  have hbound := outerMarket_bounds_laws fixing1 fixing3 firstGrid lastGrid
    (fun (_ : Bool) => ()) payout (fun _ => false) laws h
    first_put_pieces last_put_pieces payoff_pieces accepted
  simpa [laws, payout, Fintype.sum_bool, sub_eq_add_neg, add_comm] using hbound

end Dependence

end Fixings13Memory

namespace Fixings23Autocall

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

def contract := thresholdContract .autocall fixing2 fixing3

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem first_put_pieces : ∀ (i : Fin 11) j,
    (firstGrid.cell j).verifyThreshold ((fixing2.puts i).strike / fixing2.forward) = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem last_put_pieces : ∀ (i : Fin 11) j,
    (lastGrid.cell j).verifyThreshold ((fixing3.puts i).strike / fixing3.forward) = true :=
  by decide +kernel

namespace High

def payout : Unit → ThresholdPayoff := fun _ => contract

def data := outerMarket fixing2 fixing3 firstGrid.cell lastGrid.cell (fun (_ : Unit) => ()) payout

private abbrev Row := TransportRows Unit Unit (Fin 12) (Fin 13) Quote Empty

private def multipliers : Row → ℚ
  | .inl ((), .inl false) => (64909 / 62500)
  | .inl ((), .inr (.inr (.inl ⟨5, _⟩))) => (-269190409091 / 250000000000)
  | .inl ((), .inr (.inr (.inr ⟨0, _⟩))) => (2691153 / 250000)
  | .inl ((), .inr (.inr (.inr ⟨1, _⟩))) => (-16577923090909 / 1000000000000)
  | .inl ((), .inr (.inr (.inr ⟨2, _⟩))) => (947309890909 / 200000000000)
  | .inl ((), .inr (.inr (.inr ⟨6, _⟩))) => (432507272727 / 1000000000000)
  | .inl ((), .inr (.inr (.inr ⟨7, _⟩))) => (161063590909 / 250000000000)
  | .inr (.inl ((), .inl (2, false))) => (3541115413 / 25000000000)
  | .inr (.inl ((), .inl (2, true))) => (66099503293 / 500000000000)
  | .inr (.inl ((), .inl (3, false))) => (66099503293 / 500000000000)
  | .inr (.inl ((), .inl (3, true))) => (108584981751 / 1000000000000)
  | .inr (.inl ((), .inl (4, false))) => (108584981751 / 1000000000000)
  | .inr (.inl ((), .inl (4, true))) => (16994191383 / 200000000000)
  | .inr (.inl ((), .inl (5, false))) => (16994191383 / 200000000000)
  | .inr (.inl ((), .inl (5, true))) => (766961651 / 12500000000)
  | .inr (.inl ((), .inl (6, false))) => (766961651 / 12500000000)
  | .inr (.inl ((), .inl (6, true))) => (7548581449 / 200000000000)
  | .inr (.inl ((), .inl (7, false))) => (7548581449 / 200000000000)
  | .inr (.inl ((), .inl (7, true))) => (14128882409 / 1000000000000)
  | .inr (.inl ((), .inl (8, false))) => (14128882409 / 1000000000000)
  | .inr (.inl ((), .inr (0, true))) => (269190409091 / 250000000000)
  | .inr (.inl ((), .inr (1, true))) => (269190409091 / 250000000000)
  | .inr (.inl ((), .inr (2, true))) => (269190409091 / 250000000000)
  | .inr (.inl ((), .inr (3, true))) => (269190409091 / 250000000000)
  | .inr (.inl ((), .inr (4, true))) => (269190409091 / 250000000000)
  | .inr (.inl ((), .inr (5, true))) => (269190409091 / 250000000000)
  | .inr (.inl ((), .inr (6, false))) => (64909 / 62500)
  | .inr (.inl ((), .inr (7, false))) => (64909 / 62500)
  | .inr (.inl ((), .inr (8, false))) => (64909 / 62500)
  | .inr (.inl ((), .inr (9, false))) => (64909 / 62500)
  | .inr (.inl ((), .inr (10, false))) => (64909 / 62500)
  | .inr (.inl ((), .inr (11, false))) => (64909 / 62500)
  | _ => 0

def certificate : UpperCertificate Row ℚ where
  multiplier := multipliers
  rowCap i := ((data.linearProblem.rows i).support (multipliers i)).getD 0
  residualBound := (10967 / 11365400000000000)

def bound : ℚ := (21246157343229292908277 / 20710168264800000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : data.verifyTransportUpper certificate bound = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem payoff_pieces : ∀ h, (payout h).verifyPieces firstGrid.cell lastGrid.cell = true := by
  decide +kernel

theorem witness_gap :
    0 ≤ bound - (DufetelleMath.Examples.ArchivedSPXPrimal.February0939.Fixings23Autocall.highLaw.price DufetelleMath.Examples.ArchivedSPXPrimal.February0939.Fixings23Autocall.contract) ∧ bound - (DufetelleMath.Examples.ArchivedSPXPrimal.February0939.Fixings23Autocall.highLaw.price DufetelleMath.Examples.ArchivedSPXPrimal.February0939.Fixings23Autocall.contract) ≤ (1 / 100000 : ℚ) := by
  rw [DufetelleMath.Examples.ArchivedSPXPrimal.February0939.Fixings23Autocall.high_price]
  decide +kernel

theorem price_bound {Ω : Type*} [MeasurableSpace Ω] (law : FixingLaw fixing2 fixing3 Ω) :
    law.price contract ≤ (bound : ℝ) := by
  have hbound := outerMarket_bounds_laws fixing2 fixing3 firstGrid lastGrid
    (fun (_ : Unit) => ()) payout (fun _ => ()) (fun _ => law) (fun _ => FixingLaw.SameMarginals.refl law)
    first_put_pieces last_put_pieces payoff_pieces accepted
  simpa [payout] using hbound

end High

namespace Low

def payout : Unit → ThresholdPayoff := fun _ => contract.scale (-1)

def data := outerMarket fixing2 fixing3 firstGrid.cell lastGrid.cell (fun (_ : Unit) => ()) payout

private abbrev Row := TransportRows Unit Unit (Fin 12) (Fin 13) Quote Empty

private def multipliers : Row → ℚ
  | .inl ((), .inl false) => (-64909 / 62500)
  | .inl ((), .inr (.inl (⟨5, _⟩, false))) => (54480689991 / 31250000000)
  | .inl ((), .inr (.inr (.inl ⟨4, _⟩))) => (54480689991 / 31250000000)
  | .inl ((), .inr (.inr (.inl ⟨5, _⟩))) => (-54480689991 / 31250000000)
  | .inl ((), .inr (.inr (.inr ⟨1, _⟩))) => (-1347316509091 / 200000000000)
  | .inl ((), .inr (.inr (.inr ⟨2, _⟩))) => (7769800727273 / 1000000000000)
  | .inr (.inl ((), .inl (0, false))) => (26919 / 25000)
  | .inr (.inl ((), .inl (0, true))) => (38611090909 / 200000000000)
  | .inr (.inl ((), .inl (1, false))) => (38611090909 / 200000000000)
  | .inr (.inl ((), .inl (1, true))) => (8973 / 50000)
  | .inr (.inl ((), .inr (0, false))) => (-26919 / 25000)
  | .inr (.inl ((), .inr (1, false))) => (-26919 / 25000)
  | .inr (.inl ((), .inr (2, false))) => (-26919 / 25000)
  | .inr (.inl ((), .inr (3, false))) => (-26919 / 25000)
  | .inr (.inl ((), .inr (4, false))) => (-26919 / 25000)
  | .inr (.inl ((), .inr (5, false))) => (-26919 / 25000)
  | .inr (.inl ((), .inr (6, false))) => (-64909 / 62500)
  | .inr (.inl ((), .inr (7, false))) => (-64909 / 62500)
  | .inr (.inl ((), .inr (8, false))) => (-64909 / 62500)
  | .inr (.inl ((), .inr (9, false))) => (-64909 / 62500)
  | .inr (.inl ((), .inr (10, false))) => (-64909 / 62500)
  | .inr (.inl ((), .inr (11, false))) => (-64909 / 62500)
  | _ => 0

def certificate : UpperCertificate Row ℚ where
  multiplier := multipliers
  rowCap i := ((data.linearProblem.rows i).support (multipliers i)).getD 0
  residualBound := (1 / 2200000000000)

def bound : ℚ := (-3593451391293793586219 / 3616061125600000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : data.verifyTransportUpper certificate bound = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem payoff_pieces : ∀ h, (payout h).verifyPieces firstGrid.cell lastGrid.cell = true := by
  decide +kernel

theorem witness_gap :
    0 ≤ bound - (-DufetelleMath.Examples.ArchivedSPXPrimal.February0939.Fixings23Autocall.lowLaw.price DufetelleMath.Examples.ArchivedSPXPrimal.February0939.Fixings23Autocall.contract) ∧ bound - (-DufetelleMath.Examples.ArchivedSPXPrimal.February0939.Fixings23Autocall.lowLaw.price DufetelleMath.Examples.ArchivedSPXPrimal.February0939.Fixings23Autocall.contract) ≤ (1 / 100000 : ℚ) := by
  rw [DufetelleMath.Examples.ArchivedSPXPrimal.February0939.Fixings23Autocall.low_price]
  decide +kernel

theorem price_bound {Ω : Type*} [MeasurableSpace Ω] (law : FixingLaw fixing2 fixing3 Ω) :
    -law.price contract ≤ (bound : ℝ) := by
  have hbound := outerMarket_bounds_laws fixing2 fixing3 firstGrid lastGrid
    (fun (_ : Unit) => ()) payout (fun _ => ()) (fun _ => law) (fun _ => FixingLaw.SameMarginals.refl law)
    first_put_pieces last_put_pieces payoff_pieces accepted
  simpa [payout] using hbound

end Low

namespace Dependence

def payout : Bool → ThresholdPayoff := fun h => if h then contract.scale (-1) else contract

def data := outerMarket fixing2 fixing3 firstGrid.cell lastGrid.cell (fun (_ : Bool) => ()) payout

private abbrev Row := TransportRows Unit Bool (Fin 12) (Fin 13) Quote Empty

private def multipliers : Row → ℚ
  | .inl ((), .inr (.inl (⟨5, _⟩, false))) => (748622708897 / 500000000000)
  | .inl ((), .inr (.inr (.inl ⟨4, _⟩))) => (748622708897 / 500000000000)
  | .inl ((), .inr (.inr (.inl ⟨5, _⟩))) => (-370551904497 / 125000000000)
  | .inl ((), .inr (.inr (.inr ⟨0, _⟩))) => (108487909091 / 250000000000)
  | .inl ((), .inr (.inr (.inr ⟨1, _⟩))) => (-867903272727 / 1000000000000)
  | .inl ((), .inr (.inr (.inr ⟨2, _⟩))) => (108487909091 / 250000000000)
  | .inl ((), .inr (.inr (.inr ⟨6, _⟩))) => (733584909091 / 500000000000)
  | .inr (.inl (false, .inl (0, false))) => (1409699909091 / 1000000000000)
  | .inr (.inl (false, .inl (0, true))) => (64909 / 62500)
  | .inr (.inl (false, .inl (1, false))) => (64909 / 62500)
  | .inr (.inl (false, .inl (1, true))) => (64909 / 62500)
  | .inr (.inl (false, .inl (2, false))) => (1212293909091 / 1000000000000)
  | .inr (.inl (false, .inl (2, true))) => (239884709091 / 200000000000)
  | .inr (.inl (false, .inl (3, false))) => (239884709091 / 200000000000)
  | .inr (.inl (false, .inl (3, true))) => (291811909091 / 250000000000)
  | .inr (.inl (false, .inl (4, false))) => (291811909091 / 250000000000)
  | .inr (.inl (false, .inl (4, true))) => (1135071727273 / 1000000000000)
  | .inr (.inl (false, .inl (5, false))) => (1135071727273 / 1000000000000)
  | .inr (.inl (false, .inl (5, true))) => (551447909091 / 500000000000)
  | .inr (.inl (false, .inl (6, false))) => (551447909091 / 500000000000)
  | .inr (.inl (false, .inl (6, true))) => (1070719909091 / 1000000000000)
  | .inr (.inl (false, .inl (7, false))) => (1070719909091 / 1000000000000)
  | .inr (.inl (false, .inl (7, true))) => (64909 / 62500)
  | .inr (.inl (false, .inl (8, false))) => (64909 / 62500)
  | .inr (.inl (false, .inl (8, true))) => (64909 / 62500)
  | .inr (.inl (false, .inl (9, false))) => (64909 / 62500)
  | .inr (.inl (false, .inl (9, true))) => (64909 / 62500)
  | .inr (.inl (false, .inl (10, false))) => (64909 / 62500)
  | .inr (.inl (false, .inl (10, true))) => (64909 / 62500)
  | .inr (.inl (false, .inl (11, false))) => (64909 / 62500)
  | .inr (.inl (false, .inl (11, true))) => (64909 / 62500)
  | .inr (.inl (false, .inl (12, false))) => (64909 / 62500)
  | .inr (.inl (false, .inr (0, false))) => (-1409699909091 / 1000000000000)
  | .inr (.inl (false, .inr (0, true))) => (733584909091 / 500000000000)
  | .inr (.inl (false, .inr (1, false))) => (-1409699909091 / 1000000000000)
  | .inr (.inl (false, .inr (1, true))) => (733584909091 / 500000000000)
  | .inr (.inl (false, .inr (2, false))) => (-1409699909091 / 1000000000000)
  | .inr (.inl (false, .inr (2, true))) => (733584909091 / 500000000000)
  | .inr (.inl (false, .inr (3, false))) => (-1409699909091 / 1000000000000)
  | .inr (.inl (false, .inr (3, true))) => (733584909091 / 500000000000)
  | .inr (.inl (false, .inr (4, false))) => (-1409699909091 / 1000000000000)
  | .inr (.inl (false, .inr (4, true))) => (733584909091 / 500000000000)
  | .inr (.inl (false, .inr (5, false))) => (-1409699909091 / 1000000000000)
  | .inr (.inl (false, .inr (5, true))) => (733584909091 / 500000000000)
  | .inr (.inl (true, .inl (0, false))) => (4777 / 125000)
  | .inr (.inl (true, .inl (0, true))) => (-169097709091 / 200000000000)
  | .inr (.inl (true, .inl (1, false))) => (-169097709091 / 200000000000)
  | .inr (.inl (true, .inl (1, true))) => (-214771 / 250000)
  | .inr (.inl (true, .inl (2, false))) => (-64909 / 62500)
  | .inr (.inl (true, .inl (2, true))) => (-514513590909 / 500000000000)
  | .inr (.inl (true, .inl (3, false))) => (-64909 / 62500)
  | .inr (.inl (true, .inl (3, true))) => (-64909 / 62500)
  | .inr (.inl (true, .inl (4, false))) => (-64909 / 62500)
  | .inr (.inl (true, .inl (4, true))) => (-64909 / 62500)
  | .inr (.inl (true, .inl (5, false))) => (-64909 / 62500)
  | .inr (.inl (true, .inl (5, true))) => (-64909 / 62500)
  | .inr (.inl (true, .inl (6, false))) => (-64909 / 62500)
  | .inr (.inl (true, .inl (6, true))) => (-64909 / 62500)
  | .inr (.inl (true, .inl (7, false))) => (-64909 / 62500)
  | .inr (.inl (true, .inl (7, true))) => (-64909 / 62500)
  | .inr (.inl (true, .inl (8, false))) => (-64909 / 62500)
  | .inr (.inl (true, .inl (8, true))) => (-64909 / 62500)
  | .inr (.inl (true, .inl (9, false))) => (-64909 / 62500)
  | .inr (.inl (true, .inl (9, true))) => (-64909 / 62500)
  | .inr (.inl (true, .inl (10, false))) => (-64909 / 62500)
  | .inr (.inl (true, .inl (10, true))) => (-64909 / 62500)
  | .inr (.inl (true, .inl (11, false))) => (-64909 / 62500)
  | .inr (.inl (true, .inl (11, true))) => (-64909 / 62500)
  | .inr (.inl (true, .inl (12, false))) => (-64909 / 62500)
  | .inr (.inl (true, .inr (0, false))) => (-4777 / 125000)
  | .inr (.inl (true, .inr (1, false))) => (-4777 / 125000)
  | .inr (.inl (true, .inr (2, false))) => (-4777 / 125000)
  | .inr (.inl (true, .inr (3, false))) => (-4777 / 125000)
  | .inr (.inl (true, .inr (4, false))) => (-4777 / 125000)
  | .inr (.inl (true, .inr (5, false))) => (-4777 / 125000)
  | _ => 0

def certificate : UpperCertificate Row ℚ where
  multiplier := multipliers
  rowCap i := ((data.linearProblem.rows i).support (multipliers i)).getD 0
  residualBound := (69153 / 113654000000000000)

def bound : ℚ := (218004911684766465911 / 11505649036000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : data.verifyTransportUpper certificate bound = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem payoff_pieces : ∀ h, (payout h).verifyPieces firstGrid.cell lastGrid.cell = true := by
  decide +kernel

theorem witness_gap :
    0 ≤ bound - (DufetelleMath.Examples.ArchivedSPXPrimal.February0939.Fixings23Autocall.pairLeft.price DufetelleMath.Examples.ArchivedSPXPrimal.February0939.Fixings23Autocall.contract - DufetelleMath.Examples.ArchivedSPXPrimal.February0939.Fixings23Autocall.pairRight.price DufetelleMath.Examples.ArchivedSPXPrimal.February0939.Fixings23Autocall.contract) ∧ bound - (DufetelleMath.Examples.ArchivedSPXPrimal.February0939.Fixings23Autocall.pairLeft.price DufetelleMath.Examples.ArchivedSPXPrimal.February0939.Fixings23Autocall.contract - DufetelleMath.Examples.ArchivedSPXPrimal.February0939.Fixings23Autocall.pairRight.price DufetelleMath.Examples.ArchivedSPXPrimal.February0939.Fixings23Autocall.contract) ≤ (1 / 100000 : ℚ) := by
  rw [DufetelleMath.Examples.ArchivedSPXPrimal.February0939.Fixings23Autocall.price_gap]
  decide +kernel

theorem price_bound {Ω : Type*} [MeasurableSpace Ω] (left right : FixingLaw fixing2 fixing3 Ω)
    (hcommon : left.SameMarginals right) :
    left.price contract - right.price contract ≤ (bound : ℝ) := by
  let laws := fun h : Bool => if h then right else left
  have h (h : Bool) : (laws h).SameMarginals (laws false) := by
    cases h
    · exact FixingLaw.SameMarginals.refl left
    · exact hcommon.symm
  have hbound := outerMarket_bounds_laws fixing2 fixing3 firstGrid lastGrid
    (fun (_ : Bool) => ()) payout (fun _ => false) laws h
    first_put_pieces last_put_pieces payoff_pieces accepted
  simpa [laws, payout, Fintype.sum_bool, sub_eq_add_neg, add_comm] using hbound

end Dependence

end Fixings23Autocall

namespace Fixings23Memory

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

def contract := thresholdContract .memory fixing2 fixing3

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem first_put_pieces : ∀ (i : Fin 11) j,
    (firstGrid.cell j).verifyThreshold ((fixing2.puts i).strike / fixing2.forward) = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem last_put_pieces : ∀ (i : Fin 11) j,
    (lastGrid.cell j).verifyThreshold ((fixing3.puts i).strike / fixing3.forward) = true :=
  by decide +kernel

namespace High

def payout : Unit → ThresholdPayoff := fun _ => contract

def data := outerMarket fixing2 fixing3 firstGrid.cell lastGrid.cell (fun (_ : Unit) => ()) payout

private abbrev Row := TransportRows Unit Unit (Fin 13) (Fin 14) Quote Empty

private def multipliers : Row → ℚ
  | .inl ((), .inl false) => (514279 / 500000)
  | .inl ((), .inr (.inl (⟨3, _⟩, false))) => (86290814991 / 100000000000)
  | .inl ((), .inr (.inl (⟨4, _⟩, false))) => (234574720891 / 200000000000)
  | .inl ((), .inr (.inl (⟨5, _⟩, true))) => (234574720891 / 1000000000000)
  | .inl ((), .inr (.inr (.inl ⟨2, _⟩))) => (86290814991 / 100000000000)
  | .inl ((), .inr (.inr (.inl ⟨3, _⟩))) => (-703724162673 / 500000000000)
  | .inl ((), .inr (.inr (.inl ⟨4, _⟩))) => (234574720891 / 1000000000000)
  | .inl ((), .inr (.inr (.inl ⟨5, _⟩))) => (-756251738183 / 1000000000000)
  | .inl ((), .inr (.inr (.inr ⟨0, _⟩))) => (215959944529 / 40000000000)
  | .inl ((), .inr (.inr (.inr ⟨1, _⟩))) => (-6386543762833 / 1000000000000)
  | .inl ((), .inr (.inr (.inr ⟨3, _⟩))) => (-47203225873 / 500000000000)
  | .inl ((), .inr (.inr (.inr ⟨4, _⟩))) => (983400539 / 62500000000)
  | .inl ((), .inr (.inr (.inr ⟨5, _⟩))) => (61993090909 / 200000000000)
  | .inl ((), .inr (.inr (.inr ⟨6, _⟩))) => (236763956439 / 1000000000000)
  | .inl ((), .inr (.inr (.inr ⟨7, _⟩))) => (32467986359 / 62500000000)
  | .inr (.inl ((), .inl (2, false))) => (35520977819 / 500000000000)
  | .inr (.inl ((), .inl (2, true))) => (16101983747 / 250000000000)
  | .inr (.inl ((), .inl (3, false))) => (16101983747 / 250000000000)
  | .inr (.inl ((), .inl (3, true))) => (47822883363 / 1000000000000)
  | .inr (.inl ((), .inl (4, false))) => (47822883363 / 1000000000000)
  | .inr (.inl ((), .inl (4, true))) => (17277421031 / 500000000000)
  | .inr (.inl ((), .inl (5, false))) => (39709921031 / 500000000000)
  | .inr (.inl ((), .inl (5, true))) => (74743286283 / 1000000000000)
  | .inr (.inl ((), .inl (6, false))) => (75088351247 / 1000000000000)
  | .inr (.inl ((), .inl (6, true))) => (10272101477 / 200000000000)
  | .inr (.inl ((), .inl (7, false))) => (10272101477 / 200000000000)
  | .inr (.inl ((), .inl (7, true))) => (27977728487 / 1000000000000)
  | .inr (.inl ((), .inl (8, false))) => (27977728487 / 1000000000000)
  | .inr (.inl ((), .inl (8, true))) => (11392676861 / 1000000000000)
  | .inr (.inl ((), .inl (9, false))) => (11392676861 / 1000000000000)
  | .inr (.inl ((), .inr (0, true))) => (1066217192729 / 1000000000000)
  | .inr (.inl ((), .inr (1, true))) => (1066217192729 / 1000000000000)
  | .inr (.inl ((), .inr (2, true))) => (1066217192729 / 1000000000000)
  | .inr (.inl ((), .inr (3, true))) => (1066217192729 / 1000000000000)
  | .inr (.inl ((), .inr (4, false))) => (74787 / 250000)
  | .inr (.inl ((), .inr (4, true))) => (756251738183 / 1000000000000)
  | .inr (.inl ((), .inr (5, false))) => (74787 / 250000)
  | .inr (.inl ((), .inr (5, true))) => (756251738183 / 1000000000000)
  | .inr (.inl ((), .inr (6, false))) => (74787 / 250000)
  | .inr (.inl ((), .inr (6, true))) => (756251738183 / 1000000000000)
  | .inr (.inl ((), .inr (7, false))) => (514279 / 500000)
  | .inr (.inl ((), .inr (8, false))) => (514279 / 500000)
  | .inr (.inl ((), .inr (9, false))) => (514279 / 500000)
  | .inr (.inl ((), .inr (10, false))) => (514279 / 500000)
  | .inr (.inl ((), .inr (11, false))) => (514279 / 500000)
  | .inr (.inl ((), .inr (12, false))) => (514279 / 500000)
  | _ => 0

def certificate : UpperCertificate Row ℚ where
  multiplier := multipliers
  rowCap i := ((data.linearProblem.rows i).support (multipliers i)).getD 0
  residualBound := (42871 / 22730800000000000)

def bound : ℚ := (20929187241861536214049 / 20710168264800000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : data.verifyTransportUpper certificate bound = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem payoff_pieces : ∀ h, (payout h).verifyPieces firstGrid.cell lastGrid.cell = true := by
  decide +kernel

theorem witness_gap :
    0 ≤ bound - (DufetelleMath.Examples.ArchivedSPXPrimal.February0939.Fixings23Memory.highLaw.price DufetelleMath.Examples.ArchivedSPXPrimal.February0939.Fixings23Memory.contract) ∧ bound - (DufetelleMath.Examples.ArchivedSPXPrimal.February0939.Fixings23Memory.highLaw.price DufetelleMath.Examples.ArchivedSPXPrimal.February0939.Fixings23Memory.contract) ≤ (1 / 100000 : ℚ) := by
  rw [DufetelleMath.Examples.ArchivedSPXPrimal.February0939.Fixings23Memory.high_price]
  decide +kernel

theorem price_bound {Ω : Type*} [MeasurableSpace Ω] (law : FixingLaw fixing2 fixing3 Ω) :
    law.price contract ≤ (bound : ℝ) := by
  have hbound := outerMarket_bounds_laws fixing2 fixing3 firstGrid lastGrid
    (fun (_ : Unit) => ()) payout (fun _ => ()) (fun _ => law) (fun _ => FixingLaw.SameMarginals.refl law)
    first_put_pieces last_put_pieces payoff_pieces accepted
  simpa [payout] using hbound

end High

namespace Low

def payout : Unit → ThresholdPayoff := fun _ => contract.scale (-1)

def data := outerMarket fixing2 fixing3 firstGrid.cell lastGrid.cell (fun (_ : Unit) => ()) payout

private abbrev Row := TransportRows Unit Unit (Fin 13) (Fin 14) Quote Empty

private def multipliers : Row → ℚ
  | .inl ((), .inl false) => (-514279 / 500000)
  | .inl ((), .inr (.inl (⟨5, _⟩, true))) => (1366659 / 1000000)
  | .inl ((), .inr (.inl (⟨6, _⟩, false))) => (340133790891 / 1000000000000)
  | .inl ((), .inr (.inl (⟨11, _⟩, false))) => (4228155501 / 1000000000000)
  | .inl ((), .inr (.inr (.inl ⟨3, _⟩))) => (-1366659 / 1000000)
  | .inl ((), .inr (.inr (.inl ⟨4, _⟩))) => (1706792790891 / 1000000000000)
  | .inl ((), .inr (.inr (.inl ⟨5, _⟩))) => (-150710457557 / 1000000000000)
  | .inl ((), .inr (.inr (.inl ⟨9, _⟩))) => (4228155501 / 1000000000000)
  | .inl ((), .inr (.inr (.inl ⟨10, _⟩))) => (-96825744417 / 500000000000)
  | .inl ((), .inr (.inr (.inr ⟨1, _⟩))) => (-737028969697 / 250000000000)
  | .inl ((), .inr (.inr (.inr ⟨2, _⟩))) => (3791910727273 / 1000000000000)
  | .inl ((), .inr (.inr (.inr ⟨10, _⟩))) => (189423333333 / 1000000000000)
  | .inr (.inl ((), .inl (0, false))) => (102691 / 100000)
  | .inr (.inl ((), .inl (0, true))) => (28641090909 / 200000000000)
  | .inr (.inl ((), .inl (1, false))) => (28641090909 / 200000000000)
  | .inr (.inl ((), .inl (1, true))) => (12961 / 100000)
  | .inr (.inl ((), .inl (2, false))) => (39049166667 / 1000000000000)
  | .inr (.inl ((), .inl (2, true))) => (2991 / 80000)
  | .inr (.inl ((), .inl (3, false))) => (2991 / 80000)
  | .inr (.inl ((), .inl (3, true))) => (33233333333 / 1000000000000)
  | .inr (.inl ((), .inl (4, false))) => (33233333333 / 1000000000000)
  | .inr (.inl ((), .inl (4, true))) => (2991 / 100000)
  | .inr (.inl ((), .inl (5, false))) => (2991 / 100000)
  | .inr (.inl ((), .inl (5, true))) => (29079166667 / 1000000000000)
  | .inr (.inl ((), .inl (6, false))) => (29079166667 / 1000000000000)
  | .inr (.inl ((), .inl (6, true))) => (997 / 40000)
  | .inr (.inl ((), .inl (7, false))) => (997 / 40000)
  | .inr (.inl ((), .inl (7, true))) => (20770833333 / 1000000000000)
  | .inr (.inl ((), .inl (8, false))) => (20770833333 / 1000000000000)
  | .inr (.inl ((), .inl (8, true))) => (16616666667 / 1000000000000)
  | .inr (.inl ((), .inl (9, false))) => (16616666667 / 1000000000000)
  | .inr (.inl ((), .inl (9, true))) => (997 / 80000)
  | .inr (.inl ((), .inl (10, false))) => (997 / 80000)
  | .inr (.inl ((), .inl (10, true))) => (8308333333 / 1000000000000)
  | .inr (.inl ((), .inl (11, false))) => (8308333333 / 1000000000000)
  | .inr (.inl ((), .inl (11, true))) => (4154166667 / 1000000000000)
  | .inr (.inl ((), .inl (12, false))) => (4154166667 / 1000000000000)
  | .inr (.inl ((), .inr (0, false))) => (-102691 / 100000)
  | .inr (.inl ((), .inr (1, false))) => (-102691 / 100000)
  | .inr (.inl ((), .inr (2, false))) => (-102691 / 100000)
  | .inr (.inl ((), .inr (3, false))) => (-102691 / 100000)
  | .inr (.inl ((), .inr (4, false))) => (-102691 / 100000)
  | .inr (.inl ((), .inr (5, false))) => (-264217 / 250000)
  | .inr (.inl ((), .inr (6, false))) => (-264217 / 250000)
  | .inr (.inl ((), .inr (7, false))) => (-1232112166667 / 1000000000000)
  | .inr (.inl ((), .inr (7, true))) => (189423333333 / 1000000000000)
  | .inr (.inl ((), .inr (8, false))) => (-1232112166667 / 1000000000000)
  | .inr (.inl ((), .inr (8, true))) => (189423333333 / 1000000000000)
  | .inr (.inl ((), .inr (9, false))) => (-1232112166667 / 1000000000000)
  | .inr (.inl ((), .inr (9, true))) => (189423333333 / 1000000000000)
  | .inr (.inl ((), .inr (10, false))) => (-1232112166667 / 1000000000000)
  | .inr (.inl ((), .inr (10, true))) => (189423333333 / 1000000000000)
  | .inr (.inl ((), .inr (11, false))) => (-1232112166667 / 1000000000000)
  | .inr (.inl ((), .inr (11, true))) => (189423333333 / 1000000000000)
  | .inr (.inl ((), .inr (12, false))) => (-514279 / 500000)
  | _ => 0

def certificate : UpperCertificate Row ℚ where
  multiplier := multipliers
  rowCap i := ((data.linearProblem.rows i).support (multipliers i)).getD 0
  residualBound := (229637 / 227308000000000000)

def bound : ℚ := (-101866866784638585782839 / 103550841324000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : data.verifyTransportUpper certificate bound = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem payoff_pieces : ∀ h, (payout h).verifyPieces firstGrid.cell lastGrid.cell = true := by
  decide +kernel

theorem witness_gap :
    0 ≤ bound - (-DufetelleMath.Examples.ArchivedSPXPrimal.February0939.Fixings23Memory.lowLaw.price DufetelleMath.Examples.ArchivedSPXPrimal.February0939.Fixings23Memory.contract) ∧ bound - (-DufetelleMath.Examples.ArchivedSPXPrimal.February0939.Fixings23Memory.lowLaw.price DufetelleMath.Examples.ArchivedSPXPrimal.February0939.Fixings23Memory.contract) ≤ (1 / 100000 : ℚ) := by
  rw [DufetelleMath.Examples.ArchivedSPXPrimal.February0939.Fixings23Memory.low_price]
  decide +kernel

theorem price_bound {Ω : Type*} [MeasurableSpace Ω] (law : FixingLaw fixing2 fixing3 Ω) :
    -law.price contract ≤ (bound : ℝ) := by
  have hbound := outerMarket_bounds_laws fixing2 fixing3 firstGrid lastGrid
    (fun (_ : Unit) => ()) payout (fun _ => ()) (fun _ => law) (fun _ => FixingLaw.SameMarginals.refl law)
    first_put_pieces last_put_pieces payoff_pieces accepted
  simpa [payout] using hbound

end Low

namespace Dependence

def payout : Bool → ThresholdPayoff := fun h => if h then contract.scale (-1) else contract

def data := outerMarket fixing2 fixing3 firstGrid.cell lastGrid.cell (fun (_ : Bool) => ()) payout

private abbrev Row := TransportRows Unit Bool (Fin 13) (Fin 14) Quote Empty

private def multipliers : Row → ℚ
  | .inl ((), .inr (.inl (⟨4, _⟩, false))) => (28507166437 / 125000000000)
  | .inl ((), .inr (.inl (⟨5, _⟩, true))) => (45611466299 / 1000000000000)
  | .inl ((), .inr (.inl (⟨6, _⟩, false))) => (1110632751227 / 1000000000000)
  | .inl ((), .inr (.inl (⟨11, _⟩, false))) => (362988439 / 1000000000000)
  | .inl ((), .inr (.inr (.inl ⟨3, _⟩))) => (-54733759559 / 200000000000)
  | .inl ((), .inr (.inr (.inl ⟨4, _⟩))) => (1156244217527 / 1000000000000)
  | .inl ((), .inr (.inr (.inl ⟨5, _⟩))) => (-2198955902743 / 1000000000000)
  | .inl ((), .inr (.inr (.inl ⟨9, _⟩))) => (362988439 / 1000000000000)
  | .inl ((), .inr (.inr (.inl ⟨10, _⟩))) => (-16625039377 / 1000000000000)
  | .inl ((), .inr (.inr (.inr ⟨0, _⟩))) => (29942435213 / 100000000000)
  | .inl ((), .inr (.inr (.inr ⟨1, _⟩))) => (-85718841751 / 1000000000000)
  | .inl ((), .inr (.inr (.inr ⟨3, _⟩))) => (-13798053679 / 50000000000)
  | .inl ((), .inr (.inr (.inr ⟨4, _⟩))) => (45993512263 / 1000000000000)
  | .inl ((), .inr (.inr (.inr ⟨5, _⟩))) => (51034147299 / 500000000000)
  | .inl ((), .inr (.inr (.inr ⟨6, _⟩))) => (24611484787 / 20000000000)
  | .inl ((), .inr (.inr (.inr ⟨10, _⟩))) => (8131025469 / 500000000000)
  | .inr (.inl (false, .inl (0, false))) => (1284653629803 / 1000000000000)
  | .inr (.inl (false, .inl (0, true))) => (514279 / 500000)
  | .inr (.inl (false, .inl (1, false))) => (514279 / 500000)
  | .inr (.inl (false, .inl (1, true))) => (514279 / 500000)
  | .inr (.inl (false, .inl (2, false))) => (1127532909091 / 1000000000000)
  | .inr (.inl (false, .inl (2, true))) => (279798590909 / 250000000000)
  | .inr (.inl (false, .inl (3, false))) => (279496469697 / 250000000000)
  | .inr (.inl (false, .inl (3, true))) => (109411830303 / 100000000000)
  | .inr (.inl (false, .inl (4, false))) => (1094655407407 / 1000000000000)
  | .inr (.inl (false, .inl (4, true))) => (134378030303 / 125000000000)
  | .inr (.inl (false, .inl (5, false))) => (1119841647091 / 1000000000000)
  | .inr (.inl (false, .inl (5, true))) => (1113996517987 / 1000000000000)
  | .inr (.inl (false, .inl (6, false))) => (1113996517987 / 1000000000000)
  | .inr (.inl (false, .inl (6, true))) => (271192718117 / 250000000000)
  | .inr (.inl (false, .inl (7, false))) => (271192718117 / 250000000000)
  | .inr (.inl (false, .inl (7, true))) => (263886306737 / 250000000000)
  | .inr (.inl (false, .inl (8, false))) => (263886306737 / 250000000000)
  | .inr (.inl (false, .inl (8, true))) => (514279 / 500000)
  | .inr (.inl (false, .inl (9, false))) => (514279 / 500000)
  | .inr (.inl (false, .inl (9, true))) => (514279 / 500000)
  | .inr (.inl (false, .inl (10, false))) => (514279 / 500000)
  | .inr (.inl (false, .inl (10, true))) => (514279 / 500000)
  | .inr (.inl (false, .inl (11, false))) => (514279 / 500000)
  | .inr (.inl (false, .inl (11, true))) => (514279 / 500000)
  | .inr (.inl (false, .inl (12, false))) => (514279 / 500000)
  | .inr (.inl (false, .inl (12, true))) => (514279 / 500000)
  | .inr (.inl (false, .inl (13, false))) => (514279 / 500000)
  | .inr (.inl (false, .inr (0, false))) => (-1284653629803 / 1000000000000)
  | .inr (.inl (false, .inr (0, true))) => (333160633487 / 250000000000)
  | .inr (.inl (false, .inr (1, false))) => (-1284653629803 / 1000000000000)
  | .inr (.inl (false, .inr (1, true))) => (333160633487 / 250000000000)
  | .inr (.inl (false, .inr (2, false))) => (-1284653629803 / 1000000000000)
  | .inr (.inl (false, .inr (2, true))) => (333160633487 / 250000000000)
  | .inr (.inl (false, .inr (3, false))) => (-1284653629803 / 1000000000000)
  | .inr (.inl (false, .inr (3, true))) => (333160633487 / 250000000000)
  | .inr (.inl (false, .inr (4, false))) => (-1045730909091 / 1000000000000)
  | .inr (.inl (false, .inr (4, true))) => (217664630303 / 200000000000)
  | .inr (.inl (false, .inr (5, false))) => (-1045730909091 / 1000000000000)
  | .inr (.inl (false, .inr (5, true))) => (217664630303 / 200000000000)
  | .inr (.inl (false, .inr (6, false))) => (-1045730909091 / 1000000000000)
  | .inr (.inl (false, .inr (6, true))) => (217664630303 / 200000000000)
  | .inr (.inl (true, .inl (0, false))) => (15827187289 / 1000000000000)
  | .inr (.inl (true, .inl (0, true))) => (-433938679083 / 500000000000)
  | .inr (.inl (true, .inl (1, false))) => (-433938679083 / 500000000000)
  | .inr (.inl (true, .inl (1, true))) => (-881472812711 / 1000000000000)
  | .inr (.inl (true, .inl (2, false))) => (-981172812711 / 1000000000000)
  | .inr (.inl (true, .inl (2, true))) => (-981172812711 / 1000000000000)
  | .inr (.inl (true, .inl (3, false))) => (-979964327863 / 1000000000000)
  | .inr (.inl (true, .inl (3, true))) => (-981172812711 / 1000000000000)
  | .inr (.inl (true, .inl (4, false))) => (-981172812711 / 1000000000000)
  | .inr (.inl (true, .inl (4, true))) => (-981172812711 / 1000000000000)
  | .inr (.inl (true, .inl (5, false))) => (-512995108689 / 500000000000)
  | .inr (.inl (true, .inl (5, true))) => (-1026061544673 / 1000000000000)
  | .inr (.inl (true, .inl (6, false))) => (-6406580497 / 6250000000)
  | .inr (.inl (true, .inl (6, true))) => (-256604545287 / 250000000000)
  | .inr (.inl (true, .inl (7, false))) => (-256604545287 / 250000000000)
  | .inr (.inl (true, .inl (7, true))) => (-128346852203 / 125000000000)
  | .inr (.inl (true, .inl (8, false))) => (-128346852203 / 125000000000)
  | .inr (.inl (true, .inl (8, true))) => (-1027131454099 / 1000000000000)
  | .inr (.inl (true, .inl (9, false))) => (-1027131454099 / 1000000000000)
  | .inr (.inl (true, .inl (9, true))) => (-513744045287 / 500000000000)
  | .inr (.inl (true, .inl (10, false))) => (-513744045287 / 500000000000)
  | .inr (.inl (true, .inl (10, true))) => (-1027844727049 / 1000000000000)
  | .inr (.inl (true, .inl (11, false))) => (-1027844727049 / 1000000000000)
  | .inr (.inl (true, .inl (11, true))) => (-41128054541 / 40000000000)
  | .inr (.inl (true, .inl (12, false))) => (-41128054541 / 40000000000)
  | .inr (.inl (true, .inl (12, true))) => (-514279 / 500000)
  | .inr (.inl (true, .inl (13, false))) => (-514279 / 500000)
  | .inr (.inl (true, .inr (0, false))) => (-15827187289 / 1000000000000)
  | .inr (.inl (true, .inr (1, false))) => (-15827187289 / 1000000000000)
  | .inr (.inl (true, .inr (2, false))) => (-15827187289 / 1000000000000)
  | .inr (.inl (true, .inr (3, false))) => (-15827187289 / 1000000000000)
  | .inr (.inl (true, .inr (4, false))) => (-45785187289 / 1000000000000)
  | .inr (.inl (true, .inr (4, true))) => (16262050937 / 1000000000000)
  | .inr (.inl (true, .inr (5, false))) => (-45785187289 / 1000000000000)
  | .inr (.inl (true, .inr (5, true))) => (16262050937 / 1000000000000)
  | .inr (.inl (true, .inr (6, false))) => (-45785187289 / 1000000000000)
  | .inr (.inl (true, .inr (6, true))) => (16262050937 / 1000000000000)
  | .inr (.inl (true, .inr (7, false))) => (-17475187289 / 1000000000000)
  | .inr (.inl (true, .inr (7, true))) => (8131025469 / 500000000000)
  | .inr (.inl (true, .inr (8, false))) => (-17475187289 / 1000000000000)
  | .inr (.inl (true, .inr (8, true))) => (8131025469 / 500000000000)
  | .inr (.inl (true, .inr (9, false))) => (-17475187289 / 1000000000000)
  | .inr (.inl (true, .inr (9, true))) => (8131025469 / 500000000000)
  | .inr (.inl (true, .inr (10, false))) => (-17475187289 / 1000000000000)
  | .inr (.inl (true, .inr (10, true))) => (8131025469 / 500000000000)
  | .inr (.inl (true, .inr (11, false))) => (-17475187289 / 1000000000000)
  | .inr (.inl (true, .inr (11, true))) => (16262050937 / 1000000000000)
  | _ => 0

def certificate : UpperCertificate Row ℚ where
  multiplier := multipliers
  rowCap i := ((data.linearProblem.rows i).support (multipliers i)).getD 0
  residualBound := (122303 / 113888250000000000)

def bound : ℚ := (900951618061905863519 / 51775420662000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : data.verifyTransportUpper certificate bound = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem payoff_pieces : ∀ h, (payout h).verifyPieces firstGrid.cell lastGrid.cell = true := by
  decide +kernel

theorem witness_gap :
    0 ≤ bound - (DufetelleMath.Examples.ArchivedSPXPrimal.February0939.Fixings23Memory.pairLeft.price DufetelleMath.Examples.ArchivedSPXPrimal.February0939.Fixings23Memory.contract - DufetelleMath.Examples.ArchivedSPXPrimal.February0939.Fixings23Memory.pairRight.price DufetelleMath.Examples.ArchivedSPXPrimal.February0939.Fixings23Memory.contract) ∧ bound - (DufetelleMath.Examples.ArchivedSPXPrimal.February0939.Fixings23Memory.pairLeft.price DufetelleMath.Examples.ArchivedSPXPrimal.February0939.Fixings23Memory.contract - DufetelleMath.Examples.ArchivedSPXPrimal.February0939.Fixings23Memory.pairRight.price DufetelleMath.Examples.ArchivedSPXPrimal.February0939.Fixings23Memory.contract) ≤ (1 / 100000 : ℚ) := by
  rw [DufetelleMath.Examples.ArchivedSPXPrimal.February0939.Fixings23Memory.price_gap]
  decide +kernel

theorem price_bound {Ω : Type*} [MeasurableSpace Ω] (left right : FixingLaw fixing2 fixing3 Ω)
    (hcommon : left.SameMarginals right) :
    left.price contract - right.price contract ≤ (bound : ℝ) := by
  let laws := fun h : Bool => if h then right else left
  have h (h : Bool) : (laws h).SameMarginals (laws false) := by
    cases h
    · exact FixingLaw.SameMarginals.refl left
    · exact hcommon.symm
  have hbound := outerMarket_bounds_laws fixing2 fixing3 firstGrid lastGrid
    (fun (_ : Bool) => ()) payout (fun _ => false) laws h
    first_put_pieces last_put_pieces payoff_pieces accepted
  simpa [laws, payout, Fintype.sum_bool, sub_eq_add_neg, add_comm] using hbound

end Dependence

end Fixings23Memory

end DufetelleMath.Examples.ArchivedSPXDual.February0939
