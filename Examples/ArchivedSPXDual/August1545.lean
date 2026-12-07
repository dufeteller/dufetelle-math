import Examples.ArchivedSPXDual.Common
import Examples.ArchivedSPXPrimal.August1545

/-! SPX continuous upper certificates. Regenerate with `scripts/import_v13_spx_duals.py`. -/

namespace DufetelleMath.Examples.ArchivedSPXDual.August1545

open DufetelleMath.MeasureTheory DufetelleMath.MathematicalFinance DufetelleMath.Optimization

open DufetelleMath.Examples.ArchivedSPXPrimal

open DufetelleMath.Examples.ArchivedSPXPrimal.August1545

namespace Fixings01Autocall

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
  | .inl ((), .inl false) => (10309 / 10000)
  | .inl ((), .inr (.inl (⟨6, _⟩, true))) => (421109 / 625000)
  | .inl ((), .inr (.inr (.inl ⟨5, _⟩))) => (-54067 / 31250)
  | .inl ((), .inr (.inr (.inl ⟨6, _⟩))) => (421109 / 625000)
  | .inl ((), .inr (.inr (.inr ⟨0, _⟩))) => (5942079 / 625000)
  | .inl ((), .inr (.inr (.inr ⟨1, _⟩))) => (-4621617 / 312500)
  | .inl ((), .inr (.inr (.inr ⟨2, _⟩))) => (660231 / 156250)
  | .inl ((), .inr (.inr (.inr ⟨6, _⟩))) => (660231 / 625000)
  | .inr (.inl ((), .inl (2, false))) => (1599669 / 12500000)
  | .inr (.inl ((), .inl (2, true))) => (59247 / 500000)
  | .inr (.inl ((), .inl (3, false))) => (59247 / 500000)
  | .inr (.inl ((), .inl (3, true))) => (59247 / 625000)
  | .inr (.inl ((), .inl (4, false))) => (59247 / 625000)
  | .inr (.inl ((), .inl (4, true))) => (177741 / 2500000)
  | .inr (.inl ((), .inl (5, false))) => (177741 / 2500000)
  | .inr (.inl ((), .inl (5, true))) => (59247 / 1250000)
  | .inr (.inl ((), .inl (6, false))) => (59247 / 1250000)
  | .inr (.inl ((), .inl (6, true))) => (59247 / 2500000)
  | .inr (.inl ((), .inl (7, false))) => (59247 / 2500000)
  | .inr (.inl ((), .inr (0, true))) => (660231 / 625000)
  | .inr (.inl ((), .inr (1, true))) => (660231 / 625000)
  | .inr (.inl ((), .inr (2, true))) => (660231 / 625000)
  | .inr (.inl ((), .inr (3, true))) => (660231 / 625000)
  | .inr (.inl ((), .inr (4, true))) => (660231 / 625000)
  | .inr (.inl ((), .inr (5, true))) => (660231 / 625000)
  | .inr (.inl ((), .inr (6, false))) => (10309 / 10000)
  | .inr (.inl ((), .inr (7, false))) => (10309 / 10000)
  | .inr (.inl ((), .inr (8, false))) => (10309 / 10000)
  | .inr (.inl ((), .inr (9, false))) => (10309 / 10000)
  | .inr (.inl ((), .inr (10, false))) => (10309 / 10000)
  | .inr (.inl ((), .inr (11, false))) => (10309 / 10000)
  | _ => 0

def certificate : UpperCertificate Row ℚ where
  multiplier := multipliers
  rowCap i := ((data.linearProblem.rows i).support (multipliers i)).getD 0
  residualBound := 0

def bound : ℚ := (114545189729 / 110111750000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : data.verifyTransportUpper certificate bound = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem payoff_pieces : ∀ h, (payout h).verifyPieces firstGrid.cell lastGrid.cell = true := by
  decide +kernel

theorem witness_gap :
    0 ≤ bound - (DufetelleMath.Examples.ArchivedSPXPrimal.August1545.Fixings01Autocall.highLaw.price DufetelleMath.Examples.ArchivedSPXPrimal.August1545.Fixings01Autocall.contract) ∧ bound - (DufetelleMath.Examples.ArchivedSPXPrimal.August1545.Fixings01Autocall.highLaw.price DufetelleMath.Examples.ArchivedSPXPrimal.August1545.Fixings01Autocall.contract) ≤ (1 / 100000 : ℚ) := by
  rw [DufetelleMath.Examples.ArchivedSPXPrimal.August1545.Fixings01Autocall.high_price]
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
  | .inl ((), .inl false) => (-10309 / 10000)
  | .inl ((), .inr (.inl (⟨5, _⟩, false))) => (98714559029 / 62500000000)
  | .inl ((), .inr (.inr (.inl ⟨4, _⟩))) => (98714559029 / 62500000000)
  | .inl ((), .inr (.inr (.inl ⟨5, _⟩))) => (-98714559029 / 62500000000)
  | .inl ((), .inr (.inr (.inr ⟨1, _⟩))) => (-3261141 / 500000)
  | .inl ((), .inr (.inr (.inr ⟨2, _⟩))) => (940329 / 125000)
  | .inr (.inl ((), .inl (0, false))) => (533223 / 500000)
  | .inr (.inl ((), .inl (0, true))) => (191206227273 / 1000000000000)
  | .inr (.inl ((), .inl (1, false))) => (191206227273 / 1000000000000)
  | .inr (.inl ((), .inl (1, true))) => (177741 / 1000000)
  | .inr (.inl ((), .inr (0, false))) => (-533223 / 500000)
  | .inr (.inl ((), .inr (1, false))) => (-533223 / 500000)
  | .inr (.inl ((), .inr (2, false))) => (-533223 / 500000)
  | .inr (.inl ((), .inr (3, false))) => (-533223 / 500000)
  | .inr (.inl ((), .inr (4, false))) => (-533223 / 500000)
  | .inr (.inl ((), .inr (5, false))) => (-533223 / 500000)
  | .inr (.inl ((), .inr (6, false))) => (-10309 / 10000)
  | .inr (.inl ((), .inr (7, false))) => (-10309 / 10000)
  | .inr (.inl ((), .inr (8, false))) => (-10309 / 10000)
  | .inr (.inl ((), .inr (9, false))) => (-10309 / 10000)
  | .inr (.inl ((), .inr (10, false))) => (-10309 / 10000)
  | .inr (.inl ((), .inr (11, false))) => (-10309 / 10000)
  | _ => 0

def certificate : UpperCertificate Row ℚ where
  multiplier := multipliers
  rowCap i := ((data.linearProblem.rows i).support (multipliers i)).getD 0
  residualBound := (3 / 11000000000000)

def bound : ℚ := (-2462808335435198057 / 2422458500000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : data.verifyTransportUpper certificate bound = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem payoff_pieces : ∀ h, (payout h).verifyPieces firstGrid.cell lastGrid.cell = true := by
  decide +kernel

theorem witness_gap :
    0 ≤ bound - (-DufetelleMath.Examples.ArchivedSPXPrimal.August1545.Fixings01Autocall.lowLaw.price DufetelleMath.Examples.ArchivedSPXPrimal.August1545.Fixings01Autocall.contract) ∧ bound - (-DufetelleMath.Examples.ArchivedSPXPrimal.August1545.Fixings01Autocall.lowLaw.price DufetelleMath.Examples.ArchivedSPXPrimal.August1545.Fixings01Autocall.contract) ≤ (1 / 100000 : ℚ) := by
  rw [DufetelleMath.Examples.ArchivedSPXPrimal.August1545.Fixings01Autocall.low_price]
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
  | .inl ((), .inr (.inr (.inl ⟨5, _⟩))) => (-1658186375201 / 1000000000000)
  | .inl ((), .inr (.inr (.inr ⟨0, _⟩))) => (657836375201 / 1000000000000)
  | .inl ((), .inr (.inr (.inr ⟨1, _⟩))) => (-657836375201 / 500000000000)
  | .inl ((), .inr (.inr (.inr ⟨2, _⟩))) => (657836375201 / 1000000000000)
  | .inl ((), .inr (.inr (.inr ⟨5, _⟩))) => (285227250241 / 200000000000)
  | .inl ((), .inr (.inr (.inr ⟨6, _⟩))) => (46410024799 / 200000000000)
  | .inr (.inl (false, .inl (0, false))) => (1606463112433 / 1000000000000)
  | .inr (.inl (false, .inl (0, true))) => (10309 / 10000)
  | .inr (.inl (false, .inl (1, false))) => (10309 / 10000)
  | .inr (.inl (false, .inl (1, true))) => (10309 / 10000)
  | .inr (.inl (false, .inl (2, false))) => (599893091443 / 500000000000)
  | .inr (.inl (false, .inl (2, true))) => (592453076647 / 500000000000)
  | .inr (.inl (false, .inl (3, false))) => (592453076647 / 500000000000)
  | .inr (.inl (false, .inl (3, true))) => (286926519829 / 250000000000)
  | .inr (.inl (false, .inl (4, false))) => (286926519829 / 250000000000)
  | .inr (.inl (false, .inl (4, true))) => (1110506005337 / 1000000000000)
  | .inr (.inl (false, .inl (5, false))) => (1110506005337 / 1000000000000)
  | .inr (.inl (false, .inl (5, true))) => (1073305931359 / 1000000000000)
  | .inr (.inl (false, .inl (6, false))) => (1073305931359 / 1000000000000)
  | .inr (.inl (false, .inl (6, true))) => (51805292869 / 50000000000)
  | .inr (.inl (false, .inl (7, false))) => (51805292869 / 50000000000)
  | .inr (.inl (false, .inl (7, true))) => (10309 / 10000)
  | .inr (.inl (false, .inl (8, false))) => (10309 / 10000)
  | .inr (.inl (false, .inl (8, true))) => (10309 / 10000)
  | .inr (.inl (false, .inl (9, false))) => (10309 / 10000)
  | .inr (.inl (false, .inl (9, true))) => (10309 / 10000)
  | .inr (.inl (false, .inl (10, false))) => (10309 / 10000)
  | .inr (.inl (false, .inl (10, true))) => (10309 / 10000)
  | .inr (.inl (false, .inl (11, false))) => (10309 / 10000)
  | .inr (.inl (false, .inl (11, true))) => (10309 / 10000)
  | .inr (.inl (false, .inl (12, false))) => (10309 / 10000)
  | .inr (.inl (false, .inr (0, false))) => (-1606463112433 / 1000000000000)
  | .inr (.inl (false, .inr (0, true))) => (1658186375201 / 1000000000000)
  | .inr (.inl (false, .inr (1, false))) => (-1606463112433 / 1000000000000)
  | .inr (.inl (false, .inr (1, true))) => (1658186375201 / 1000000000000)
  | .inr (.inl (false, .inr (2, false))) => (-1606463112433 / 1000000000000)
  | .inr (.inl (false, .inr (2, true))) => (1658186375201 / 1000000000000)
  | .inr (.inl (false, .inr (3, false))) => (-1606463112433 / 1000000000000)
  | .inr (.inl (false, .inr (3, true))) => (1658186375201 / 1000000000000)
  | .inr (.inl (false, .inr (4, false))) => (-1606463112433 / 1000000000000)
  | .inr (.inl (false, .inr (4, true))) => (1658186375201 / 1000000000000)
  | .inr (.inl (false, .inr (5, false))) => (-1606463112433 / 1000000000000)
  | .inr (.inl (false, .inr (5, true))) => (1658186375201 / 1000000000000)
  | .inr (.inl (true, .inl (0, false))) => (17773 / 500000)
  | .inr (.inl (true, .inl (0, true))) => (-839693772727 / 1000000000000)
  | .inr (.inl (true, .inl (1, false))) => (-839693772727 / 1000000000000)
  | .inr (.inl (true, .inl (1, true))) => (-853159 / 1000000)
  | .inr (.inl (true, .inl (2, false))) => (-511022591443 / 500000000000)
  | .inr (.inl (true, .inl (2, true))) => (-254035492869 / 250000000000)
  | .inr (.inl (true, .inl (3, false))) => (-254035492869 / 250000000000)
  | .inr (.inl (true, .inl (3, true))) => (-10309 / 10000)
  | .inr (.inl (true, .inl (4, false))) => (-10309 / 10000)
  | .inr (.inl (true, .inl (4, true))) => (-10309 / 10000)
  | .inr (.inl (true, .inl (5, false))) => (-10309 / 10000)
  | .inr (.inl (true, .inl (5, true))) => (-10309 / 10000)
  | .inr (.inl (true, .inl (6, false))) => (-10309 / 10000)
  | .inr (.inl (true, .inl (6, true))) => (-10309 / 10000)
  | .inr (.inl (true, .inl (7, false))) => (-10309 / 10000)
  | .inr (.inl (true, .inl (7, true))) => (-10309 / 10000)
  | .inr (.inl (true, .inl (8, false))) => (-10309 / 10000)
  | .inr (.inl (true, .inl (8, true))) => (-10309 / 10000)
  | .inr (.inl (true, .inl (9, false))) => (-10309 / 10000)
  | .inr (.inl (true, .inl (9, true))) => (-10309 / 10000)
  | .inr (.inl (true, .inl (10, false))) => (-10309 / 10000)
  | .inr (.inl (true, .inl (10, true))) => (-10309 / 10000)
  | .inr (.inl (true, .inl (11, false))) => (-10309 / 10000)
  | .inr (.inl (true, .inl (11, true))) => (-10309 / 10000)
  | .inr (.inl (true, .inl (12, false))) => (-10309 / 10000)
  | .inr (.inl (true, .inr (0, false))) => (-17773 / 500000)
  | .inr (.inl (true, .inr (1, false))) => (-17773 / 500000)
  | .inr (.inl (true, .inr (2, false))) => (-17773 / 500000)
  | .inr (.inl (true, .inr (3, false))) => (-17773 / 500000)
  | .inr (.inl (true, .inr (4, false))) => (-17773 / 500000)
  | .inr (.inl (true, .inr (5, false))) => (-17773 / 500000)
  | _ => 0

def certificate : UpperCertificate Row ℚ where
  multiplier := multipliers
  rowCap i := ((data.linearProblem.rows i).support (multipliers i)).getD 0
  residualBound := (200303 / 293436000000000000)

def bound : ℚ := (503455711106638633423 / 48466127209500000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : data.verifyTransportUpper certificate bound = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem payoff_pieces : ∀ h, (payout h).verifyPieces firstGrid.cell lastGrid.cell = true := by
  decide +kernel

theorem witness_gap :
    0 ≤ bound - (DufetelleMath.Examples.ArchivedSPXPrimal.August1545.Fixings01Autocall.pairLeft.price DufetelleMath.Examples.ArchivedSPXPrimal.August1545.Fixings01Autocall.contract - DufetelleMath.Examples.ArchivedSPXPrimal.August1545.Fixings01Autocall.pairRight.price DufetelleMath.Examples.ArchivedSPXPrimal.August1545.Fixings01Autocall.contract) ∧ bound - (DufetelleMath.Examples.ArchivedSPXPrimal.August1545.Fixings01Autocall.pairLeft.price DufetelleMath.Examples.ArchivedSPXPrimal.August1545.Fixings01Autocall.contract - DufetelleMath.Examples.ArchivedSPXPrimal.August1545.Fixings01Autocall.pairRight.price DufetelleMath.Examples.ArchivedSPXPrimal.August1545.Fixings01Autocall.contract) ≤ (1 / 100000 : ℚ) := by
  rw [DufetelleMath.Examples.ArchivedSPXPrimal.August1545.Fixings01Autocall.price_gap]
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
  | .inl ((), .inl false) => (81679 / 80000)
  | .inl ((), .inr (.inl (⟨4, _⟩, false))) => (568184641497 / 1000000000000)
  | .inl ((), .inr (.inl (⟨5, _⟩, true))) => (113636928299 / 1000000000000)
  | .inl ((), .inr (.inl (⟨7, _⟩, true))) => (712366095811 / 1000000000000)
  | .inl ((), .inr (.inr (.inl ⟨3, _⟩))) => (-170455392449 / 250000000000)
  | .inl ((), .inr (.inr (.inl ⟨4, _⟩))) => (113636928299 / 1000000000000)
  | .inl ((), .inr (.inr (.inl ⟨5, _⟩))) => (-1219827211293 / 1000000000000)
  | .inl ((), .inr (.inr (.inl ⟨6, _⟩))) => (712366095811 / 1000000000000)
  | .inl ((), .inr (.inr (.inr ⟨0, _⟩))) => (147898752459 / 62500000000)
  | .inl ((), .inr (.inr (.inr ⟨1, _⟩))) => (-4023377616757 / 1000000000000)
  | .inl ((), .inr (.inr (.inr ⟨2, _⟩))) => (1444091848907 / 500000000000)
  | .inl ((), .inr (.inr (.inr ⟨3, _⟩))) => (-2156832471767 / 1000000000000)
  | .inl ((), .inr (.inr (.inr ⟨4, _⟩))) => (418185235883 / 1000000000000)
  | .inl ((), .inr (.inr (.inr ⟨6, _⟩))) => (507461115483 / 1000000000000)
  | .inr (.inl ((), .inl (1, true))) => (159263483 / 5000000000)
  | .inr (.inl ((), .inl (2, false))) => (159263483 / 5000000000)
  | .inr (.inl ((), .inl (2, true))) => (26543913833 / 500000000000)
  | .inr (.inl ((), .inl (3, false))) => (26543913833 / 500000000000)
  | .inr (.inl ((), .inl (3, true))) => (15914423407 / 1000000000000)
  | .inr (.inl ((), .inl (4, false))) => (15914423407 / 1000000000000)
  | .inr (.inl ((), .inl (4, true))) => (19005478761 / 500000000000)
  | .inr (.inl ((), .inl (5, false))) => (19005478761 / 500000000000)
  | .inr (.inl ((), .inl (5, true))) => (870701821 / 20000000000)
  | .inr (.inl ((), .inl (6, false))) => (870701821 / 20000000000)
  | .inr (.inl ((), .inl (6, true))) => (2846120213 / 125000000000)
  | .inr (.inl ((), .inl (7, false))) => (2846120213 / 125000000000)
  | .inr (.inl ((), .inl (7, true))) => (2846120213 / 250000000000)
  | .inr (.inl ((), .inl (8, false))) => (2846120213 / 250000000000)
  | .inr (.inl ((), .inr (0, true))) => (53782287849 / 50000000000)
  | .inr (.inl ((), .inr (1, true))) => (53782287849 / 50000000000)
  | .inr (.inl ((), .inr (2, true))) => (53782287849 / 50000000000)
  | .inr (.inl ((), .inr (3, true))) => (53782287849 / 50000000000)
  | .inr (.inl ((), .inr (4, false))) => (53450936167 / 100000000000)
  | .inr (.inl ((), .inr (4, true))) => (507461115483 / 1000000000000)
  | .inr (.inl ((), .inr (5, false))) => (53450936167 / 100000000000)
  | .inr (.inl ((), .inr (5, true))) => (507461115483 / 1000000000000)
  | .inr (.inl ((), .inr (6, false))) => (53450936167 / 100000000000)
  | .inr (.inl ((), .inr (6, true))) => (507461115483 / 1000000000000)
  | .inr (.inl ((), .inr (7, false))) => (81679 / 80000)
  | .inr (.inl ((), .inr (8, false))) => (81679 / 80000)
  | .inr (.inl ((), .inr (9, false))) => (81679 / 80000)
  | .inr (.inl ((), .inr (10, false))) => (81679 / 80000)
  | .inr (.inl ((), .inr (11, false))) => (81679 / 80000)
  | .inr (.inl ((), .inr (12, false))) => (81679 / 80000)
  | _ => 0

def certificate : UpperCertificate Row ℚ where
  multiplier := multipliers
  rowCap i := ((data.linearProblem.rows i).support (multipliers i)).getD 0
  residualBound := (1 / 1000000000000)

def bound : ℚ := (524837724579826105271 / 512869071000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : data.verifyTransportUpper certificate bound = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem payoff_pieces : ∀ h, (payout h).verifyPieces firstGrid.cell lastGrid.cell = true := by
  decide +kernel

theorem witness_gap :
    0 ≤ bound - (DufetelleMath.Examples.ArchivedSPXPrimal.August1545.Fixings01Memory.highLaw.price DufetelleMath.Examples.ArchivedSPXPrimal.August1545.Fixings01Memory.contract) ∧ bound - (DufetelleMath.Examples.ArchivedSPXPrimal.August1545.Fixings01Memory.highLaw.price DufetelleMath.Examples.ArchivedSPXPrimal.August1545.Fixings01Memory.contract) ≤ (1 / 100000 : ℚ) := by
  rw [DufetelleMath.Examples.ArchivedSPXPrimal.August1545.Fixings01Memory.high_price]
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
  | .inl ((), .inl false) => (-81679 / 80000)
  | .inl ((), .inr (.inl (⟨5, _⟩, true))) => (1321341 / 1000000)
  | .inl ((), .inr (.inl (⟨6, _⟩, false))) => (573714154073 / 500000000000)
  | .inl ((), .inr (.inr (.inl ⟨3, _⟩))) => (-1321341 / 1000000)
  | .inl ((), .inr (.inr (.inl ⟨4, _⟩))) => (1234384654073 / 500000000000)
  | .inl ((), .inr (.inr (.inl ⟨5, _⟩))) => (-573714154073 / 500000000000)
  | .inl ((), .inr (.inr (.inr ⟨1, _⟩))) => (-60021 / 20000)
  | .inl ((), .inr (.inr (.inr ⟨2, _⟩))) => (20007 / 5000)
  | .inl ((), .inr (.inr (.inr ⟨3, _⟩))) => (-660231 / 500000)
  | .inl ((), .inr (.inr (.inr ⟨4, _⟩))) => (660231 / 500000)
  | .inr (.inl ((), .inl (0, false))) => (2034147 / 2000000)
  | .inr (.inl ((), .inl (0, true))) => (141833727273 / 1000000000000)
  | .inr (.inl ((), .inl (1, false))) => (141833727273 / 1000000000000)
  | .inr (.inl ((), .inl (1, true))) => (256737 / 2000000)
  | .inr (.inl ((), .inl (2, false))) => (59247 / 2000000)
  | .inr (.inl ((), .inl (2, true))) => (59247 / 2000000)
  | .inr (.inl ((), .inl (3, false))) => (59247 / 2000000)
  | .inr (.inl ((), .inl (3, true))) => (59247 / 2000000)
  | .inr (.inl ((), .inl (4, false))) => (59247 / 2000000)
  | .inr (.inl ((), .inl (4, true))) => (59247 / 2000000)
  | .inr (.inl ((), .inr (0, false))) => (-2034147 / 2000000)
  | .inr (.inl ((), .inr (1, false))) => (-2034147 / 2000000)
  | .inr (.inl ((), .inr (2, false))) => (-2034147 / 2000000)
  | .inr (.inl ((), .inr (3, false))) => (-2034147 / 2000000)
  | .inr (.inl ((), .inr (4, false))) => (-2034147 / 2000000)
  | .inr (.inl ((), .inr (5, false))) => (-1046811 / 1000000)
  | .inr (.inl ((), .inr (6, false))) => (-1046811 / 1000000)
  | .inr (.inl ((), .inr (7, false))) => (-81679 / 80000)
  | .inr (.inl ((), .inr (8, false))) => (-81679 / 80000)
  | .inr (.inl ((), .inr (9, false))) => (-81679 / 80000)
  | .inr (.inl ((), .inr (10, false))) => (-81679 / 80000)
  | .inr (.inl ((), .inr (11, false))) => (-81679 / 80000)
  | .inr (.inl ((), .inr (12, false))) => (-81679 / 80000)
  | _ => 0

def certificate : UpperCertificate Row ℚ where
  multiplier := multipliers
  rowCap i := ((data.linearProblem.rows i).support (multipliers i)).getD 0
  residualBound := (3 / 11000000000000)

def bound : ℚ := (-2425057192754585597 / 2422458500000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : data.verifyTransportUpper certificate bound = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem payoff_pieces : ∀ h, (payout h).verifyPieces firstGrid.cell lastGrid.cell = true := by
  decide +kernel

theorem witness_gap :
    0 ≤ bound - (-DufetelleMath.Examples.ArchivedSPXPrimal.August1545.Fixings01Memory.lowLaw.price DufetelleMath.Examples.ArchivedSPXPrimal.August1545.Fixings01Memory.contract) ∧ bound - (-DufetelleMath.Examples.ArchivedSPXPrimal.August1545.Fixings01Memory.lowLaw.price DufetelleMath.Examples.ArchivedSPXPrimal.August1545.Fixings01Memory.contract) ≤ (1 / 100000 : ℚ) := by
  rw [DufetelleMath.Examples.ArchivedSPXPrimal.August1545.Fixings01Memory.low_price]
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
  | .inl ((), .inl false) => (-95827517619 / 1000000000000)
  | .inl ((), .inl true) => (43586671079 / 500000000000)
  | .inl ((), .inr (.inl (⟨4, _⟩, false))) => (490171604893 / 1000000000000)
  | .inl ((), .inr (.inl (⟨5, _⟩, true))) => (98034320979 / 1000000000000)
  | .inl ((), .inr (.inl (⟨12, _⟩, false))) => (43586671079 / 500000000000)
  | .inl ((), .inr (.inr (.inl ⟨0, _⟩))) => (-7542758353 / 100000000000)
  | .inl ((), .inr (.inr (.inl ⟨3, _⟩))) => (-36762870367 / 62500000000)
  | .inl ((), .inr (.inr (.inl ⟨4, _⟩))) => (98034320979 / 1000000000000)
  | .inl ((), .inr (.inr (.inl ⟨5, _⟩))) => (-1037617561193 / 1000000000000)
  | .inl ((), .inr (.inr (.inr ⟨0, _⟩))) => (337223372501 / 500000000000)
  | .inl ((), .inr (.inr (.inr ⟨1, _⟩))) => (-104162222511 / 100000000000)
  | .inl ((), .inr (.inr (.inr ⟨2, _⟩))) => (101994801069 / 100000000000)
  | .inl ((), .inr (.inr (.inr ⟨3, _⟩))) => (-797421947051 / 1000000000000)
  | .inl ((), .inr (.inr (.inr ⟨4, _⟩))) => (710248604893 / 1000000000000)
  | .inl ((), .inr (.inr (.inr ⟨5, _⟩))) => (446205577683 / 500000000000)
  | .inl ((), .inr (.inr (.inr ⟨6, _⟩))) => (145206405827 / 1000000000000)
  | .inl ((), .inr (.inr (.inr ⟨10, _⟩))) => (43586671079 / 500000000000)
  | .inr (.inl (false, .inl (0, false))) => (311685564311 / 200000000000)
  | .inr (.inl (false, .inl (0, true))) => (1020682720309 / 1000000000000)
  | .inr (.inl (false, .inl (1, false))) => (1020682720309 / 1000000000000)
  | .inr (.inl (false, .inl (1, true))) => (1020682720309 / 1000000000000)
  | .inr (.inl (false, .inl (2, false))) => (34723584961 / 31250000000)
  | .inr (.inl (false, .inl (2, true))) => (548331283099 / 500000000000)
  | .inr (.inl (false, .inl (3, false))) => (548331283099 / 500000000000)
  | .inr (.inl (false, .inl (3, true))) => (1064151148313 / 1000000000000)
  | .inr (.inl (false, .inl (4, false))) => (1064151148313 / 1000000000000)
  | .inr (.inl (false, .inl (4, true))) => (522764328903 / 500000000000)
  | .inr (.inl (false, .inl (5, false))) => (1090694879707 / 1000000000000)
  | .inr (.inl (false, .inl (5, true))) => (108344880343 / 100000000000)
  | .inr (.inl (false, .inl (6, false))) => (108344880343 / 100000000000)
  | .inr (.inl (false, .inl (6, true))) => (523609211023 / 500000000000)
  | .inr (.inl (false, .inl (7, false))) => (523609211023 / 500000000000)
  | .inr (.inl (false, .inl (7, true))) => (1023940308913 / 1000000000000)
  | .inr (.inl (false, .inl (8, false))) => (1023940308913 / 1000000000000)
  | .inr (.inl (false, .inl (8, true))) => (1020682720309 / 1000000000000)
  | .inr (.inl (false, .inl (9, false))) => (1020682720309 / 1000000000000)
  | .inr (.inl (false, .inl (9, true))) => (1020682720309 / 1000000000000)
  | .inr (.inl (false, .inl (10, false))) => (1020682720309 / 1000000000000)
  | .inr (.inl (false, .inl (10, true))) => (1020682720309 / 1000000000000)
  | .inr (.inl (false, .inl (11, false))) => (1020682720309 / 1000000000000)
  | .inr (.inl (false, .inl (11, true))) => (1020682720309 / 1000000000000)
  | .inr (.inl (false, .inl (12, false))) => (1020682720309 / 1000000000000)
  | .inr (.inl (false, .inl (12, true))) => (1020682720309 / 1000000000000)
  | .inr (.inl (false, .inl (13, false))) => (1020682720309 / 1000000000000)
  | .inr (.inl (false, .inr (0, false))) => (-311685564311 / 200000000000)
  | .inr (.inl (false, .inr (0, true))) => (322992501649 / 200000000000)
  | .inr (.inl (false, .inr (1, false))) => (-311685564311 / 200000000000)
  | .inr (.inl (false, .inr (1, true))) => (322992501649 / 200000000000)
  | .inr (.inl (false, .inr (2, false))) => (-311685564311 / 200000000000)
  | .inr (.inl (false, .inr (2, true))) => (322992501649 / 200000000000)
  | .inr (.inl (false, .inr (3, false))) => (-311685564311 / 200000000000)
  | .inr (.inl (false, .inr (3, true))) => (322992501649 / 200000000000)
  | .inr (.inl (false, .inr (4, false))) => (-1001366286771 / 1000000000000)
  | .inr (.inl (false, .inr (4, true))) => (1037617561193 / 1000000000000)
  | .inr (.inl (false, .inr (5, false))) => (-1001366286771 / 1000000000000)
  | .inr (.inl (false, .inr (5, true))) => (1037617561193 / 1000000000000)
  | .inr (.inl (false, .inr (6, false))) => (-1001366286771 / 1000000000000)
  | .inr (.inl (false, .inr (6, true))) => (1037617561193 / 1000000000000)
  | .inr (.inl (false, .inr (7, false))) => (304779691 / 1000000000000)
  | .inr (.inl (false, .inr (8, false))) => (304779691 / 1000000000000)
  | .inr (.inl (false, .inr (9, false))) => (304779691 / 1000000000000)
  | .inr (.inl (false, .inr (10, false))) => (304779691 / 1000000000000)
  | .inr (.inl (false, .inr (11, false))) => (304779691 / 1000000000000)
  | .inr (.inl (false, .inr (12, false))) => (304779691 / 1000000000000)
  | .inr (.inl (true, .inl (0, false))) => (92218297309 / 1000000000000)
  | .inr (.inl (true, .inl (0, true))) => (-849015598541 / 1000000000000)
  | .inr (.inl (true, .inl (1, false))) => (-849015598541 / 1000000000000)
  | .inr (.inl (true, .inl (1, true))) => (-862690720309 / 1000000000000)
  | .inr (.inl (true, .inl (2, false))) => (-29786334961 / 31250000000)
  | .inr (.inl (true, .inl (2, true))) => (-947787314043 / 1000000000000)
  | .inr (.inl (true, .inl (3, false))) => (-947787314043 / 1000000000000)
  | .inr (.inl (true, .inl (3, true))) => (-961435720309 / 1000000000000)
  | .inr (.inl (true, .inl (4, false))) => (-961435720309 / 1000000000000)
  | .inr (.inl (true, .inl (4, true))) => (-961435720309 / 1000000000000)
  | .inr (.inl (true, .inl (5, false))) => (-100660194221 / 100000000000)
  | .inr (.inl (true, .inl (5, true))) => (-201398614987 / 200000000000)
  | .inr (.inl (true, .inl (6, false))) => (-12550143607 / 12500000000)
  | .inr (.inl (true, .inl (6, true))) => (-394120601 / 390625000)
  | .inr (.inl (true, .inl (7, false))) => (-394120601 / 390625000)
  | .inr (.inl (true, .inl (7, true))) => (-202180880437 / 200000000000)
  | .inr (.inl (true, .inl (8, false))) => (-202180880437 / 200000000000)
  | .inr (.inl (true, .inl (8, true))) => (-101286006581 / 100000000000)
  | .inr (.inl (true, .inl (9, false))) => (-101286006581 / 100000000000)
  | .inr (.inl (true, .inl (9, true))) => (-202963145887 / 200000000000)
  | .inr (.inl (true, .inl (10, false))) => (-202963145887 / 200000000000)
  | .inr (.inl (true, .inl (10, true))) => (-50838569653 / 50000000000)
  | .inr (.inl (true, .inl (11, false))) => (-50838569653 / 50000000000)
  | .inr (.inl (true, .inl (11, true))) => (-254681764171 / 250000000000)
  | .inr (.inl (true, .inl (12, false))) => (-254681764171 / 250000000000)
  | .inr (.inl (true, .inl (12, true))) => (-1020682720309 / 1000000000000)
  | .inr (.inl (true, .inl (13, false))) => (-1020682720309 / 1000000000000)
  | .inr (.inl (true, .inr (0, false))) => (-92218297309 / 1000000000000)
  | .inr (.inl (true, .inr (0, true))) => (7542758353 / 100000000000)
  | .inr (.inl (true, .inr (1, false))) => (-26014279691 / 1000000000000)
  | .inr (.inl (true, .inr (2, false))) => (-26014279691 / 1000000000000)
  | .inr (.inl (true, .inr (3, false))) => (-26014279691 / 1000000000000)
  | .inr (.inl (true, .inr (4, false))) => (-121955797309 / 1000000000000)
  | .inr (.inl (true, .inr (4, true))) => (43586671079 / 500000000000)
  | .inr (.inl (true, .inr (5, false))) => (-121955797309 / 1000000000000)
  | .inr (.inl (true, .inr (5, true))) => (43586671079 / 500000000000)
  | .inr (.inl (true, .inr (6, false))) => (-121955797309 / 1000000000000)
  | .inr (.inl (true, .inr (6, true))) => (43586671079 / 500000000000)
  | .inr (.inl (true, .inr (7, false))) => (-96132297309 / 1000000000000)
  | .inr (.inl (true, .inr (7, true))) => (43586671079 / 500000000000)
  | .inr (.inl (true, .inr (8, false))) => (-96132297309 / 1000000000000)
  | .inr (.inl (true, .inr (8, true))) => (43586671079 / 500000000000)
  | .inr (.inl (true, .inr (9, false))) => (-96132297309 / 1000000000000)
  | .inr (.inl (true, .inr (9, true))) => (43586671079 / 500000000000)
  | .inr (.inl (true, .inr (10, false))) => (-96132297309 / 1000000000000)
  | .inr (.inl (true, .inr (10, true))) => (43586671079 / 500000000000)
  | .inr (.inl (true, .inr (11, false))) => (-96132297309 / 1000000000000)
  | .inr (.inl (true, .inr (11, true))) => (43586671079 / 500000000000)
  | _ => 0

def certificate : UpperCertificate Row ℚ where
  multiplier := multipliers
  rowCap i := ((data.linearProblem.rows i).support (multipliers i)).getD 0
  residualBound := (1 / 1000000000000)

def bound : ℚ := (143745149408145537289 / 13847464917000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : data.verifyTransportUpper certificate bound = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem payoff_pieces : ∀ h, (payout h).verifyPieces firstGrid.cell lastGrid.cell = true := by
  decide +kernel

theorem witness_gap :
    0 ≤ bound - (DufetelleMath.Examples.ArchivedSPXPrimal.August1545.Fixings01Memory.pairLeft.price DufetelleMath.Examples.ArchivedSPXPrimal.August1545.Fixings01Memory.contract - DufetelleMath.Examples.ArchivedSPXPrimal.August1545.Fixings01Memory.pairRight.price DufetelleMath.Examples.ArchivedSPXPrimal.August1545.Fixings01Memory.contract) ∧ bound - (DufetelleMath.Examples.ArchivedSPXPrimal.August1545.Fixings01Memory.pairLeft.price DufetelleMath.Examples.ArchivedSPXPrimal.August1545.Fixings01Memory.contract - DufetelleMath.Examples.ArchivedSPXPrimal.August1545.Fixings01Memory.pairRight.price DufetelleMath.Examples.ArchivedSPXPrimal.August1545.Fixings01Memory.contract) ≤ (1 / 100000 : ℚ) := by
  rw [DufetelleMath.Examples.ArchivedSPXPrimal.August1545.Fixings01Memory.price_gap]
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
  | .inl ((), .inl false) => (10309 / 10000)
  | .inl ((), .inr (.inl (⟨6, _⟩, true))) => (77569 / 125000)
  | .inl ((), .inr (.inr (.inl ⟨5, _⟩))) => (-26183 / 15625)
  | .inl ((), .inr (.inr (.inl ⟨6, _⟩))) => (77569 / 125000)
  | .inl ((), .inr (.inr (.inr ⟨0, _⟩))) => (237411 / 25000)
  | .inl ((), .inr (.inr (.inr ⟨1, _⟩))) => (-184653 / 12500)
  | .inl ((), .inr (.inr (.inr ⟨2, _⟩))) => (26379 / 6250)
  | .inl ((), .inr (.inr (.inr ⟨6, _⟩))) => (26379 / 25000)
  | .inr (.inl ((), .inl (2, false))) => (796311 / 6250000)
  | .inr (.inl ((), .inl (2, true))) => (29493 / 250000)
  | .inr (.inl ((), .inl (3, false))) => (29493 / 250000)
  | .inr (.inl ((), .inl (3, true))) => (29493 / 312500)
  | .inr (.inl ((), .inl (4, false))) => (29493 / 312500)
  | .inr (.inl ((), .inl (4, true))) => (88479 / 1250000)
  | .inr (.inl ((), .inl (5, false))) => (88479 / 1250000)
  | .inr (.inl ((), .inl (5, true))) => (29493 / 625000)
  | .inr (.inl ((), .inl (6, false))) => (29493 / 625000)
  | .inr (.inl ((), .inl (6, true))) => (29493 / 1250000)
  | .inr (.inl ((), .inl (7, false))) => (29493 / 1250000)
  | .inr (.inl ((), .inr (0, true))) => (26379 / 25000)
  | .inr (.inl ((), .inr (1, true))) => (26379 / 25000)
  | .inr (.inl ((), .inr (2, true))) => (26379 / 25000)
  | .inr (.inl ((), .inr (3, true))) => (26379 / 25000)
  | .inr (.inl ((), .inr (4, true))) => (26379 / 25000)
  | .inr (.inl ((), .inr (5, true))) => (26379 / 25000)
  | .inr (.inl ((), .inr (6, false))) => (10309 / 10000)
  | .inr (.inl ((), .inr (7, false))) => (10309 / 10000)
  | .inr (.inl ((), .inr (8, false))) => (10309 / 10000)
  | .inr (.inl ((), .inr (9, false))) => (10309 / 10000)
  | .inr (.inl ((), .inr (10, false))) => (10309 / 10000)
  | .inr (.inl ((), .inr (11, false))) => (10309 / 10000)
  | _ => 0

def certificate : UpperCertificate Row ℚ where
  multiplier := multipliers
  rowCap i := ((data.linearProblem.rows i).support (multipliers i)).getD 0
  residualBound := 0

def bound : ℚ := (114335308211 / 110111750000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : data.verifyTransportUpper certificate bound = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem payoff_pieces : ∀ h, (payout h).verifyPieces firstGrid.cell lastGrid.cell = true := by
  decide +kernel

theorem witness_gap :
    0 ≤ bound - (DufetelleMath.Examples.ArchivedSPXPrimal.August1545.Fixings02Autocall.highLaw.price DufetelleMath.Examples.ArchivedSPXPrimal.August1545.Fixings02Autocall.contract) ∧ bound - (DufetelleMath.Examples.ArchivedSPXPrimal.August1545.Fixings02Autocall.highLaw.price DufetelleMath.Examples.ArchivedSPXPrimal.August1545.Fixings02Autocall.contract) ≤ (1 / 100000 : ℚ) := by
  rw [DufetelleMath.Examples.ArchivedSPXPrimal.August1545.Fixings02Autocall.high_price]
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
  | .inl ((), .inl false) => (-10309 / 10000)
  | .inl ((), .inr (.inl (⟨5, _⟩, false))) => (21416943657 / 15625000000)
  | .inl ((), .inr (.inr (.inl ⟨4, _⟩))) => (21416943657 / 15625000000)
  | .inl ((), .inr (.inr (.inl ⟨5, _⟩))) => (-21416943657 / 15625000000)
  | .inl ((), .inr (.inr (.inr ⟨1, _⟩))) => (-1628703409091 / 250000000000)
  | .inl ((), .inr (.inr (.inr ⟨2, _⟩))) => (3757009090909 / 500000000000)
  | .inr (.inl ((), .inl (0, false))) => (265437 / 250000)
  | .inr (.inl ((), .inl (0, true))) => (190363909091 / 1000000000000)
  | .inr (.inl ((), .inl (1, false))) => (190363909091 / 1000000000000)
  | .inr (.inl ((), .inl (1, true))) => (88479 / 500000)
  | .inr (.inl ((), .inr (0, false))) => (-265437 / 250000)
  | .inr (.inl ((), .inr (1, false))) => (-265437 / 250000)
  | .inr (.inl ((), .inr (2, false))) => (-265437 / 250000)
  | .inr (.inl ((), .inr (3, false))) => (-265437 / 250000)
  | .inr (.inl ((), .inr (4, false))) => (-265437 / 250000)
  | .inr (.inl ((), .inr (5, false))) => (-265437 / 250000)
  | .inr (.inl ((), .inr (6, false))) => (-10309 / 10000)
  | .inr (.inl ((), .inr (7, false))) => (-10309 / 10000)
  | .inr (.inl ((), .inr (8, false))) => (-10309 / 10000)
  | .inr (.inl ((), .inr (9, false))) => (-10309 / 10000)
  | .inr (.inl ((), .inr (10, false))) => (-10309 / 10000)
  | .inr (.inl ((), .inr (11, false))) => (-10309 / 10000)
  | _ => 0

def certificate : UpperCertificate Row ℚ where
  multiplier := multipliers
  rowCap i := ((data.linearProblem.rows i).support (multipliers i)).getD 0
  residualBound := (36047 / 73275000000000000)

def bound : ℚ := (-48882723110596355420509 / 48410630887500000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : data.verifyTransportUpper certificate bound = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem payoff_pieces : ∀ h, (payout h).verifyPieces firstGrid.cell lastGrid.cell = true := by
  decide +kernel

theorem witness_gap :
    0 ≤ bound - (-DufetelleMath.Examples.ArchivedSPXPrimal.August1545.Fixings02Autocall.lowLaw.price DufetelleMath.Examples.ArchivedSPXPrimal.August1545.Fixings02Autocall.contract) ∧ bound - (-DufetelleMath.Examples.ArchivedSPXPrimal.August1545.Fixings02Autocall.lowLaw.price DufetelleMath.Examples.ArchivedSPXPrimal.August1545.Fixings02Autocall.contract) ≤ (1 / 100000 : ℚ) := by
  rw [DufetelleMath.Examples.ArchivedSPXPrimal.August1545.Fixings02Autocall.low_price]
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
  | .inl ((), .inr (.inr (.inl ⟨5, _⟩))) => (-1610984259489 / 1000000000000)
  | .inl ((), .inr (.inr (.inr ⟨0, _⟩))) => (305889857017 / 500000000000)
  | .inl ((), .inr (.inr (.inr ⟨1, _⟩))) => (-305889857017 / 250000000000)
  | .inl ((), .inr (.inr (.inr ⟨2, _⟩))) => (305889857017 / 500000000000)
  | .inl ((), .inr (.inr (.inr ⟨5, _⟩))) => (1152682829659 / 1000000000000)
  | .inl ((), .inr (.inr (.inr ⟨6, _⟩))) => (45830142983 / 100000000000)
  | .inr (.inl (false, .inl (0, false))) => (782209750231 / 500000000000)
  | .inr (.inl (false, .inl (0, true))) => (10309 / 10000)
  | .inr (.inl (false, .inl (1, false))) => (10309 / 10000)
  | .inr (.inl (false, .inl (1, true))) => (10309 / 10000)
  | .inr (.inl (false, .inl (2, false))) => (239930001537 / 200000000000)
  | .inr (.inl (false, .inl (2, true))) => (1185240740081 / 1000000000000)
  | .inr (.inl (false, .inl (3, false))) => (1185240740081 / 1000000000000)
  | .inr (.inl (false, .inl (3, true))) => (4489131137 / 3906250000)
  | .inr (.inl (false, .inl (4, false))) => (4489131137 / 3906250000)
  | .inr (.inl (false, .inl (4, true))) => (556597201031 / 500000000000)
  | .inr (.inl (false, .inl (5, false))) => (556597201031 / 500000000000)
  | .inr (.inl (false, .inl (5, true))) => (1077171233053 / 1000000000000)
  | .inr (.inl (false, .inl (6, false))) => (1077171233053 / 1000000000000)
  | .inr (.inl (false, .inl (6, true))) => (1041148064043 / 1000000000000)
  | .inr (.inl (false, .inl (7, false))) => (1041148064043 / 1000000000000)
  | .inr (.inl (false, .inl (7, true))) => (10309 / 10000)
  | .inr (.inl (false, .inl (8, false))) => (10309 / 10000)
  | .inr (.inl (false, .inl (8, true))) => (10309 / 10000)
  | .inr (.inl (false, .inl (9, false))) => (10309 / 10000)
  | .inr (.inl (false, .inl (9, true))) => (10309 / 10000)
  | .inr (.inl (false, .inl (10, false))) => (10309 / 10000)
  | .inr (.inl (false, .inl (10, true))) => (10309 / 10000)
  | .inr (.inl (false, .inl (11, false))) => (10309 / 10000)
  | .inr (.inl (false, .inl (11, true))) => (10309 / 10000)
  | .inr (.inl (false, .inl (12, false))) => (10309 / 10000)
  | .inr (.inl (false, .inr (0, false))) => (-782209750231 / 500000000000)
  | .inr (.inl (false, .inr (0, true))) => (1610984259489 / 1000000000000)
  | .inr (.inl (false, .inr (1, false))) => (-782209750231 / 500000000000)
  | .inr (.inl (false, .inr (1, true))) => (1610984259489 / 1000000000000)
  | .inr (.inl (false, .inr (2, false))) => (-782209750231 / 500000000000)
  | .inr (.inl (false, .inr (2, true))) => (1610984259489 / 1000000000000)
  | .inr (.inl (false, .inr (3, false))) => (-782209750231 / 500000000000)
  | .inr (.inl (false, .inr (3, true))) => (1610984259489 / 1000000000000)
  | .inr (.inl (false, .inr (4, false))) => (-782209750231 / 500000000000)
  | .inr (.inl (false, .inr (4, true))) => (1610984259489 / 1000000000000)
  | .inr (.inl (false, .inr (5, false))) => (-782209750231 / 500000000000)
  | .inr (.inl (false, .inr (5, true))) => (1610984259489 / 1000000000000)
  | .inr (.inl (true, .inl (0, false))) => (482 / 15625)
  | .inr (.inl (true, .inl (0, true))) => (-840536090909 / 1000000000000)
  | .inr (.inl (true, .inl (1, false))) => (-840536090909 / 1000000000000)
  | .inr (.inl (true, .inl (1, true))) => (-426971 / 500000)
  | .inr (.inl (true, .inl (2, false))) => (-204538401537 / 200000000000)
  | .inr (.inl (true, .inl (2, true))) => (-1017220012809 / 1000000000000)
  | .inr (.inl (true, .inl (3, false))) => (-1017220012809 / 1000000000000)
  | .inr (.inl (true, .inl (3, true))) => (-10309 / 10000)
  | .inr (.inl (true, .inl (4, false))) => (-10309 / 10000)
  | .inr (.inl (true, .inl (4, true))) => (-10309 / 10000)
  | .inr (.inl (true, .inl (5, false))) => (-10309 / 10000)
  | .inr (.inl (true, .inl (5, true))) => (-10309 / 10000)
  | .inr (.inl (true, .inl (6, false))) => (-10309 / 10000)
  | .inr (.inl (true, .inl (6, true))) => (-10309 / 10000)
  | .inr (.inl (true, .inl (7, false))) => (-10309 / 10000)
  | .inr (.inl (true, .inl (7, true))) => (-10309 / 10000)
  | .inr (.inl (true, .inl (8, false))) => (-10309 / 10000)
  | .inr (.inl (true, .inl (8, true))) => (-10309 / 10000)
  | .inr (.inl (true, .inl (9, false))) => (-10309 / 10000)
  | .inr (.inl (true, .inl (9, true))) => (-10309 / 10000)
  | .inr (.inl (true, .inl (10, false))) => (-10309 / 10000)
  | .inr (.inl (true, .inl (10, true))) => (-10309 / 10000)
  | .inr (.inl (true, .inl (11, false))) => (-10309 / 10000)
  | .inr (.inl (true, .inl (11, true))) => (-10309 / 10000)
  | .inr (.inl (true, .inl (12, false))) => (-10309 / 10000)
  | .inr (.inl (true, .inr (0, false))) => (-482 / 15625)
  | .inr (.inl (true, .inr (1, false))) => (-482 / 15625)
  | .inr (.inl (true, .inr (2, false))) => (-482 / 15625)
  | .inr (.inl (true, .inr (3, false))) => (-482 / 15625)
  | .inr (.inl (true, .inr (4, false))) => (-482 / 15625)
  | .inr (.inl (true, .inr (5, false))) => (-482 / 15625)
  | _ => 0

def certificate : UpperCertificate Row ℚ where
  multiplier := multipliers
  rowCap i := ((data.linearProblem.rows i).support (multipliers i)).getD 0
  residualBound := (35209 / 110111750000000000)

def bound : ℚ := (23000498005330081883 / 1290950157000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : data.verifyTransportUpper certificate bound = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem payoff_pieces : ∀ h, (payout h).verifyPieces firstGrid.cell lastGrid.cell = true := by
  decide +kernel

theorem witness_gap :
    0 ≤ bound - (DufetelleMath.Examples.ArchivedSPXPrimal.August1545.Fixings02Autocall.pairLeft.price DufetelleMath.Examples.ArchivedSPXPrimal.August1545.Fixings02Autocall.contract - DufetelleMath.Examples.ArchivedSPXPrimal.August1545.Fixings02Autocall.pairRight.price DufetelleMath.Examples.ArchivedSPXPrimal.August1545.Fixings02Autocall.contract) ∧ bound - (DufetelleMath.Examples.ArchivedSPXPrimal.August1545.Fixings02Autocall.pairLeft.price DufetelleMath.Examples.ArchivedSPXPrimal.August1545.Fixings02Autocall.contract - DufetelleMath.Examples.ArchivedSPXPrimal.August1545.Fixings02Autocall.pairRight.price DufetelleMath.Examples.ArchivedSPXPrimal.August1545.Fixings02Autocall.contract) ≤ (1 / 100000 : ℚ) := by
  rw [DufetelleMath.Examples.ArchivedSPXPrimal.August1545.Fixings02Autocall.price_gap]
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
  | .inl ((), .inl false) => (81679 / 80000)
  | .inl ((), .inr (.inl (⟨4, _⟩, false))) => (538357762097 / 1000000000000)
  | .inl ((), .inr (.inl (⟨5, _⟩, true))) => (107671552419 / 1000000000000)
  | .inl ((), .inr (.inl (⟨7, _⟩, true))) => (28487045363 / 50000000000)
  | .inl ((), .inr (.inr (.inl ⟨3, _⟩))) => (-646029314517 / 1000000000000)
  | .inl ((), .inr (.inr (.inl ⟨4, _⟩))) => (107671552419 / 1000000000000)
  | .inl ((), .inr (.inr (.inl ⟨5, _⟩))) => (-551148038307 / 500000000000)
  | .inl ((), .inr (.inr (.inl ⟨6, _⟩))) => (28487045363 / 50000000000)
  | .inl ((), .inr (.inr (.inr ⟨0, _⟩))) => (259474652419 / 100000000000)
  | .inl ((), .inr (.inr (.inr ⟨1, _⟩))) => (-2189111185481 / 500000000000)
  | .inl ((), .inr (.inr (.inr ⟨2, _⟩))) => (61356236633 / 20000000000)
  | .inl ((), .inr (.inr (.inr ⟨3, _⟩))) => (-462966461693 / 200000000000)
  | .inl ((), .inr (.inr (.inr ⟨4, _⟩))) => (497941154233 / 1000000000000)
  | .inl ((), .inr (.inr (.inr ⟨6, _⟩))) => (266277584677 / 500000000000)
  | .inr (.inl ((), .inl (1, true))) => (870315697 / 25000000000)
  | .inr (.inl ((), .inl (2, false))) => (870315697 / 25000000000)
  | .inr (.inl ((), .inl (2, true))) => (58021046467 / 1000000000000)
  | .inr (.inl ((), .inl (3, false))) => (58021046467 / 1000000000000)
  | .inr (.inl ((), .inl (3, true))) => (1814079843 / 100000000000)
  | .inr (.inl ((), .inl (4, false))) => (1814079843 / 100000000000)
  | .inr (.inl ((), .inl (4, true))) => (642437439 / 15625000000)
  | .inr (.inl ((), .inl (5, false))) => (642437439 / 15625000000)
  | .inr (.inl ((), .inl (5, true))) => (5857474439 / 125000000000)
  | .inr (.inl ((), .inl (6, false))) => (5857474439 / 125000000000)
  | .inr (.inl ((), .inl (6, true))) => (4763379843 / 200000000000)
  | .inr (.inl ((), .inl (7, false))) => (4763379843 / 200000000000)
  | .inr (.inl ((), .inl (7, true))) => (11908449607 / 1000000000000)
  | .inr (.inl ((), .inl (8, false))) => (11908449607 / 1000000000000)
  | .inr (.inl ((), .inr (0, true))) => (267728232863 / 250000000000)
  | .inr (.inl ((), .inr (1, true))) => (267728232863 / 250000000000)
  | .inr (.inl ((), .inr (2, true))) => (267728232863 / 250000000000)
  | .inr (.inl ((), .inr (3, true))) => (267728232863 / 250000000000)
  | .inr (.inl ((), .inr (4, false))) => (31653141729 / 62500000000)
  | .inr (.inl ((), .inr (4, true))) => (266277584677 / 500000000000)
  | .inr (.inl ((), .inr (5, false))) => (31653141729 / 62500000000)
  | .inr (.inl ((), .inr (5, true))) => (266277584677 / 500000000000)
  | .inr (.inl ((), .inr (6, false))) => (31653141729 / 62500000000)
  | .inr (.inl ((), .inr (6, true))) => (266277584677 / 500000000000)
  | .inr (.inl ((), .inr (7, false))) => (81679 / 80000)
  | .inr (.inl ((), .inr (8, false))) => (81679 / 80000)
  | .inr (.inl ((), .inr (9, false))) => (81679 / 80000)
  | .inr (.inl ((), .inr (10, false))) => (81679 / 80000)
  | .inr (.inl ((), .inr (11, false))) => (81679 / 80000)
  | .inr (.inl ((), .inr (12, false))) => (81679 / 80000)
  | _ => 0

def certificate : UpperCertificate Row ℚ where
  multiplier := multipliers
  rowCap i := ((data.linearProblem.rows i).support (multipliers i)).getD 0
  residualBound := (60199 / 73275000000000000)

def bound : ℚ := (32970531313746503585663 / 32273753925000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : data.verifyTransportUpper certificate bound = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem payoff_pieces : ∀ h, (payout h).verifyPieces firstGrid.cell lastGrid.cell = true := by
  decide +kernel

theorem witness_gap :
    0 ≤ bound - (DufetelleMath.Examples.ArchivedSPXPrimal.August1545.Fixings02Memory.highLaw.price DufetelleMath.Examples.ArchivedSPXPrimal.August1545.Fixings02Memory.contract) ∧ bound - (DufetelleMath.Examples.ArchivedSPXPrimal.August1545.Fixings02Memory.highLaw.price DufetelleMath.Examples.ArchivedSPXPrimal.August1545.Fixings02Memory.contract) ≤ (1 / 100000 : ℚ) := by
  rw [DufetelleMath.Examples.ArchivedSPXPrimal.August1545.Fixings02Memory.high_price]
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
  | .inl ((), .inl false) => (-9613057 / 8000000)
  | .inl ((), .inl true) => (26379 / 160000)
  | .inl ((), .inr (.inl (⟨5, _⟩, true))) => (1321341 / 1000000)
  | .inl ((), .inr (.inl (⟨6, _⟩, false))) => (175897350429 / 1000000000000)
  | .inl ((), .inr (.inr (.inl ⟨3, _⟩))) => (-1321341 / 1000000)
  | .inl ((), .inr (.inr (.inl ⟨4, _⟩))) => (1497238350429 / 1000000000000)
  | .inl ((), .inr (.inr (.inl ⟨5, _⟩))) => (-11028600429 / 1000000000000)
  | .inl ((), .inr (.inr (.inr ⟨1, _⟩))) => (-749403409091 / 250000000000)
  | .inl ((), .inr (.inr (.inr ⟨2, _⟩))) => (1998409090909 / 500000000000)
  | .inl ((), .inr (.inr (.inr ⟨3, _⟩))) => (-26379 / 80000)
  | .inl ((), .inr (.inr (.inr ⟨4, _⟩))) => (26379 / 160000)
  | .inl ((), .inr (.inr (.inr ⟨10, _⟩))) => (26379 / 160000)
  | .inr (.inl ((), .inl (0, false))) => (1012593 / 1000000)
  | .inr (.inl ((), .inl (0, true))) => (141208909091 / 1000000000000)
  | .inr (.inl ((), .inl (1, false))) => (141208909091 / 1000000000000)
  | .inr (.inl ((), .inl (1, true))) => (127803 / 1000000)
  | .inr (.inl ((), .inl (2, false))) => (1386171 / 40000000)
  | .inr (.inl ((), .inl (2, true))) => (265437 / 8000000)
  | .inr (.inl ((), .inl (3, false))) => (265437 / 8000000)
  | .inr (.inl ((), .inl (3, true))) => (29493 / 1000000)
  | .inr (.inl ((), .inl (4, false))) => (29493 / 1000000)
  | .inr (.inl ((), .inl (4, true))) => (29493 / 1000000)
  | .inr (.inl ((), .inl (5, false))) => (265437 / 10000000)
  | .inr (.inl ((), .inl (5, true))) => (29493 / 1000000)
  | .inr (.inl ((), .inl (6, false))) => (29493 / 1000000)
  | .inr (.inl ((), .inl (6, true))) => (88479 / 4000000)
  | .inr (.inl ((), .inl (7, false))) => (88479 / 4000000)
  | .inr (.inl ((), .inl (7, true))) => (29493 / 1600000)
  | .inr (.inl ((), .inl (8, false))) => (29493 / 1600000)
  | .inr (.inl ((), .inl (8, true))) => (29493 / 2000000)
  | .inr (.inl ((), .inl (9, false))) => (29493 / 2000000)
  | .inr (.inl ((), .inl (9, true))) => (88479 / 8000000)
  | .inr (.inl ((), .inl (10, false))) => (88479 / 8000000)
  | .inr (.inl ((), .inl (10, true))) => (29493 / 4000000)
  | .inr (.inl ((), .inl (11, false))) => (29493 / 4000000)
  | .inr (.inl ((), .inl (11, true))) => (29493 / 8000000)
  | .inr (.inl ((), .inl (12, false))) => (29493 / 8000000)
  | .inr (.inl ((), .inr (0, false))) => (-1012593 / 1000000)
  | .inr (.inl ((), .inr (1, false))) => (-1012593 / 1000000)
  | .inr (.inl ((), .inr (2, false))) => (-1012593 / 1000000)
  | .inr (.inl ((), .inr (3, false))) => (-1012593 / 1000000)
  | .inr (.inl ((), .inr (4, false))) => (-1012593 / 1000000)
  | .inr (.inl ((), .inr (5, false))) => (-2084661 / 2000000)
  | .inr (.inl ((), .inr (6, false))) => (-2084661 / 2000000)
  | .inr (.inl ((), .inr (7, false))) => (-9613057 / 8000000)
  | .inr (.inl ((), .inr (7, true))) => (26379 / 160000)
  | .inr (.inl ((), .inr (8, false))) => (-9613057 / 8000000)
  | .inr (.inl ((), .inr (8, true))) => (26379 / 160000)
  | .inr (.inl ((), .inr (9, false))) => (-9613057 / 8000000)
  | .inr (.inl ((), .inr (9, true))) => (26379 / 160000)
  | .inr (.inl ((), .inr (10, false))) => (-9613057 / 8000000)
  | .inr (.inl ((), .inr (10, true))) => (26379 / 160000)
  | .inr (.inl ((), .inr (11, false))) => (-9613057 / 8000000)
  | .inr (.inl ((), .inr (11, true))) => (26379 / 160000)
  | .inr (.inl ((), .inr (12, false))) => (-9613057 / 8000000)
  | .inr (.inl ((), .inr (12, true))) => (26379 / 160000)
  | _ => 0

def certificate : UpperCertificate Row ℚ where
  multiplier := multipliers
  rowCap i := ((data.linearProblem.rows i).support (multipliers i)).getD 0
  residualBound := (36047 / 73275000000000000)

def bound : ℚ := (-48188195138588724580759 / 48410630887500000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : data.verifyTransportUpper certificate bound = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem payoff_pieces : ∀ h, (payout h).verifyPieces firstGrid.cell lastGrid.cell = true := by
  decide +kernel

theorem witness_gap :
    0 ≤ bound - (-DufetelleMath.Examples.ArchivedSPXPrimal.August1545.Fixings02Memory.lowLaw.price DufetelleMath.Examples.ArchivedSPXPrimal.August1545.Fixings02Memory.contract) ∧ bound - (-DufetelleMath.Examples.ArchivedSPXPrimal.August1545.Fixings02Memory.lowLaw.price DufetelleMath.Examples.ArchivedSPXPrimal.August1545.Fixings02Memory.contract) ≤ (1 / 100000 : ℚ) := by
  rw [DufetelleMath.Examples.ArchivedSPXPrimal.August1545.Fixings02Memory.low_price]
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
  | .inl ((), .inl false) => (-95704158147 / 1000000000000)
  | .inl ((), .inl true) => (87346218707 / 1000000000000)
  | .inl ((), .inr (.inl (⟨1, _⟩, true))) => (19021680339 / 1000000000000)
  | .inl ((), .inr (.inl (⟨4, _⟩, false))) => (226316156433 / 1000000000000)
  | .inl ((), .inr (.inl (⟨5, _⟩, true))) => (45263231287 / 1000000000000)
  | .inl ((), .inr (.inl (⟨12, _⟩, false))) => (4233197631 / 50000000000)
  | .inl ((), .inr (.inr (.inl ⟨0, _⟩))) => (-94945134613 / 1000000000000)
  | .inl ((), .inr (.inr (.inl ⟨1, _⟩))) => (19021680339 / 1000000000000)
  | .inl ((), .inr (.inr (.inl ⟨3, _⟩))) => (-271579387719 / 1000000000000)
  | .inl ((), .inr (.inr (.inl ⟨4, _⟩))) => (45263231287 / 1000000000000)
  | .inl ((), .inr (.inr (.inl ⟨5, _⟩))) => (-1147814866251 / 1000000000000)
  | .inl ((), .inr (.inr (.inr ⟨0, _⟩))) => (538196150209 / 1000000000000)
  | .inl ((), .inr (.inr (.inr ⟨1, _⟩))) => (-136645629323 / 250000000000)
  | .inl ((), .inr (.inr (.inr ⟨2, _⟩))) => (24873262281 / 62500000000)
  | .inl ((), .inr (.inr (.inr ⟨3, _⟩))) => (-481210312617 / 1000000000000)
  | .inl ((), .inr (.inr (.inr ⟨4, _⟩))) => (80201718769 / 1000000000000)
  | .inl ((), .inr (.inr (.inr ⟨5, _⟩))) => (1134940721071 / 1000000000000)
  | .inl ((), .inr (.inr (.inr ⟨6, _⟩))) => (326536520319 / 1000000000000)
  | .inl ((), .inr (.inr (.inr ⟨10, _⟩))) => (87346218707 / 1000000000000)
  | .inr (.inl (false, .inl (0, false))) => (1424125250657 / 1000000000000)
  | .inr (.inl (false, .inl (0, true))) => (81679 / 80000)
  | .inr (.inl (false, .inl (1, false))) => (81679 / 80000)
  | .inr (.inl (false, .inl (1, true))) => (81679 / 80000)
  | .inr (.inl (false, .inl (2, false))) => (1113095380759 / 1000000000000)
  | .inr (.inl (false, .inl (2, true))) => (1101461183343 / 1000000000000)
  | .inr (.inl (false, .inl (3, false))) => (1101461183343 / 1000000000000)
  | .inr (.inl (false, .inl (3, true))) => (215158986151 / 200000000000)
  | .inr (.inl (false, .inl (4, false))) => (215158986151 / 200000000000)
  | .inr (.inl (false, .inl (4, true))) => (211052385737 / 200000000000)
  | .inr (.inl (false, .inl (5, false))) => (275046319219 / 250000000000)
  | .inr (.inl (false, .inl (5, true))) => (136706158429 / 125000000000)
  | .inr (.inl (false, .inl (6, false))) => (136706158429 / 125000000000)
  | .inr (.inl (false, .inl (6, true))) => (265242305053 / 250000000000)
  | .inr (.inl (false, .inl (7, false))) => (265242305053 / 250000000000)
  | .inr (.inl (false, .inl (7, true))) => (1028289172993 / 1000000000000)
  | .inr (.inl (false, .inl (8, false))) => (1028289172993 / 1000000000000)
  | .inr (.inl (false, .inl (8, true))) => (81679 / 80000)
  | .inr (.inl (false, .inl (9, false))) => (81679 / 80000)
  | .inr (.inl (false, .inl (9, true))) => (81679 / 80000)
  | .inr (.inl (false, .inl (10, false))) => (81679 / 80000)
  | .inr (.inl (false, .inl (10, true))) => (81679 / 80000)
  | .inr (.inl (false, .inl (11, false))) => (81679 / 80000)
  | .inr (.inl (false, .inl (11, true))) => (81679 / 80000)
  | .inr (.inl (false, .inl (12, false))) => (81679 / 80000)
  | .inr (.inl (false, .inl (12, true))) => (81679 / 80000)
  | .inr (.inl (false, .inl (13, false))) => (81679 / 80000)
  | .inr (.inl (false, .inr (0, false))) => (-1424125250657 / 1000000000000)
  | .inr (.inl (false, .inr (0, true))) => (1461477241391 / 1000000000000)
  | .inr (.inl (false, .inr (1, false))) => (-1424125250657 / 1000000000000)
  | .inr (.inl (false, .inr (1, true))) => (1461477241391 / 1000000000000)
  | .inr (.inl (false, .inr (2, false))) => (-1424125250657 / 1000000000000)
  | .inr (.inl (false, .inr (2, true))) => (1461477241391 / 1000000000000)
  | .inr (.inl (false, .inr (3, false))) => (-1424125250657 / 1000000000000)
  | .inr (.inl (false, .inr (3, true))) => (1461477241391 / 1000000000000)
  | .inr (.inl (false, .inr (4, false))) => (-278818446711 / 250000000000)
  | .inr (.inl (false, .inr (4, true))) => (1147814866251 / 1000000000000)
  | .inr (.inl (false, .inr (5, false))) => (-278818446711 / 250000000000)
  | .inr (.inl (false, .inr (5, true))) => (1147814866251 / 1000000000000)
  | .inr (.inl (false, .inr (6, false))) => (-278818446711 / 250000000000)
  | .inr (.inl (false, .inr (6, true))) => (1147814866251 / 1000000000000)
  | .inr (.inl (false, .inr (12, false))) => (-2339144679 / 1000000000000)
  | .inr (.inl (false, .inr (12, true))) => (2682266087 / 1000000000000)
  | .inr (.inl (true, .inl (0, false))) => (87309658147 / 1000000000000)
  | .inr (.inl (true, .inl (0, true))) => (-850285590909 / 1000000000000)
  | .inr (.inl (true, .inl (1, false))) => (-850285590909 / 1000000000000)
  | .inr (.inl (true, .inl (1, true))) => (-1727383 / 2000000)
  | .inr (.inl (true, .inl (2, false))) => (-955799380759 / 1000000000000)
  | .inr (.inl (true, .inl (2, true))) => (-95310245607 / 100000000000)
  | .inr (.inl (true, .inl (3, false))) => (-95310245607 / 100000000000)
  | .inr (.inl (true, .inl (3, true))) => (-1924003 / 2000000)
  | .inr (.inl (true, .inl (4, false))) => (-1924003 / 2000000)
  | .inr (.inl (true, .inl (4, true))) => (-1924003 / 2000000)
  | .inr (.inl (true, .inl (5, false))) => (-1006924848191 / 1000000000000)
  | .inr (.inl (true, .inl (5, true))) => (-31478608669 / 31250000000)
  | .inr (.inl (true, .inl (6, false))) => (-62845130579 / 62500000000)
  | .inr (.inl (true, .inl (6, true))) => (-252317155873 / 250000000000)
  | .inr (.inl (true, .inl (7, false))) => (-252317155873 / 250000000000)
  | .inr (.inl (true, .inl (7, true))) => (-1011221769577 / 1000000000000)
  | .inr (.inl (true, .inl (8, false))) => (-1011221769577 / 1000000000000)
  | .inr (.inl (true, .inl (8, true))) => (-1013174915661 / 1000000000000)
  | .inr (.inl (true, .inl (9, false))) => (-1013174915661 / 1000000000000)
  | .inr (.inl (true, .inl (9, true))) => (-507564030873 / 500000000000)
  | .inr (.inl (true, .inl (10, false))) => (-507564030873 / 500000000000)
  | .inr (.inl (true, .inl (10, true))) => (-1017081207831 / 1000000000000)
  | .inr (.inl (true, .inl (11, false))) => (-1017081207831 / 1000000000000)
  | .inr (.inl (true, .inl (11, true))) => (-203806870783 / 200000000000)
  | .inr (.inl (true, .inl (12, false))) => (-203806870783 / 200000000000)
  | .inr (.inl (true, .inl (12, true))) => (-81679 / 80000)
  | .inr (.inl (true, .inl (13, false))) => (-81679 / 80000)
  | .inr (.inl (true, .inr (0, false))) => (-87309658147 / 1000000000000)
  | .inr (.inl (true, .inr (0, true))) => (75923454273 / 1000000000000)
  | .inr (.inl (true, .inr (1, false))) => (-42197 / 2000000)
  | .inr (.inl (true, .inr (2, false))) => (-42197 / 2000000)
  | .inr (.inl (true, .inr (3, false))) => (-42197 / 2000000)
  | .inr (.inl (true, .inr (4, false))) => (-117047158147 / 1000000000000)
  | .inr (.inl (true, .inr (4, true))) => (87346218707 / 1000000000000)
  | .inr (.inl (true, .inr (5, false))) => (-117047158147 / 1000000000000)
  | .inr (.inl (true, .inr (5, true))) => (87346218707 / 1000000000000)
  | .inr (.inl (true, .inr (6, false))) => (-117047158147 / 1000000000000)
  | .inr (.inl (true, .inr (6, true))) => (87346218707 / 1000000000000)
  | .inr (.inl (true, .inr (7, false))) => (-95704158147 / 1000000000000)
  | .inr (.inl (true, .inr (7, true))) => (87346218707 / 1000000000000)
  | .inr (.inl (true, .inr (8, false))) => (-95704158147 / 1000000000000)
  | .inr (.inl (true, .inr (8, true))) => (87346218707 / 1000000000000)
  | .inr (.inl (true, .inr (9, false))) => (-95704158147 / 1000000000000)
  | .inr (.inl (true, .inr (9, true))) => (87346218707 / 1000000000000)
  | .inr (.inl (true, .inr (10, false))) => (-95704158147 / 1000000000000)
  | .inr (.inl (true, .inr (10, true))) => (87346218707 / 1000000000000)
  | .inr (.inl (true, .inr (11, false))) => (-95704158147 / 1000000000000)
  | .inr (.inl (true, .inr (11, true))) => (87346218707 / 1000000000000)
  | _ => 0

def certificate : UpperCertificate Row ℚ where
  multiplier := multipliers
  rowCap i := ((data.linearProblem.rows i).support (multipliers i)).getD 0
  residualBound := (48581 / 24425000000000000)

def bound : ℚ := (204602828450944080473 / 12102657721875000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : data.verifyTransportUpper certificate bound = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem payoff_pieces : ∀ h, (payout h).verifyPieces firstGrid.cell lastGrid.cell = true := by
  decide +kernel

theorem witness_gap :
    0 ≤ bound - (DufetelleMath.Examples.ArchivedSPXPrimal.August1545.Fixings02Memory.pairLeft.price DufetelleMath.Examples.ArchivedSPXPrimal.August1545.Fixings02Memory.contract - DufetelleMath.Examples.ArchivedSPXPrimal.August1545.Fixings02Memory.pairRight.price DufetelleMath.Examples.ArchivedSPXPrimal.August1545.Fixings02Memory.contract) ∧ bound - (DufetelleMath.Examples.ArchivedSPXPrimal.August1545.Fixings02Memory.pairLeft.price DufetelleMath.Examples.ArchivedSPXPrimal.August1545.Fixings02Memory.contract - DufetelleMath.Examples.ArchivedSPXPrimal.August1545.Fixings02Memory.pairRight.price DufetelleMath.Examples.ArchivedSPXPrimal.August1545.Fixings02Memory.contract) ≤ (1 / 100000 : ℚ) := by
  rw [DufetelleMath.Examples.ArchivedSPXPrimal.August1545.Fixings02Memory.price_gap]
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
  | .inl ((), .inl false) => (10309 / 10000)
  | .inl ((), .inr (.inr (.inl ⟨5, _⟩))) => (-208211309091 / 200000000000)
  | .inl ((), .inr (.inr (.inr ⟨0, _⟩))) => (1279761 / 125000)
  | .inl ((), .inr (.inr (.inr ⟨1, _⟩))) => (-15790802363637 / 1000000000000)
  | .inl ((), .inr (.inr (.inr ⟨2, _⟩))) => (2255828909091 / 500000000000)
  | .inl ((), .inr (.inr (.inr ⟨6, _⟩))) => (519909090909 / 1000000000000)
  | .inl ((), .inr (.inr (.inr ⟨7, _⟩))) => (104229490909 / 200000000000)
  | .inr (.inl ((), .inl (2, false))) => (136162679171 / 1000000000000)
  | .inr (.inl ((), .inl (2, true))) => (126932241587 / 1000000000000)
  | .inr (.inl ((), .inl (3, false))) => (126932241587 / 1000000000000)
  | .inr (.inl ((), .inl (3, true))) => (51928073813 / 500000000000)
  | .inr (.inl ((), .inl (4, false))) => (51928073813 / 500000000000)
  | .inr (.inl ((), .inl (4, true))) => (40390026833 / 500000000000)
  | .inr (.inl ((), .inl (5, false))) => (40390026833 / 500000000000)
  | .inr (.inl ((), .inl (5, true))) => (28851979853 / 500000000000)
  | .inr (.inl ((), .inl (6, false))) => (28851979853 / 500000000000)
  | .inr (.inl ((), .inl (6, true))) => (6925573149 / 200000000000)
  | .inr (.inl ((), .inl (7, false))) => (6925573149 / 200000000000)
  | .inr (.inl ((), .inl (7, true))) => (2310354357 / 200000000000)
  | .inr (.inl ((), .inl (8, false))) => (2310354357 / 200000000000)
  | .inr (.inl ((), .inr (0, true))) => (208211309091 / 200000000000)
  | .inr (.inl ((), .inr (1, true))) => (208211309091 / 200000000000)
  | .inr (.inl ((), .inr (2, true))) => (208211309091 / 200000000000)
  | .inr (.inl ((), .inr (3, true))) => (208211309091 / 200000000000)
  | .inr (.inl ((), .inr (4, true))) => (208211309091 / 200000000000)
  | .inr (.inl ((), .inr (5, true))) => (208211309091 / 200000000000)
  | .inr (.inl ((), .inr (6, false))) => (10309 / 10000)
  | .inr (.inl ((), .inr (7, false))) => (10309 / 10000)
  | .inr (.inl ((), .inr (8, false))) => (10309 / 10000)
  | .inr (.inl ((), .inr (9, false))) => (10309 / 10000)
  | .inr (.inl ((), .inr (10, false))) => (10309 / 10000)
  | .inr (.inl ((), .inr (11, false))) => (10309 / 10000)
  | _ => 0

def certificate : UpperCertificate Row ℚ where
  multiplier := multipliers
  rowCap i := ((data.linearProblem.rows i).support (multipliers i)).getD 0
  residualBound := (209023 / 219299500000000000)

def bound : ℚ := (14272001020086548019063 / 13798543839500000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : data.verifyTransportUpper certificate bound = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem payoff_pieces : ∀ h, (payout h).verifyPieces firstGrid.cell lastGrid.cell = true := by
  decide +kernel

theorem witness_gap :
    0 ≤ bound - (DufetelleMath.Examples.ArchivedSPXPrimal.August1545.Fixings03Autocall.highLaw.price DufetelleMath.Examples.ArchivedSPXPrimal.August1545.Fixings03Autocall.contract) ∧ bound - (DufetelleMath.Examples.ArchivedSPXPrimal.August1545.Fixings03Autocall.highLaw.price DufetelleMath.Examples.ArchivedSPXPrimal.August1545.Fixings03Autocall.contract) ≤ (1 / 100000 : ℚ) := by
  rw [DufetelleMath.Examples.ArchivedSPXPrimal.August1545.Fixings03Autocall.high_price]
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
  | .inl ((), .inl false) => (-10309 / 10000)
  | .inl ((), .inr (.inl (⟨5, _⟩, false))) => (169522662739 / 200000000000)
  | .inl ((), .inr (.inr (.inl ⟨4, _⟩))) => (169522662739 / 200000000000)
  | .inl ((), .inr (.inr (.inl ⟨5, _⟩))) => (-169522662739 / 200000000000)
  | .inl ((), .inr (.inr (.inr ⟨1, _⟩))) => (-6499239727273 / 1000000000000)
  | .inl ((), .inr (.inr (.inr ⟨2, _⟩))) => (1874013909091 / 250000000000)
  | .inr (.inl ((), .inl (0, false))) => (131247 / 125000)
  | .inr (.inl ((), .inl (0, true))) => (188253272727 / 1000000000000)
  | .inr (.inl ((), .inl (1, false))) => (188253272727 / 1000000000000)
  | .inr (.inl ((), .inl (1, true))) => (43749 / 250000)
  | .inr (.inl ((), .inr (0, false))) => (-131247 / 125000)
  | .inr (.inl ((), .inr (1, false))) => (-131247 / 125000)
  | .inr (.inl ((), .inr (2, false))) => (-131247 / 125000)
  | .inr (.inl ((), .inr (3, false))) => (-131247 / 125000)
  | .inr (.inl ((), .inr (4, false))) => (-131247 / 125000)
  | .inr (.inl ((), .inr (5, false))) => (-131247 / 125000)
  | .inr (.inl ((), .inr (6, false))) => (-10309 / 10000)
  | .inr (.inl ((), .inr (7, false))) => (-10309 / 10000)
  | .inr (.inl ((), .inr (8, false))) => (-10309 / 10000)
  | .inr (.inl ((), .inr (9, false))) => (-10309 / 10000)
  | .inr (.inl ((), .inr (10, false))) => (-10309 / 10000)
  | .inr (.inl ((), .inr (11, false))) => (-10309 / 10000)
  | _ => 0

def certificate : UpperCertificate Row ℚ where
  multiplier := multipliers
  rowCap i := ((data.linearProblem.rows i).support (multipliers i)).getD 0
  residualBound := (3 / 11000000000000)

def bound : ℚ := (-151371251522086630295649 / 151783982234500000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : data.verifyTransportUpper certificate bound = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem payoff_pieces : ∀ h, (payout h).verifyPieces firstGrid.cell lastGrid.cell = true := by
  decide +kernel

theorem witness_gap :
    0 ≤ bound - (-DufetelleMath.Examples.ArchivedSPXPrimal.August1545.Fixings03Autocall.lowLaw.price DufetelleMath.Examples.ArchivedSPXPrimal.August1545.Fixings03Autocall.contract) ∧ bound - (-DufetelleMath.Examples.ArchivedSPXPrimal.August1545.Fixings03Autocall.lowLaw.price DufetelleMath.Examples.ArchivedSPXPrimal.August1545.Fixings03Autocall.contract) ≤ (1 / 100000 : ℚ) := by
  rw [DufetelleMath.Examples.ArchivedSPXPrimal.August1545.Fixings03Autocall.low_price]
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
  | .inl ((), .inr (.inl (⟨5, _⟩, false))) => (67609382739 / 200000000000)
  | .inl ((), .inr (.inr (.inl ⟨4, _⟩))) => (67609382739 / 200000000000)
  | .inl ((), .inr (.inr (.inl ⟨5, _⟩))) => (-278136902739 / 200000000000)
  | .inl ((), .inr (.inr (.inr ⟨1, _⟩))) => (-2288689327273 / 1000000000000)
  | .inl ((), .inr (.inr (.inr ⟨2, _⟩))) => (558216909091 / 250000000000)
  | .inl ((), .inr (.inr (.inr ⟨6, _⟩))) => (1315797 / 1250000)
  | .inr (.inl (false, .inl (0, false))) => (10309 / 10000)
  | .inr (.inl (false, .inl (0, true))) => (10309 / 10000)
  | .inr (.inl (false, .inl (1, false))) => (10309 / 10000)
  | .inr (.inl (false, .inl (1, true))) => (10309 / 10000)
  | .inr (.inl (false, .inl (2, false))) => (7230607 / 6250000)
  | .inr (.inl (false, .inl (2, true))) => (286891 / 250000)
  | .inr (.inl (false, .inl (3, false))) => (286891 / 250000)
  | .inr (.inl (false, .inl (3, true))) => (1405289 / 1250000)
  | .inr (.inl (false, .inl (4, false))) => (1405289 / 1250000)
  | .inr (.inl (false, .inl (4, true))) => (1376123 / 1250000)
  | .inr (.inl (false, .inl (5, false))) => (1376123 / 1250000)
  | .inr (.inl (false, .inl (5, true))) => (1346957 / 1250000)
  | .inr (.inl (false, .inl (6, false))) => (1346957 / 1250000)
  | .inr (.inl (false, .inl (6, true))) => (1317791 / 1250000)
  | .inr (.inl (false, .inl (7, false))) => (1317791 / 1250000)
  | .inr (.inl (false, .inl (7, true))) => (10309 / 10000)
  | .inr (.inl (false, .inl (8, false))) => (10309 / 10000)
  | .inr (.inl (false, .inl (8, true))) => (10309 / 10000)
  | .inr (.inl (false, .inl (9, false))) => (10309 / 10000)
  | .inr (.inl (false, .inl (9, true))) => (10309 / 10000)
  | .inr (.inl (false, .inl (10, false))) => (10309 / 10000)
  | .inr (.inl (false, .inl (10, true))) => (10309 / 10000)
  | .inr (.inl (false, .inl (11, false))) => (10309 / 10000)
  | .inr (.inl (false, .inl (11, true))) => (10309 / 10000)
  | .inr (.inl (false, .inl (12, false))) => (10309 / 10000)
  | .inr (.inl (false, .inr (0, false))) => (-10309 / 10000)
  | .inr (.inl (false, .inr (0, true))) => (1315797 / 1250000)
  | .inr (.inl (false, .inr (1, false))) => (-10309 / 10000)
  | .inr (.inl (false, .inr (1, true))) => (1315797 / 1250000)
  | .inr (.inl (false, .inr (2, false))) => (-10309 / 10000)
  | .inr (.inl (false, .inr (2, true))) => (1315797 / 1250000)
  | .inr (.inl (false, .inr (3, false))) => (-10309 / 10000)
  | .inr (.inl (false, .inr (3, true))) => (1315797 / 1250000)
  | .inr (.inl (false, .inr (4, false))) => (-10309 / 10000)
  | .inr (.inl (false, .inr (4, true))) => (1315797 / 1250000)
  | .inr (.inl (false, .inr (5, false))) => (-10309 / 10000)
  | .inr (.inl (false, .inr (5, true))) => (1315797 / 1250000)
  | .inr (.inl (true, .inl (0, false))) => (4769 / 250000)
  | .inr (.inl (true, .inl (0, true))) => (-842646727273 / 1000000000000)
  | .inr (.inl (true, .inl (1, false))) => (-842646727273 / 1000000000000)
  | .inr (.inl (true, .inl (1, true))) => (-26747 / 31250)
  | .inr (.inl (true, .inl (2, false))) => (-3068441 / 3125000)
  | .inr (.inl (true, .inl (2, true))) => (-490703090909 / 500000000000)
  | .inr (.inl (true, .inl (3, false))) => (-490703090909 / 500000000000)
  | .inr (.inl (true, .inl (3, true))) => (-10309 / 10000)
  | .inr (.inl (true, .inl (4, false))) => (-10309 / 10000)
  | .inr (.inl (true, .inl (4, true))) => (-10309 / 10000)
  | .inr (.inl (true, .inl (5, false))) => (-10309 / 10000)
  | .inr (.inl (true, .inl (5, true))) => (-10309 / 10000)
  | .inr (.inl (true, .inl (6, false))) => (-10309 / 10000)
  | .inr (.inl (true, .inl (6, true))) => (-10309 / 10000)
  | .inr (.inl (true, .inl (7, false))) => (-10309 / 10000)
  | .inr (.inl (true, .inl (7, true))) => (-10309 / 10000)
  | .inr (.inl (true, .inl (8, false))) => (-10309 / 10000)
  | .inr (.inl (true, .inl (8, true))) => (-10309 / 10000)
  | .inr (.inl (true, .inl (9, false))) => (-10309 / 10000)
  | .inr (.inl (true, .inl (9, true))) => (-10309 / 10000)
  | .inr (.inl (true, .inl (10, false))) => (-10309 / 10000)
  | .inr (.inl (true, .inl (10, true))) => (-10309 / 10000)
  | .inr (.inl (true, .inl (11, false))) => (-10309 / 10000)
  | .inr (.inl (true, .inl (11, true))) => (-10309 / 10000)
  | .inr (.inl (true, .inl (12, false))) => (-10309 / 10000)
  | .inr (.inl (true, .inr (0, false))) => (-4769 / 250000)
  | .inr (.inl (true, .inr (1, false))) => (-4769 / 250000)
  | .inr (.inl (true, .inr (2, false))) => (-4769 / 250000)
  | .inr (.inl (true, .inr (3, false))) => (-4769 / 250000)
  | .inr (.inl (true, .inr (4, false))) => (-4769 / 250000)
  | .inr (.inl (true, .inr (5, false))) => (-4769 / 250000)
  | _ => 0

def certificate : UpperCertificate Row ℚ where
  multiplier := multipliers
  rowCap i := ((data.linearProblem.rows i).support (multipliers i)).getD 0
  residualBound := (3 / 11000000000000)

def bound : ℚ := (1060478093076878741847 / 37945995558625000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : data.verifyTransportUpper certificate bound = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem payoff_pieces : ∀ h, (payout h).verifyPieces firstGrid.cell lastGrid.cell = true := by
  decide +kernel

theorem witness_gap :
    0 ≤ bound - (DufetelleMath.Examples.ArchivedSPXPrimal.August1545.Fixings03Autocall.pairLeft.price DufetelleMath.Examples.ArchivedSPXPrimal.August1545.Fixings03Autocall.contract - DufetelleMath.Examples.ArchivedSPXPrimal.August1545.Fixings03Autocall.pairRight.price DufetelleMath.Examples.ArchivedSPXPrimal.August1545.Fixings03Autocall.contract) ∧ bound - (DufetelleMath.Examples.ArchivedSPXPrimal.August1545.Fixings03Autocall.pairLeft.price DufetelleMath.Examples.ArchivedSPXPrimal.August1545.Fixings03Autocall.contract - DufetelleMath.Examples.ArchivedSPXPrimal.August1545.Fixings03Autocall.pairRight.price DufetelleMath.Examples.ArchivedSPXPrimal.August1545.Fixings03Autocall.contract) ≤ (1 / 100000 : ℚ) := by
  rw [DufetelleMath.Examples.ArchivedSPXPrimal.August1545.Fixings03Autocall.price_gap]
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
  | .inl ((), .inl false) => (81679 / 80000)
  | .inl ((), .inr (.inl (⟨2, _⟩, false))) => (94504083991 / 1000000000000)
  | .inl ((), .inr (.inl (⟨4, _⟩, false))) => (1610810461 / 40000000000)
  | .inl ((), .inr (.inl (⟨5, _⟩, true))) => (1610810461 / 200000000000)
  | .inl ((), .inr (.inr (.inl ⟨1, _⟩))) => (94504083991 / 1000000000000)
  | .inl ((), .inr (.inr (.inl ⟨2, _⟩))) => (-8154042099 / 12500000000)
  | .inl ((), .inr (.inr (.inl ⟨3, _⟩))) => (-4832431383 / 100000000000)
  | .inl ((), .inr (.inr (.inl ⟨4, _⟩))) => (1610810461 / 200000000000)
  | .inl ((), .inr (.inr (.inl ⟨5, _⟩))) => (-47085566689 / 100000000000)
  | .inl ((), .inr (.inr (.inr ⟨0, _⟩))) => (637362329651 / 250000000000)
  | .inl ((), .inr (.inr (.inr ⟨1, _⟩))) => (-1057106744923 / 250000000000)
  | .inl ((), .inr (.inr (.inr ⟨2, _⟩))) => (1426434122099 / 500000000000)
  | .inl ((), .inr (.inr (.inr ⟨3, _⟩))) => (-3947391 / 2000000)
  | .inl ((), .inr (.inr (.inr ⟨4, _⟩))) => (1315797 / 4000000)
  | .inl ((), .inr (.inr (.inr ⟨6, _⟩))) => (42002419233 / 250000000000)
  | .inl ((), .inr (.inr (.inr ⟨7, _⟩))) => (151422994979 / 500000000000)
  | .inr (.inl ((), .inl (1, true))) => (16953353479 / 500000000000)
  | .inr (.inl ((), .inl (2, false))) => (16953353479 / 500000000000)
  | .inr (.inl ((), .inl (2, true))) => (7063897283 / 125000000000)
  | .inr (.inl ((), .inl (3, false))) => (7063897283 / 125000000000)
  | .inr (.inl ((), .inl (3, true))) => (19294903669 / 1000000000000)
  | .inr (.inl ((), .inl (4, false))) => (19294903669 / 1000000000000)
  | .inr (.inl ((), .inl (4, true))) => (4011130179 / 100000000000)
  | .inr (.inl ((), .inl (5, false))) => (4011130179 / 100000000000)
  | .inr (.inl ((), .inl (5, true))) => (1132885033 / 25000000000)
  | .inr (.inl ((), .inl (6, false))) => (1132885033 / 25000000000)
  | .inr (.inl ((), .inl (6, true))) => (2758689897 / 100000000000)
  | .inr (.inl ((), .inl (7, false))) => (2758689897 / 100000000000)
  | .inr (.inl ((), .inl (7, true))) => (17149896621 / 1000000000000)
  | .inr (.inl ((), .inl (8, false))) => (17149896621 / 1000000000000)
  | .inr (.inl ((), .inl (8, true))) => (6712894271 / 1000000000000)
  | .inr (.inl ((), .inl (9, false))) => (6712894271 / 1000000000000)
  | .inr (.inl ((), .inr (0, true))) => (133618151543 / 125000000000)
  | .inr (.inl ((), .inr (1, true))) => (133618151543 / 125000000000)
  | .inr (.inl ((), .inr (2, true))) => (133618151543 / 125000000000)
  | .inr (.inl ((), .inr (3, false))) => (129210496077 / 250000000000)
  | .inr (.inl ((), .inr (3, true))) => (102225185683 / 200000000000)
  | .inr (.inl ((), .inr (4, false))) => (1109451 / 2000000)
  | .inr (.inl ((), .inr (4, true))) => (47085566689 / 100000000000)
  | .inr (.inl ((), .inr (5, false))) => (1109451 / 2000000)
  | .inr (.inl ((), .inr (5, true))) => (47085566689 / 100000000000)
  | .inr (.inl ((), .inr (6, false))) => (1109451 / 2000000)
  | .inr (.inl ((), .inr (6, true))) => (47085566689 / 100000000000)
  | .inr (.inl ((), .inr (7, false))) => (81679 / 80000)
  | .inr (.inl ((), .inr (8, false))) => (81679 / 80000)
  | .inr (.inl ((), .inr (9, false))) => (81679 / 80000)
  | .inr (.inl ((), .inr (10, false))) => (81679 / 80000)
  | .inr (.inl ((), .inr (11, false))) => (81679 / 80000)
  | .inr (.inl ((), .inr (12, false))) => (81679 / 80000)
  | _ => 0

def certificate : UpperCertificate Row ℚ where
  multiplier := multipliers
  rowCap i := ((data.linearProblem.rows i).support (multipliers i)).getD 0
  residualBound := (891963 / 1096497500000000000)

def bound : ℚ := (10030816648666024077959 / 9856102742500000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : data.verifyTransportUpper certificate bound = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem payoff_pieces : ∀ h, (payout h).verifyPieces firstGrid.cell lastGrid.cell = true := by
  decide +kernel

theorem witness_gap :
    0 ≤ bound - (DufetelleMath.Examples.ArchivedSPXPrimal.August1545.Fixings03Memory.highLaw.price DufetelleMath.Examples.ArchivedSPXPrimal.August1545.Fixings03Memory.contract) ∧ bound - (DufetelleMath.Examples.ArchivedSPXPrimal.August1545.Fixings03Memory.highLaw.price DufetelleMath.Examples.ArchivedSPXPrimal.August1545.Fixings03Memory.contract) ≤ (1 / 100000 : ℚ) := by
  rw [DufetelleMath.Examples.ArchivedSPXPrimal.August1545.Fixings03Memory.high_price]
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
  | .inl ((), .inl false) => (-283892098147 / 250000000000)
  | .inl ((), .inl true) => (52747046367 / 500000000000)
  | .inl ((), .inr (.inl (⟨4, _⟩, true))) => (62921 / 2000000)
  | .inl ((), .inr (.inl (⟨5, _⟩, true))) => (1321341 / 1000000)
  | .inl ((), .inr (.inr (.inl ⟨3, _⟩))) => (-1321341 / 1000000)
  | .inl ((), .inr (.inr (.inl ⟨4, _⟩))) => (1321341 / 1000000)
  | .inl ((), .inr (.inr (.inl ⟨5, _⟩))) => (52747046367 / 500000000000)
  | .inl ((), .inr (.inr (.inr ⟨1, _⟩))) => (-2990447727273 / 1000000000000)
  | .inl ((), .inr (.inr (.inr ⟨2, _⟩))) => (996815909091 / 250000000000)
  | .inl ((), .inr (.inr (.inr ⟨3, _⟩))) => (-682832443597 / 1000000000000)
  | .inl ((), .inr (.inr (.inr ⟨4, _⟩))) => (577338350863 / 1000000000000)
  | .inl ((), .inr (.inr (.inr ⟨10, _⟩))) => (52747046367 / 500000000000)
  | .inr (.inl ((), .inl (0, false))) => (500683 / 500000)
  | .inr (.inl ((), .inl (0, true))) => (139643272727 / 1000000000000)
  | .inr (.inl ((), .inl (1, false))) => (139643272727 / 1000000000000)
  | .inr (.inl ((), .inl (1, true))) => (63193 / 500000)
  | .inr (.inl ((), .inl (2, false))) => (14583 / 500000)
  | .inr (.inl ((), .inl (2, true))) => (14583 / 500000)
  | .inr (.inl ((), .inl (3, false))) => (14583 / 500000)
  | .inr (.inl ((), .inl (3, true))) => (14583 / 500000)
  | .inr (.inl ((), .inl (4, false))) => (14583 / 500000)
  | .inr (.inl ((), .inl (4, true))) => (14583 / 500000)
  | .inr (.inl ((), .inl (5, false))) => (8418188027 / 500000000000)
  | .inr (.inl ((), .inl (5, true))) => (14583 / 500000)
  | .inr (.inl ((), .inl (6, false))) => (16368698941 / 1000000000000)
  | .inr (.inl ((), .inl (6, true))) => (7015156689 / 500000000000)
  | .inr (.inl ((), .inl (7, false))) => (7015156689 / 500000000000)
  | .inr (.inl ((), .inl (7, true))) => (2338385563 / 200000000000)
  | .inr (.inl ((), .inl (8, false))) => (2338385563 / 200000000000)
  | .inr (.inl ((), .inl (8, true))) => (2338385563 / 250000000000)
  | .inr (.inl ((), .inl (9, false))) => (2338385563 / 250000000000)
  | .inr (.inl ((), .inl (9, true))) => (7015156689 / 1000000000000)
  | .inr (.inl ((), .inl (10, false))) => (7015156689 / 1000000000000)
  | .inr (.inl ((), .inl (10, true))) => (2338385563 / 500000000000)
  | .inr (.inl ((), .inl (11, false))) => (2338385563 / 500000000000)
  | .inr (.inl ((), .inl (11, true))) => (2338385563 / 1000000000000)
  | .inr (.inl ((), .inl (12, false))) => (2338385563 / 1000000000000)
  | .inr (.inl ((), .inr (0, false))) => (-500683 / 500000)
  | .inr (.inl ((), .inr (1, false))) => (-500683 / 500000)
  | .inr (.inl ((), .inr (2, false))) => (-500683 / 500000)
  | .inr (.inl ((), .inr (3, false))) => (-500683 / 500000)
  | .inr (.inl ((), .inr (4, false))) => (-2062207 / 2000000)
  | .inr (.inl ((), .inr (4, true))) => (62921 / 2000000)
  | .inr (.inl ((), .inr (5, false))) => (-2062207 / 2000000)
  | .inr (.inl ((), .inr (6, false))) => (-2062207 / 2000000)
  | .inr (.inl ((), .inr (7, false))) => (-283892098147 / 250000000000)
  | .inr (.inl ((), .inr (7, true))) => (52747046367 / 500000000000)
  | .inr (.inl ((), .inr (8, false))) => (-283892098147 / 250000000000)
  | .inr (.inl ((), .inr (8, true))) => (52747046367 / 500000000000)
  | .inr (.inl ((), .inr (9, false))) => (-283892098147 / 250000000000)
  | .inr (.inl ((), .inr (9, true))) => (52747046367 / 500000000000)
  | .inr (.inl ((), .inr (10, false))) => (-283892098147 / 250000000000)
  | .inr (.inl ((), .inr (10, true))) => (52747046367 / 500000000000)
  | .inr (.inl ((), .inr (11, false))) => (-283892098147 / 250000000000)
  | .inr (.inl ((), .inr (11, true))) => (52747046367 / 500000000000)
  | .inr (.inl ((), .inr (12, false))) => (-283892098147 / 250000000000)
  | .inr (.inl ((), .inr (12, true))) => (52747046367 / 500000000000)
  | _ => 0

def certificate : UpperCertificate Row ℚ where
  multiplier := multipliers
  rowCap i := ((data.linearProblem.rows i).support (multipliers i)).getD 0
  residualBound := (3 / 11000000000000)

def bound : ℚ := (-37387160378930948635663 / 37945995558625000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : data.verifyTransportUpper certificate bound = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem payoff_pieces : ∀ h, (payout h).verifyPieces firstGrid.cell lastGrid.cell = true := by
  decide +kernel

theorem witness_gap :
    0 ≤ bound - (-DufetelleMath.Examples.ArchivedSPXPrimal.August1545.Fixings03Memory.lowLaw.price DufetelleMath.Examples.ArchivedSPXPrimal.August1545.Fixings03Memory.contract) ∧ bound - (-DufetelleMath.Examples.ArchivedSPXPrimal.August1545.Fixings03Memory.lowLaw.price DufetelleMath.Examples.ArchivedSPXPrimal.August1545.Fixings03Memory.contract) ≤ (1 / 100000 : ℚ) := by
  rw [DufetelleMath.Examples.ArchivedSPXPrimal.August1545.Fixings03Memory.low_price]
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
  | .inl ((), .inl false) => (-3766971171 / 200000000000)
  | .inl ((), .inl true) => (1734116383 / 100000000000)
  | .inl ((), .inr (.inl (⟨4, _⟩, false))) => (209177788699 / 1000000000000)
  | .inl ((), .inr (.inl (⟨5, _⟩, true))) => (2091777887 / 50000000000)
  | .inl ((), .inr (.inl (⟨6, _⟩, false))) => (16190116913 / 62500000000)
  | .inl ((), .inr (.inl (⟨12, _⟩, false))) => (1734116383 / 100000000000)
  | .inl ((), .inr (.inr (.inl ⟨3, _⟩))) => (-251013346439 / 1000000000000)
  | .inl ((), .inr (.inr (.inl ⟨4, _⟩))) => (75219357087 / 250000000000)
  | .inl ((), .inr (.inr (.inl ⟨5, _⟩))) => (-106566722919 / 100000000000)
  | .inl ((), .inr (.inr (.inr ⟨1, _⟩))) => (-539871646473 / 500000000000)
  | .inl ((), .inr (.inr (.inr ⟨2, _⟩))) => (253986768691 / 200000000000)
  | .inl ((), .inr (.inr (.inr ⟨3, _⟩))) => (-292632139631 / 1000000000000)
  | .inl ((), .inr (.inr (.inr ⟨4, _⟩))) => (6096502909 / 125000000000)
  | .inl ((), .inr (.inr (.inr ⟨6, _⟩))) => (1033144311111 / 1000000000000)
  | .inl ((), .inr (.inr (.inr ⟨10, _⟩))) => (1734116383 / 100000000000)
  | .inr (.inl (false, .inl (0, false))) => (15948422041 / 15625000000)
  | .inr (.inl (false, .inl (0, true))) => (15948422041 / 15625000000)
  | .inr (.inl (false, .inl (1, false))) => (15948422041 / 15625000000)
  | .inr (.inl (false, .inl (1, true))) => (15948422041 / 15625000000)
  | .inr (.inl (false, .inl (2, false))) => (272020826713 / 250000000000)
  | .inr (.inl (false, .inl (2, true))) => (1080931433057 / 1000000000000)
  | .inr (.inl (false, .inl (3, false))) => (1080931433057 / 1000000000000)
  | .inr (.inl (false, .inl (3, true))) => (106305174857 / 100000000000)
  | .inr (.inl (false, .inl (4, false))) => (106305174857 / 100000000000)
  | .inr (.inl (false, .inl (4, true))) => (1048748000981 / 1000000000000)
  | .inr (.inl (false, .inl (5, false))) => (54699064309 / 50000000000)
  | .inr (.inl (false, .inl (5, true))) => (1089401143957 / 1000000000000)
  | .inr (.inl (false, .inl (6, false))) => (1089401143957 / 1000000000000)
  | .inr (.inl (false, .inl (6, true))) => (533250216423 / 500000000000)
  | .inr (.inl (false, .inl (7, false))) => (533250216423 / 500000000000)
  | .inr (.inl (false, .inl (7, true))) => (208719944347 / 200000000000)
  | .inr (.inl (false, .inl (8, false))) => (208719944347 / 200000000000)
  | .inr (.inl (false, .inl (8, true))) => (15948422041 / 15625000000)
  | .inr (.inl (false, .inl (9, false))) => (15948422041 / 15625000000)
  | .inr (.inl (false, .inl (9, true))) => (15948422041 / 15625000000)
  | .inr (.inl (false, .inl (10, false))) => (15948422041 / 15625000000)
  | .inr (.inl (false, .inl (10, true))) => (15948422041 / 15625000000)
  | .inr (.inl (false, .inl (11, false))) => (15948422041 / 15625000000)
  | .inr (.inl (false, .inl (11, true))) => (15948422041 / 15625000000)
  | .inr (.inl (false, .inl (12, false))) => (15948422041 / 15625000000)
  | .inr (.inl (false, .inl (12, true))) => (15948422041 / 15625000000)
  | .inr (.inl (false, .inl (13, false))) => (15948422041 / 15625000000)
  | .inr (.inl (false, .inr (0, false))) => (-15948422041 / 15625000000)
  | .inr (.inl (false, .inr (0, true))) => (1033144311111 / 1000000000000)
  | .inr (.inl (false, .inr (1, false))) => (-15948422041 / 15625000000)
  | .inr (.inl (false, .inr (1, true))) => (1033144311111 / 1000000000000)
  | .inr (.inl (false, .inr (2, false))) => (-15948422041 / 15625000000)
  | .inr (.inl (false, .inr (2, true))) => (1033144311111 / 1000000000000)
  | .inr (.inl (false, .inr (3, false))) => (-15948422041 / 15625000000)
  | .inr (.inl (false, .inr (3, true))) => (1033144311111 / 1000000000000)
  | .inr (.inl (false, .inr (4, false))) => (-19854532813 / 25000000000)
  | .inr (.inl (false, .inr (4, true))) => (403312679291 / 500000000000)
  | .inr (.inl (false, .inr (5, false))) => (-19854532813 / 25000000000)
  | .inr (.inl (false, .inr (5, true))) => (403312679291 / 500000000000)
  | .inr (.inl (false, .inr (6, false))) => (-19854532813 / 25000000000)
  | .inr (.inl (false, .inr (6, true))) => (403312679291 / 500000000000)
  | .inr (.inl (false, .inr (7, false))) => (9015293 / 31250000000)
  | .inr (.inl (false, .inr (8, false))) => (9015293 / 31250000000)
  | .inr (.inl (false, .inr (9, false))) => (9015293 / 31250000000)
  | .inr (.inl (false, .inr (10, false))) => (9015293 / 31250000000)
  | .inr (.inl (false, .inr (11, false))) => (9015293 / 31250000000)
  | .inr (.inl (false, .inr (12, false))) => (9015293 / 31250000000)
  | .inr (.inl (true, .inl (0, false))) => (-498154769 / 1000000000000)
  | .inr (.inl (true, .inl (0, true))) => (-431110441021 / 500000000000)
  | .inr (.inl (true, .inl (1, false))) => (-431110441021 / 500000000000)
  | .inr (.inl (true, .inl (1, true))) => (-875478154769 / 1000000000000)
  | .inr (.inl (true, .inl (2, false))) => (-942862450997 / 1000000000000)
  | .inr (.inl (true, .inl (2, true))) => (-944548759021 / 1000000000000)
  | .inr (.inl (true, .inl (3, false))) => (-944548759021 / 1000000000000)
  | .inr (.inl (true, .inl (3, true))) => (-972698154769 / 1000000000000)
  | .inr (.inl (true, .inl (4, false))) => (-972698154769 / 1000000000000)
  | .inr (.inl (true, .inl (4, true))) => (-972698154769 / 1000000000000)
  | .inr (.inl (true, .inl (5, false))) => (-31810357499 / 31250000000)
  | .inr (.inl (true, .inl (5, true))) => (-1018008316931 / 1000000000000)
  | .inr (.inl (true, .inl (6, false))) => (-1018008316931 / 1000000000000)
  | .inr (.inl (true, .inl (6, true))) => (-63649543859 / 62500000000)
  | .inr (.inl (true, .inl (7, false))) => (-63649543859 / 62500000000)
  | .inr (.inl (true, .inl (7, true))) => (-1018777086557 / 1000000000000)
  | .inr (.inl (true, .inl (8, false))) => (-1018777086557 / 1000000000000)
  | .inr (.inl (true, .inl (8, true))) => (-1019161471371 / 1000000000000)
  | .inr (.inl (true, .inl (9, false))) => (-1019161471371 / 1000000000000)
  | .inr (.inl (true, .inl (9, true))) => (-127443232023 / 125000000000)
  | .inr (.inl (true, .inl (10, false))) => (-127443232023 / 125000000000)
  | .inr (.inl (true, .inl (10, true))) => (-1019930240997 / 1000000000000)
  | .inr (.inl (true, .inl (11, false))) => (-1019930240997 / 1000000000000)
  | .inr (.inl (true, .inl (11, true))) => (-1020314625811 / 1000000000000)
  | .inr (.inl (true, .inl (12, false))) => (-1020314625811 / 1000000000000)
  | .inr (.inl (true, .inl (12, true))) => (-15948422041 / 15625000000)
  | .inr (.inl (true, .inl (13, false))) => (-15948422041 / 15625000000)
  | .inr (.inl (true, .inr (0, false))) => (498154769 / 1000000000000)
  | .inr (.inl (true, .inr (1, false))) => (498154769 / 1000000000000)
  | .inr (.inl (true, .inr (2, false))) => (498154769 / 1000000000000)
  | .inr (.inl (true, .inr (3, false))) => (498154769 / 1000000000000)
  | .inr (.inl (true, .inr (4, false))) => (-29239345231 / 1000000000000)
  | .inr (.inl (true, .inr (4, true))) => (1734116383 / 100000000000)
  | .inr (.inl (true, .inr (5, false))) => (-29239345231 / 1000000000000)
  | .inr (.inl (true, .inr (5, true))) => (1734116383 / 100000000000)
  | .inr (.inl (true, .inr (6, false))) => (-29239345231 / 1000000000000)
  | .inr (.inl (true, .inr (6, true))) => (1734116383 / 100000000000)
  | .inr (.inl (true, .inr (7, false))) => (-19123345231 / 1000000000000)
  | .inr (.inl (true, .inr (7, true))) => (1734116383 / 100000000000)
  | .inr (.inl (true, .inr (8, false))) => (-19123345231 / 1000000000000)
  | .inr (.inl (true, .inr (8, true))) => (1734116383 / 100000000000)
  | .inr (.inl (true, .inr (9, false))) => (-19123345231 / 1000000000000)
  | .inr (.inl (true, .inr (9, true))) => (1734116383 / 100000000000)
  | .inr (.inl (true, .inr (10, false))) => (-19123345231 / 1000000000000)
  | .inr (.inl (true, .inr (10, true))) => (1734116383 / 100000000000)
  | .inr (.inl (true, .inr (11, false))) => (-19123345231 / 1000000000000)
  | .inr (.inl (true, .inr (11, true))) => (1734116383 / 100000000000)
  | _ => 0

def certificate : UpperCertificate Row ℚ where
  multiplier := multipliers
  rowCap i := ((data.linearProblem.rows i).support (multipliers i)).getD 0
  residualBound := (26437 / 31328500000000000)

def bound : ℚ := (14698831095630812431 / 563205871000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : data.verifyTransportUpper certificate bound = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem payoff_pieces : ∀ h, (payout h).verifyPieces firstGrid.cell lastGrid.cell = true := by
  decide +kernel

theorem witness_gap :
    0 ≤ bound - (DufetelleMath.Examples.ArchivedSPXPrimal.August1545.Fixings03Memory.pairLeft.price DufetelleMath.Examples.ArchivedSPXPrimal.August1545.Fixings03Memory.contract - DufetelleMath.Examples.ArchivedSPXPrimal.August1545.Fixings03Memory.pairRight.price DufetelleMath.Examples.ArchivedSPXPrimal.August1545.Fixings03Memory.contract) ∧ bound - (DufetelleMath.Examples.ArchivedSPXPrimal.August1545.Fixings03Memory.pairLeft.price DufetelleMath.Examples.ArchivedSPXPrimal.August1545.Fixings03Memory.contract - DufetelleMath.Examples.ArchivedSPXPrimal.August1545.Fixings03Memory.pairRight.price DufetelleMath.Examples.ArchivedSPXPrimal.August1545.Fixings03Memory.contract) ≤ (1 / 100000 : ℚ) := by
  rw [DufetelleMath.Examples.ArchivedSPXPrimal.August1545.Fixings03Memory.price_gap]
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
  | .inl ((), .inl false) => (256737 / 250000)
  | .inl ((), .inr (.inl (⟨6, _⟩, true))) => (68146969163 / 200000000000)
  | .inl ((), .inr (.inr (.inl ⟨5, _⟩))) => (-43990132509 / 25000000000)
  | .inl ((), .inr (.inr (.inl ⟨6, _⟩))) => (68146969163 / 200000000000)
  | .inl ((), .inr (.inr (.inr ⟨0, _⟩))) => (26379 / 2000)
  | .inl ((), .inr (.inr (.inr ⟨1, _⟩))) => (-4966046590909 / 250000000000)
  | .inl ((), .inr (.inr (.inr ⟨2, _⟩))) => (2837740909091 / 500000000000)
  | .inl ((), .inr (.inr (.inr ⟨6, _⟩))) => (283774090909 / 200000000000)
  | .inr (.inl ((), .inl (0, false))) => (182990659091 / 500000000000)
  | .inr (.inl ((), .inl (2, false))) => (85663759091 / 500000000000)
  | .inr (.inl ((), .inl (2, true))) => (158636590909 / 1000000000000)
  | .inr (.inl ((), .inl (3, false))) => (158636590909 / 1000000000000)
  | .inr (.inl ((), .inl (3, true))) => (126909272727 / 1000000000000)
  | .inr (.inl ((), .inl (4, false))) => (126909272727 / 1000000000000)
  | .inr (.inl ((), .inl (4, true))) => (19036390909 / 200000000000)
  | .inr (.inl ((), .inl (5, false))) => (19036390909 / 200000000000)
  | .inr (.inl ((), .inl (5, true))) => (15863659091 / 250000000000)
  | .inr (.inl ((), .inl (6, false))) => (15863659091 / 250000000000)
  | .inr (.inl ((), .inl (6, true))) => (15863659091 / 500000000000)
  | .inr (.inl ((), .inl (7, false))) => (15863659091 / 500000000000)
  | .inr (.inl ((), .inr (0, false))) => (-182990659091 / 500000000000)
  | .inr (.inl ((), .inr (0, true))) => (283774090909 / 200000000000)
  | .inr (.inl ((), .inr (1, false))) => (-182990659091 / 500000000000)
  | .inr (.inl ((), .inr (1, true))) => (283774090909 / 200000000000)
  | .inr (.inl ((), .inr (2, false))) => (-182990659091 / 500000000000)
  | .inr (.inl ((), .inr (2, true))) => (283774090909 / 200000000000)
  | .inr (.inl ((), .inr (3, false))) => (-182990659091 / 500000000000)
  | .inr (.inl ((), .inr (3, true))) => (283774090909 / 200000000000)
  | .inr (.inl ((), .inr (4, false))) => (-182990659091 / 500000000000)
  | .inr (.inl ((), .inr (4, true))) => (283774090909 / 200000000000)
  | .inr (.inl ((), .inr (5, false))) => (-182990659091 / 500000000000)
  | .inr (.inl ((), .inr (5, true))) => (283774090909 / 200000000000)
  | .inr (.inl ((), .inr (6, false))) => (256737 / 250000)
  | .inr (.inl ((), .inr (7, false))) => (256737 / 250000)
  | .inr (.inl ((), .inr (8, false))) => (256737 / 250000)
  | .inr (.inl ((), .inr (9, false))) => (256737 / 250000)
  | .inr (.inl ((), .inr (10, false))) => (256737 / 250000)
  | .inr (.inl ((), .inr (11, false))) => (256737 / 250000)
  | _ => 0

def certificate : UpperCertificate Row ℚ where
  multiplier := multipliers
  rowCap i := ((data.linearProblem.rows i).support (multipliers i)).getD 0
  residualBound := (2597 / 2442500000000000)

def bound : ℚ := (7680184419614643353 / 7465806562500000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : data.verifyTransportUpper certificate bound = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem payoff_pieces : ∀ h, (payout h).verifyPieces firstGrid.cell lastGrid.cell = true := by
  decide +kernel

theorem witness_gap :
    0 ≤ bound - (DufetelleMath.Examples.ArchivedSPXPrimal.August1545.Fixings12Autocall.highLaw.price DufetelleMath.Examples.ArchivedSPXPrimal.August1545.Fixings12Autocall.contract) ∧ bound - (DufetelleMath.Examples.ArchivedSPXPrimal.August1545.Fixings12Autocall.highLaw.price DufetelleMath.Examples.ArchivedSPXPrimal.August1545.Fixings12Autocall.contract) ≤ (1 / 100000 : ℚ) := by
  rw [DufetelleMath.Examples.ArchivedSPXPrimal.August1545.Fixings12Autocall.high_price]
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
  | .inl ((), .inl false) => (-256737 / 250000)
  | .inl ((), .inr (.inl (⟨5, _⟩, false))) => (1551203524229 / 1000000000000)
  | .inl ((), .inr (.inr (.inl ⟨4, _⟩))) => (1551203524229 / 1000000000000)
  | .inl ((), .inr (.inr (.inl ⟨5, _⟩))) => (-1551203524229 / 1000000000000)
  | .inl ((), .inr (.inr (.inr ⟨1, _⟩))) => (-1628703409091 / 250000000000)
  | .inl ((), .inr (.inr (.inr ⟨2, _⟩))) => (3757009090909 / 500000000000)
  | .inr (.inl ((), .inl (0, false))) => (265437 / 250000)
  | .inr (.inl ((), .inl (0, true))) => (190363909091 / 1000000000000)
  | .inr (.inl ((), .inl (1, false))) => (190363909091 / 1000000000000)
  | .inr (.inl ((), .inl (1, true))) => (88479 / 500000)
  | .inr (.inl ((), .inr (0, false))) => (-265437 / 250000)
  | .inr (.inl ((), .inr (1, false))) => (-265437 / 250000)
  | .inr (.inl ((), .inr (2, false))) => (-265437 / 250000)
  | .inr (.inl ((), .inr (3, false))) => (-265437 / 250000)
  | .inr (.inl ((), .inr (4, false))) => (-265437 / 250000)
  | .inr (.inl ((), .inr (5, false))) => (-265437 / 250000)
  | .inr (.inl ((), .inr (6, false))) => (-256737 / 250000)
  | .inr (.inl ((), .inr (7, false))) => (-256737 / 250000)
  | .inr (.inl ((), .inr (8, false))) => (-256737 / 250000)
  | .inr (.inl ((), .inr (9, false))) => (-256737 / 250000)
  | .inr (.inl ((), .inr (10, false))) => (-256737 / 250000)
  | .inr (.inl ((), .inr (11, false))) => (-256737 / 250000)
  | _ => 0

def certificate : UpperCertificate Row ℚ where
  multiplier := multipliers
  rowCap i := ((data.linearProblem.rows i).support (multipliers i)).getD 0
  residualBound := (36047 / 73275000000000000)

def bound : ℚ := (-5413132163743648279457 / 5375380725000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : data.verifyTransportUpper certificate bound = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem payoff_pieces : ∀ h, (payout h).verifyPieces firstGrid.cell lastGrid.cell = true := by
  decide +kernel

theorem witness_gap :
    0 ≤ bound - (-DufetelleMath.Examples.ArchivedSPXPrimal.August1545.Fixings12Autocall.lowLaw.price DufetelleMath.Examples.ArchivedSPXPrimal.August1545.Fixings12Autocall.contract) ∧ bound - (-DufetelleMath.Examples.ArchivedSPXPrimal.August1545.Fixings12Autocall.lowLaw.price DufetelleMath.Examples.ArchivedSPXPrimal.August1545.Fixings12Autocall.contract) ≤ (1 / 100000 : ℚ) := by
  rw [DufetelleMath.Examples.ArchivedSPXPrimal.August1545.Fixings12Autocall.low_price]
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
  | .inl ((), .inr (.inr (.inl ⟨5, _⟩))) => (-870769368847 / 500000000000)
  | .inl ((), .inr (.inr (.inr ⟨5, _⟩))) => (1490609183547 / 1000000000000)
  | .inl ((), .inr (.inr (.inr ⟨6, _⟩))) => (250929554147 / 1000000000000)
  | .inr (.inl (false, .inl (0, false))) => (842140374137 / 500000000000)
  | .inr (.inl (false, .inl (0, true))) => (207381517419 / 200000000000)
  | .inr (.inl (false, .inl (1, false))) => (207381517419 / 200000000000)
  | .inr (.inl (false, .inl (1, true))) => (256737 / 250000)
  | .inr (.inl (false, .inl (2, false))) => (601953 / 500000)
  | .inr (.inl (false, .inl (2, true))) => (1188329002543 / 1000000000000)
  | .inr (.inl (false, .inl (3, false))) => (1188329002543 / 1000000000000)
  | .inr (.inl (false, .inl (3, true))) => (1149386508899 / 1000000000000)
  | .inr (.inl (false, .inl (4, false))) => (1149386508899 / 1000000000000)
  | .inr (.inl (false, .inl (4, true))) => (138805501907 / 125000000000)
  | .inr (.inl (false, .inl (5, false))) => (138805501907 / 125000000000)
  | .inr (.inl (false, .inl (5, true))) => (1071501521613 / 1000000000000)
  | .inr (.inl (false, .inl (6, false))) => (1071501521613 / 1000000000000)
  | .inr (.inl (false, .inl (6, true))) => (103255902797 / 100000000000)
  | .inr (.inl (false, .inl (7, false))) => (103255902797 / 100000000000)
  | .inr (.inl (false, .inl (7, true))) => (256737 / 250000)
  | .inr (.inl (false, .inl (8, false))) => (256737 / 250000)
  | .inr (.inl (false, .inl (8, true))) => (256737 / 250000)
  | .inr (.inl (false, .inl (9, false))) => (256737 / 250000)
  | .inr (.inl (false, .inl (9, true))) => (256737 / 250000)
  | .inr (.inl (false, .inl (10, false))) => (256737 / 250000)
  | .inr (.inl (false, .inl (10, true))) => (256737 / 250000)
  | .inr (.inl (false, .inl (11, false))) => (256737 / 250000)
  | .inr (.inl (false, .inl (11, true))) => (256737 / 250000)
  | .inr (.inl (false, .inl (12, false))) => (256737 / 250000)
  | .inr (.inl (false, .inr (0, false))) => (-842140374137 / 500000000000)
  | .inr (.inl (false, .inr (0, true))) => (870769368847 / 500000000000)
  | .inr (.inl (false, .inr (1, false))) => (-842140374137 / 500000000000)
  | .inr (.inl (false, .inr (1, true))) => (870769368847 / 500000000000)
  | .inr (.inl (false, .inr (2, false))) => (-842140374137 / 500000000000)
  | .inr (.inl (false, .inr (2, true))) => (870769368847 / 500000000000)
  | .inr (.inl (false, .inr (3, false))) => (-842140374137 / 500000000000)
  | .inr (.inl (false, .inr (3, true))) => (870769368847 / 500000000000)
  | .inr (.inl (false, .inr (4, false))) => (-842140374137 / 500000000000)
  | .inr (.inl (false, .inr (4, true))) => (870769368847 / 500000000000)
  | .inr (.inl (false, .inr (5, false))) => (-842140374137 / 500000000000)
  | .inr (.inl (false, .inr (5, true))) => (870769368847 / 500000000000)
  | .inr (.inl (true, .inl (0, false))) => (87 / 2500)
  | .inr (.inl (true, .inl (0, true))) => (-836584090909 / 1000000000000)
  | .inr (.inl (true, .inl (1, false))) => (-836584090909 / 1000000000000)
  | .inr (.inl (true, .inl (1, true))) => (-84999 / 100000)
  | .inr (.inl (true, .inl (2, false))) => (-256737 / 250000)
  | .inr (.inl (true, .inl (2, true))) => (-256737 / 250000)
  | .inr (.inl (true, .inl (3, false))) => (-256737 / 250000)
  | .inr (.inl (true, .inl (3, true))) => (-256737 / 250000)
  | .inr (.inl (true, .inl (4, false))) => (-256737 / 250000)
  | .inr (.inl (true, .inl (4, true))) => (-256737 / 250000)
  | .inr (.inl (true, .inl (5, false))) => (-256737 / 250000)
  | .inr (.inl (true, .inl (5, true))) => (-256737 / 250000)
  | .inr (.inl (true, .inl (6, false))) => (-256737 / 250000)
  | .inr (.inl (true, .inl (6, true))) => (-256737 / 250000)
  | .inr (.inl (true, .inl (7, false))) => (-256737 / 250000)
  | .inr (.inl (true, .inl (7, true))) => (-256737 / 250000)
  | .inr (.inl (true, .inl (8, false))) => (-256737 / 250000)
  | .inr (.inl (true, .inl (8, true))) => (-256737 / 250000)
  | .inr (.inl (true, .inl (9, false))) => (-256737 / 250000)
  | .inr (.inl (true, .inl (9, true))) => (-256737 / 250000)
  | .inr (.inl (true, .inl (10, false))) => (-256737 / 250000)
  | .inr (.inl (true, .inl (10, true))) => (-256737 / 250000)
  | .inr (.inl (true, .inl (11, false))) => (-256737 / 250000)
  | .inr (.inl (true, .inl (11, true))) => (-256737 / 250000)
  | .inr (.inl (true, .inl (12, false))) => (-256737 / 250000)
  | .inr (.inl (true, .inr (0, false))) => (-87 / 2500)
  | .inr (.inl (true, .inr (1, false))) => (-87 / 2500)
  | .inr (.inl (true, .inr (2, false))) => (-87 / 2500)
  | .inr (.inl (true, .inr (3, false))) => (-87 / 2500)
  | .inr (.inl (true, .inr (4, false))) => (-87 / 2500)
  | .inr (.inl (true, .inr (5, false))) => (-87 / 2500)
  | _ => 0

def certificate : UpperCertificate Row ℚ where
  multiplier := multipliers
  rowCap i := ((data.linearProblem.rows i).support (multipliers i)).getD 0
  residualBound := (63781 / 146550000000000000)

def bound : ℚ := (11900183986859442809 / 1343845181250000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : data.verifyTransportUpper certificate bound = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem payoff_pieces : ∀ h, (payout h).verifyPieces firstGrid.cell lastGrid.cell = true := by
  decide +kernel

theorem witness_gap :
    0 ≤ bound - (DufetelleMath.Examples.ArchivedSPXPrimal.August1545.Fixings12Autocall.pairLeft.price DufetelleMath.Examples.ArchivedSPXPrimal.August1545.Fixings12Autocall.contract - DufetelleMath.Examples.ArchivedSPXPrimal.August1545.Fixings12Autocall.pairRight.price DufetelleMath.Examples.ArchivedSPXPrimal.August1545.Fixings12Autocall.contract) ∧ bound - (DufetelleMath.Examples.ArchivedSPXPrimal.August1545.Fixings12Autocall.pairLeft.price DufetelleMath.Examples.ArchivedSPXPrimal.August1545.Fixings12Autocall.contract - DufetelleMath.Examples.ArchivedSPXPrimal.August1545.Fixings12Autocall.pairRight.price DufetelleMath.Examples.ArchivedSPXPrimal.August1545.Fixings12Autocall.contract) ≤ (1 / 100000 : ℚ) := by
  rw [DufetelleMath.Examples.ArchivedSPXPrimal.August1545.Fixings12Autocall.price_gap]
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
  | .inl ((), .inl false) => (2034147 / 2000000)
  | .inl ((), .inr (.inl (⟨4, _⟩, false))) => (283451793361 / 500000000000)
  | .inl ((), .inr (.inl (⟨5, _⟩, true))) => (3543147417 / 31250000000)
  | .inl ((), .inr (.inl (⟨7, _⟩, true))) => (67800489499 / 250000000000)
  | .inl ((), .inr (.inr (.inl ⟨3, _⟩))) => (-340142152033 / 500000000000)
  | .inl ((), .inr (.inr (.inl ⟨4, _⟩))) => (3543147417 / 31250000000)
  | .inl ((), .inr (.inr (.inl ⟨5, _⟩))) => (-1267007053869 / 1000000000000)
  | .inl ((), .inr (.inr (.inl ⟨6, _⟩))) => (67800489499 / 250000000000)
  | .inl ((), .inr (.inr (.inr ⟨0, _⟩))) => (2931 / 400)
  | .inl ((), .inr (.inr (.inr ⟨1, _⟩))) => (-5431860671113 / 500000000000)
  | .inl ((), .inr (.inr (.inr ⟨2, _⟩))) => (605288815001 / 125000000000)
  | .inl ((), .inr (.inr (.inr ⟨3, _⟩))) => (-215783027303 / 100000000000)
  | .inl ((), .inr (.inr (.inr ⟨4, _⟩))) => (83888027303 / 200000000000)
  | .inl ((), .inr (.inr (.inr ⟨6, _⟩))) => (995805095873 / 1000000000000)
  | .inr (.inl ((), .inl (0, false))) => (98283888419 / 200000000000)
  | .inr (.inl ((), .inl (1, true))) => (90749700891 / 1000000000000)
  | .inr (.inl ((), .inl (2, false))) => (90749700891 / 1000000000000)
  | .inr (.inl ((), .inl (2, true))) => (30249900297 / 200000000000)
  | .inr (.inl ((), .inl (3, false))) => (30249900297 / 200000000000)
  | .inr (.inl ((), .inl (3, true))) => (59575667327 / 1000000000000)
  | .inr (.inl ((), .inl (4, false))) => (59575667327 / 1000000000000)
  | .inr (.inl ((), .inl (4, true))) => (72859604157 / 1000000000000)
  | .inr (.inl ((), .inl (5, false))) => (72859604157 / 1000000000000)
  | .inr (.inl ((), .inl (5, true))) => (15236117673 / 200000000000)
  | .inr (.inl ((), .inl (6, false))) => (15236117673 / 200000000000)
  | .inr (.inl ((), .inl (6, true))) => (44534333663 / 1000000000000)
  | .inr (.inl ((), .inl (7, false))) => (44534333663 / 1000000000000)
  | .inr (.inl ((), .inl (7, true))) => (1391697927 / 62500000000)
  | .inr (.inl ((), .inl (8, false))) => (1391697927 / 62500000000)
  | .inr (.inl ((), .inr (0, false))) => (-98283888419 / 200000000000)
  | .inr (.inl ((), .inr (0, true))) => (312541736519 / 200000000000)
  | .inr (.inl ((), .inr (1, false))) => (-98283888419 / 200000000000)
  | .inr (.inl ((), .inr (1, true))) => (312541736519 / 200000000000)
  | .inr (.inl ((), .inr (2, false))) => (-98283888419 / 200000000000)
  | .inr (.inl ((), .inr (2, true))) => (312541736519 / 200000000000)
  | .inr (.inl ((), .inr (3, false))) => (-98283888419 / 200000000000)
  | .inr (.inl ((), .inr (3, true))) => (312541736519 / 200000000000)
  | .inr (.inl ((), .inr (4, false))) => (314015567 / 7812500000)
  | .inr (.inl ((), .inr (4, true))) => (995805095873 / 1000000000000)
  | .inr (.inl ((), .inr (5, false))) => (314015567 / 7812500000)
  | .inr (.inl ((), .inr (5, true))) => (995805095873 / 1000000000000)
  | .inr (.inl ((), .inr (6, false))) => (314015567 / 7812500000)
  | .inr (.inl ((), .inr (6, true))) => (995805095873 / 1000000000000)
  | .inr (.inl ((), .inr (7, false))) => (2034147 / 2000000)
  | .inr (.inl ((), .inr (8, false))) => (2034147 / 2000000)
  | .inr (.inl ((), .inr (9, false))) => (2034147 / 2000000)
  | .inr (.inl ((), .inr (10, false))) => (2034147 / 2000000)
  | .inr (.inl ((), .inr (11, false))) => (2034147 / 2000000)
  | .inr (.inl ((), .inr (12, false))) => (2034147 / 2000000)
  | _ => 0

def certificate : UpperCertificate Row ℚ where
  multiplier := multipliers
  rowCap i := ((data.linearProblem.rows i).support (multipliers i)).getD 0
  residualBound := (15673 / 18318750000000000)

def bound : ℚ := (286446219673404230617 / 282914775000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : data.verifyTransportUpper certificate bound = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem payoff_pieces : ∀ h, (payout h).verifyPieces firstGrid.cell lastGrid.cell = true := by
  decide +kernel

theorem witness_gap :
    0 ≤ bound - (DufetelleMath.Examples.ArchivedSPXPrimal.August1545.Fixings12Memory.highLaw.price DufetelleMath.Examples.ArchivedSPXPrimal.August1545.Fixings12Memory.contract) ∧ bound - (DufetelleMath.Examples.ArchivedSPXPrimal.August1545.Fixings12Memory.highLaw.price DufetelleMath.Examples.ArchivedSPXPrimal.August1545.Fixings12Memory.contract) ≤ (1 / 100000 : ℚ) := by
  rw [DufetelleMath.Examples.ArchivedSPXPrimal.August1545.Fixings12Memory.high_price]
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
  | .inl ((), .inl false) => (-2034147 / 2000000)
  | .inl ((), .inr (.inl (⟨5, _⟩, true))) => (660231 / 500000)
  | .inl ((), .inr (.inl (⟨6, _⟩, false))) => (70046534141 / 62500000000)
  | .inl ((), .inr (.inr (.inl ⟨3, _⟩))) => (-660231 / 500000)
  | .inl ((), .inr (.inr (.inl ⟨4, _⟩))) => (152575409141 / 62500000000)
  | .inl ((), .inr (.inr (.inl ⟨5, _⟩))) => (-70046534141 / 62500000000)
  | .inl ((), .inr (.inr (.inr ⟨1, _⟩))) => (-749403409091 / 250000000000)
  | .inl ((), .inr (.inr (.inr ⟨2, _⟩))) => (1998409090909 / 500000000000)
  | .inl ((), .inr (.inr (.inr ⟨3, _⟩))) => (-26379 / 20000)
  | .inl ((), .inr (.inr (.inr ⟨4, _⟩))) => (26379 / 20000)
  | .inr (.inl ((), .inl (0, false))) => (1012593 / 1000000)
  | .inr (.inl ((), .inl (0, true))) => (141208909091 / 1000000000000)
  | .inr (.inl ((), .inl (1, false))) => (141208909091 / 1000000000000)
  | .inr (.inl ((), .inl (1, true))) => (127803 / 1000000)
  | .inr (.inl ((), .inl (2, false))) => (29493 / 1000000)
  | .inr (.inl ((), .inl (2, true))) => (29493 / 1000000)
  | .inr (.inl ((), .inl (3, false))) => (29493 / 1000000)
  | .inr (.inl ((), .inl (3, true))) => (29493 / 1000000)
  | .inr (.inl ((), .inl (4, false))) => (29493 / 1000000)
  | .inr (.inl ((), .inl (4, true))) => (29493 / 1000000)
  | .inr (.inl ((), .inl (5, true))) => (29493 / 1000000)
  | .inr (.inl ((), .inl (6, false))) => (29493 / 1000000)
  | .inr (.inl ((), .inr (0, false))) => (-1012593 / 1000000)
  | .inr (.inl ((), .inr (1, false))) => (-1012593 / 1000000)
  | .inr (.inl ((), .inr (2, false))) => (-1012593 / 1000000)
  | .inr (.inl ((), .inr (3, false))) => (-1012593 / 1000000)
  | .inr (.inl ((), .inr (4, false))) => (-1012593 / 1000000)
  | .inr (.inl ((), .inr (5, false))) => (-2084433 / 2000000)
  | .inr (.inl ((), .inr (6, false))) => (-2084433 / 2000000)
  | .inr (.inl ((), .inr (7, false))) => (-2034147 / 2000000)
  | .inr (.inl ((), .inr (8, false))) => (-2034147 / 2000000)
  | .inr (.inl ((), .inr (9, false))) => (-2034147 / 2000000)
  | .inr (.inl ((), .inr (10, false))) => (-2034147 / 2000000)
  | .inr (.inl ((), .inr (11, false))) => (-2034147 / 2000000)
  | .inr (.inl ((), .inr (12, false))) => (-2034147 / 2000000)
  | _ => 0

def certificate : UpperCertificate Row ℚ where
  multiplier := multipliers
  rowCap i := ((data.linearProblem.rows i).support (multipliers i)).getD 0
  residualBound := (36047 / 73275000000000000)

def bound : ℚ := (-2666069437575366524791 / 2687690362500000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : data.verifyTransportUpper certificate bound = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem payoff_pieces : ∀ h, (payout h).verifyPieces firstGrid.cell lastGrid.cell = true := by
  decide +kernel

theorem witness_gap :
    0 ≤ bound - (-DufetelleMath.Examples.ArchivedSPXPrimal.August1545.Fixings12Memory.lowLaw.price DufetelleMath.Examples.ArchivedSPXPrimal.August1545.Fixings12Memory.contract) ∧ bound - (-DufetelleMath.Examples.ArchivedSPXPrimal.August1545.Fixings12Memory.lowLaw.price DufetelleMath.Examples.ArchivedSPXPrimal.August1545.Fixings12Memory.contract) ≤ (1 / 100000 : ℚ) := by
  rw [DufetelleMath.Examples.ArchivedSPXPrimal.August1545.Fixings12Memory.low_price]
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
  | .inl ((), .inl false) => (11985471 / 200000000000)
  | .inl ((), .inr (.inl (⟨4, _⟩, false))) => (565089453369 / 1000000000000)
  | .inl ((), .inr (.inl (⟨5, _⟩, true))) => (56508945337 / 500000000000)
  | .inl ((), .inr (.inr (.inl ⟨3, _⟩))) => (-339053672021 / 500000000000)
  | .inl ((), .inr (.inr (.inl ⟨4, _⟩))) => (56508945337 / 500000000000)
  | .inl ((), .inr (.inr (.inl ⟨5, _⟩))) => (-1102465852109 / 1000000000000)
  | .inl ((), .inr (.inr (.inl ⟨10, _⟩))) => (-16702151331 / 1000000000000)
  | .inl ((), .inr (.inr (.inr ⟨0, _⟩))) => (776833953 / 10000000000)
  | .inl ((), .inr (.inr (.inr ⟨2, _⟩))) => (504108209399 / 1000000000000)
  | .inl ((), .inr (.inr (.inr ⟨3, _⟩))) => (-718192507237 / 1000000000000)
  | .inl ((), .inr (.inr (.inr ⟨4, _⟩))) => (350745177953 / 500000000000)
  | .inl ((), .inr (.inr (.inr ⟨5, _⟩))) => (188723418909 / 200000000000)
  | .inl ((), .inr (.inr (.inr ⟨6, _⟩))) => (39712189391 / 250000000000)
  | .inl ((), .inr (.inr (.inr ⟨10, _⟩))) => (16702151331 / 1000000000000)
  | .inr (.inl (false, .inl (0, false))) => (1622641750919 / 1000000000000)
  | .inr (.inl (false, .inl (0, true))) => (205044464507 / 200000000000)
  | .inr (.inl (false, .inl (1, false))) => (205044464507 / 200000000000)
  | .inr (.inl (false, .inl (1, true))) => (2034147 / 2000000)
  | .inr (.inl (false, .inl (2, false))) => (557170627203 / 500000000000)
  | .inr (.inl (false, .inl (2, true))) => (549638301463 / 500000000000)
  | .inr (.inl (false, .inl (3, false))) => (549638301463 / 500000000000)
  | .inr (.inl (false, .inl (3, true))) => (1065089126207 / 1000000000000)
  | .inr (.inl (false, .inl (4, false))) => (1065089126207 / 1000000000000)
  | .inr (.inl (false, .inl (4, true))) => (209073472491 / 200000000000)
  | .inr (.inl (false, .inl (5, false))) => (545235835633 / 500000000000)
  | .inr (.inl (false, .inl (5, true))) => (541469672763 / 500000000000)
  | .inr (.inl (false, .inl (6, false))) => (541469672763 / 500000000000)
  | .inr (.inl (false, .inl (6, true))) => (522638858413 / 500000000000)
  | .inr (.inl (false, .inl (7, false))) => (522638858413 / 500000000000)
  | .inr (.inl (false, .inl (7, true))) => (127578189017 / 125000000000)
  | .inr (.inl (false, .inl (8, false))) => (127578189017 / 125000000000)
  | .inr (.inl (false, .inl (8, true))) => (2034147 / 2000000)
  | .inr (.inl (false, .inl (9, false))) => (2034147 / 2000000)
  | .inr (.inl (false, .inl (9, true))) => (2034147 / 2000000)
  | .inr (.inl (false, .inl (10, false))) => (2034147 / 2000000)
  | .inr (.inl (false, .inl (10, true))) => (2034147 / 2000000)
  | .inr (.inl (false, .inl (11, false))) => (2034147 / 2000000)
  | .inr (.inl (false, .inl (11, true))) => (2034147 / 2000000)
  | .inr (.inl (false, .inl (12, false))) => (2034147 / 2000000)
  | .inr (.inl (false, .inl (12, true))) => (2034147 / 2000000)
  | .inr (.inl (false, .inl (13, false))) => (2034147 / 2000000)
  | .inr (.inl (false, .inr (0, false))) => (-1622641750919 / 1000000000000)
  | .inr (.inl (false, .inr (0, true))) => (210532182101 / 125000000000)
  | .inr (.inl (false, .inr (1, false))) => (-1622641750919 / 1000000000000)
  | .inr (.inl (false, .inr (1, true))) => (210532182101 / 125000000000)
  | .inr (.inl (false, .inr (2, false))) => (-1622641750919 / 1000000000000)
  | .inr (.inl (false, .inr (2, true))) => (210532182101 / 125000000000)
  | .inr (.inl (false, .inr (3, false))) => (-1622641750919 / 1000000000000)
  | .inr (.inl (false, .inr (3, true))) => (210532182101 / 125000000000)
  | .inr (.inl (false, .inr (4, false))) => (-265776504627 / 250000000000)
  | .inr (.inl (false, .inr (4, true))) => (1102465852109 / 1000000000000)
  | .inr (.inl (false, .inr (5, false))) => (-265776504627 / 250000000000)
  | .inr (.inl (false, .inr (5, true))) => (1102465852109 / 1000000000000)
  | .inr (.inl (false, .inr (6, false))) => (-265776504627 / 250000000000)
  | .inr (.inl (false, .inr (6, true))) => (1102465852109 / 1000000000000)
  | .inr (.inl (false, .inr (12, false))) => (11985471 / 200000000000)
  | .inr (.inl (true, .inl (0, false))) => (21593497 / 1562500000)
  | .inr (.inl (true, .inl (0, true))) => (-857564252829 / 1000000000000)
  | .inr (.inl (true, .inl (1, false))) => (-857564252829 / 1000000000000)
  | .inr (.inl (true, .inl (1, true))) => (-680445439 / 781250000)
  | .inr (.inl (true, .inl (2, false))) => (-38729516653 / 40000000000)
  | .inr (.inl (true, .inl (2, true))) => (-967543085929 / 1000000000000)
  | .inr (.inl (true, .inl (3, false))) => (-967543085929 / 1000000000000)
  | .inr (.inl (true, .inl (3, true))) => (-1514500253 / 1562500000)
  | .inr (.inl (true, .inl (4, false))) => (-1514500253 / 1562500000)
  | .inr (.inl (true, .inl (4, true))) => (-1514500253 / 1562500000)
  | .inr (.inl (true, .inl (5, false))) => (-1014384470731 / 1000000000000)
  | .inr (.inl (true, .inl (5, true))) => (-1014459165989 / 1000000000000)
  | .inr (.inl (true, .inl (6, false))) => (-1011782585929 / 1000000000000)
  | .inr (.inl (true, .inl (6, true))) => (-253708160569 / 250000000000)
  | .inr (.inl (true, .inl (7, false))) => (-253708160569 / 250000000000)
  | .inr (.inl (true, .inl (7, true))) => (-1015206118563 / 1000000000000)
  | .inr (.inl (true, .inl (8, false))) => (-1015206118563 / 1000000000000)
  | .inr (.inl (true, .inl (8, true))) => (-1015579594851 / 1000000000000)
  | .inr (.inl (true, .inl (9, false))) => (-1015579594851 / 1000000000000)
  | .inr (.inl (true, .inl (9, true))) => (-507976535569 / 500000000000)
  | .inr (.inl (true, .inl (10, false))) => (-507976535569 / 500000000000)
  | .inr (.inl (true, .inl (10, true))) => (-40653061897 / 40000000000)
  | .inr (.inl (true, .inl (11, false))) => (-40653061897 / 40000000000)
  | .inr (.inl (true, .inl (11, true))) => (-1016700023713 / 1000000000000)
  | .inr (.inl (true, .inl (12, false))) => (-1016700023713 / 1000000000000)
  | .inr (.inl (true, .inl (12, true))) => (-2034147 / 2000000)
  | .inr (.inl (true, .inl (13, false))) => (-2034147 / 2000000)
  | .inr (.inl (true, .inr (0, false))) => (-21593497 / 1562500000)
  | .inr (.inl (true, .inr (1, false))) => (-21593497 / 1562500000)
  | .inr (.inl (true, .inr (2, false))) => (-21593497 / 1562500000)
  | .inr (.inl (true, .inr (3, false))) => (-21593497 / 1562500000)
  | .inr (.inl (true, .inr (4, false))) => (-271520863 / 6250000000)
  | .inr (.inl (true, .inr (4, true))) => (16702151331 / 1000000000000)
  | .inr (.inl (true, .inr (5, false))) => (-271520863 / 6250000000)
  | .inr (.inl (true, .inr (5, true))) => (16702151331 / 1000000000000)
  | .inr (.inl (true, .inr (6, false))) => (-271520863 / 6250000000)
  | .inr (.inl (true, .inr (6, true))) => (16702151331 / 1000000000000)
  | .inr (.inl (true, .inr (7, false))) => (-114377113 / 6250000000)
  | .inr (.inl (true, .inr (7, true))) => (16702151331 / 1000000000000)
  | .inr (.inl (true, .inr (8, false))) => (-114377113 / 6250000000)
  | .inr (.inl (true, .inr (8, true))) => (16702151331 / 1000000000000)
  | .inr (.inl (true, .inr (9, false))) => (-114377113 / 6250000000)
  | .inr (.inl (true, .inr (9, true))) => (16702151331 / 1000000000000)
  | .inr (.inl (true, .inr (10, false))) => (-114377113 / 6250000000)
  | .inr (.inl (true, .inr (10, true))) => (16702151331 / 1000000000000)
  | .inr (.inl (true, .inr (11, false))) => (-114377113 / 6250000000)
  | .inr (.inl (true, .inr (11, true))) => (16702151331 / 1000000000000)
  | _ => 0

def certificate : UpperCertificate Row ℚ where
  multiplier := multipliers
  rowCap i := ((data.linearProblem.rows i).support (multipliers i)).getD 0
  residualBound := (364597 / 293436000000000000)

def bound : ℚ := (24251459746236097 / 2654509000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : data.verifyTransportUpper certificate bound = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem payoff_pieces : ∀ h, (payout h).verifyPieces firstGrid.cell lastGrid.cell = true := by
  decide +kernel

theorem witness_gap :
    0 ≤ bound - (DufetelleMath.Examples.ArchivedSPXPrimal.August1545.Fixings12Memory.pairLeft.price DufetelleMath.Examples.ArchivedSPXPrimal.August1545.Fixings12Memory.contract - DufetelleMath.Examples.ArchivedSPXPrimal.August1545.Fixings12Memory.pairRight.price DufetelleMath.Examples.ArchivedSPXPrimal.August1545.Fixings12Memory.contract) ∧ bound - (DufetelleMath.Examples.ArchivedSPXPrimal.August1545.Fixings12Memory.pairLeft.price DufetelleMath.Examples.ArchivedSPXPrimal.August1545.Fixings12Memory.contract - DufetelleMath.Examples.ArchivedSPXPrimal.August1545.Fixings12Memory.pairRight.price DufetelleMath.Examples.ArchivedSPXPrimal.August1545.Fixings12Memory.contract) ≤ (1 / 100000 : ℚ) := by
  rw [DufetelleMath.Examples.ArchivedSPXPrimal.August1545.Fixings12Memory.price_gap]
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
  | .inl ((), .inl false) => (256737 / 250000)
  | .inl ((), .inr (.inr (.inl ⟨5, _⟩))) => (-260091 / 250000)
  | .inl ((), .inr (.inr (.inr ⟨0, _⟩))) => (2570949 / 250000)
  | .inl ((), .inr (.inr (.inr ⟨1, _⟩))) => (-247716 / 15625)
  | .inl ((), .inr (.inr (.inr ⟨2, _⟩))) => (70776 / 15625)
  | .inl ((), .inr (.inr (.inr ⟨6, _⟩))) => (122013 / 250000)
  | .inl ((), .inr (.inr (.inr ⟨7, _⟩))) => (69039 / 125000)
  | .inr (.inl ((), .inl (2, false))) => (68385289099 / 500000000000)
  | .inr (.inl ((), .inl (2, true))) => (7971642563 / 62500000000)
  | .inr (.inl ((), .inl (3, false))) => (7971642563 / 62500000000)
  | .inr (.inl ((), .inl (3, true))) => (52242769017 / 500000000000)
  | .inr (.inl ((), .inl (4, false))) => (52242769017 / 500000000000)
  | .inr (.inl ((), .inl (4, true))) => (81424795059 / 1000000000000)
  | .inr (.inl ((), .inl (5, false))) => (81424795059 / 1000000000000)
  | .inr (.inl ((), .inl (5, true))) => (14591013021 / 250000000000)
  | .inr (.inl ((), .inl (6, false))) => (14591013021 / 250000000000)
  | .inr (.inl ((), .inl (6, true))) => (35303309109 / 1000000000000)
  | .inr (.inl ((), .inl (7, false))) => (35303309109 / 1000000000000)
  | .inr (.inl ((), .inl (7, true))) => (6121283067 / 500000000000)
  | .inr (.inl ((), .inl (8, false))) => (6121283067 / 500000000000)
  | .inr (.inl ((), .inr (0, true))) => (260091 / 250000)
  | .inr (.inl ((), .inr (1, true))) => (260091 / 250000)
  | .inr (.inl ((), .inr (2, true))) => (260091 / 250000)
  | .inr (.inl ((), .inr (3, true))) => (260091 / 250000)
  | .inr (.inl ((), .inr (4, true))) => (260091 / 250000)
  | .inr (.inl ((), .inr (5, true))) => (260091 / 250000)
  | .inr (.inl ((), .inr (6, false))) => (256737 / 250000)
  | .inr (.inl ((), .inr (7, false))) => (256737 / 250000)
  | .inr (.inl ((), .inr (8, false))) => (256737 / 250000)
  | .inr (.inl ((), .inr (9, false))) => (256737 / 250000)
  | .inr (.inl ((), .inr (10, false))) => (256737 / 250000)
  | .inr (.inl ((), .inr (11, false))) => (256737 / 250000)
  | _ => 0

def certificate : UpperCertificate Row ℚ where
  multiplier := multipliers
  rowCap i := ((data.linearProblem.rows i).support (multipliers i)).getD 0
  residualBound := (96867 / 219299500000000000)

def bound : ℚ := (1237397436961196611 / 1206147250000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : data.verifyTransportUpper certificate bound = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem payoff_pieces : ∀ h, (payout h).verifyPieces firstGrid.cell lastGrid.cell = true := by
  decide +kernel

theorem witness_gap :
    0 ≤ bound - (DufetelleMath.Examples.ArchivedSPXPrimal.August1545.Fixings13Autocall.highLaw.price DufetelleMath.Examples.ArchivedSPXPrimal.August1545.Fixings13Autocall.contract) ∧ bound - (DufetelleMath.Examples.ArchivedSPXPrimal.August1545.Fixings13Autocall.highLaw.price DufetelleMath.Examples.ArchivedSPXPrimal.August1545.Fixings13Autocall.contract) ≤ (1 / 100000 : ℚ) := by
  rw [DufetelleMath.Examples.ArchivedSPXPrimal.August1545.Fixings13Autocall.high_price]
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
  | .inl ((), .inl false) => (-256737 / 250000)
  | .inl ((), .inr (.inl (⟨5, _⟩, false))) => (513234407413 / 500000000000)
  | .inl ((), .inr (.inr (.inl ⟨4, _⟩))) => (513234407413 / 500000000000)
  | .inl ((), .inr (.inr (.inl ⟨5, _⟩))) => (-513234407413 / 500000000000)
  | .inl ((), .inr (.inr (.inr ⟨1, _⟩))) => (-6499239727273 / 1000000000000)
  | .inl ((), .inr (.inr (.inr ⟨2, _⟩))) => (1874013909091 / 250000000000)
  | .inr (.inl ((), .inl (0, false))) => (131247 / 125000)
  | .inr (.inl ((), .inl (0, true))) => (188253272727 / 1000000000000)
  | .inr (.inl ((), .inl (1, false))) => (188253272727 / 1000000000000)
  | .inr (.inl ((), .inl (1, true))) => (43749 / 250000)
  | .inr (.inl ((), .inr (0, false))) => (-131247 / 125000)
  | .inr (.inl ((), .inr (1, false))) => (-131247 / 125000)
  | .inr (.inl ((), .inr (2, false))) => (-131247 / 125000)
  | .inr (.inl ((), .inr (3, false))) => (-131247 / 125000)
  | .inr (.inl ((), .inr (4, false))) => (-131247 / 125000)
  | .inr (.inl ((), .inr (5, false))) => (-131247 / 125000)
  | .inr (.inl ((), .inr (6, false))) => (-256737 / 250000)
  | .inr (.inl ((), .inr (7, false))) => (-256737 / 250000)
  | .inr (.inl ((), .inr (8, false))) => (-256737 / 250000)
  | .inr (.inl ((), .inr (9, false))) => (-256737 / 250000)
  | .inr (.inl ((), .inr (10, false))) => (-256737 / 250000)
  | .inr (.inl ((), .inr (11, false))) => (-256737 / 250000)
  | _ => 0

def certificate : UpperCertificate Row ℚ where
  multiplier := multipliers
  rowCap i := ((data.linearProblem.rows i).support (multipliers i)).getD 0
  residualBound := (3 / 11000000000000)

def bound : ℚ := (-1846015510656748720673 / 1856260617750000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : data.verifyTransportUpper certificate bound = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem payoff_pieces : ∀ h, (payout h).verifyPieces firstGrid.cell lastGrid.cell = true := by
  decide +kernel

theorem witness_gap :
    0 ≤ bound - (-DufetelleMath.Examples.ArchivedSPXPrimal.August1545.Fixings13Autocall.lowLaw.price DufetelleMath.Examples.ArchivedSPXPrimal.August1545.Fixings13Autocall.contract) ∧ bound - (-DufetelleMath.Examples.ArchivedSPXPrimal.August1545.Fixings13Autocall.lowLaw.price DufetelleMath.Examples.ArchivedSPXPrimal.August1545.Fixings13Autocall.contract) ≤ (1 / 100000 : ℚ) := by
  rw [DufetelleMath.Examples.ArchivedSPXPrimal.August1545.Fixings13Autocall.low_price]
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
  | .inl ((), .inr (.inl (⟨5, _⟩, false))) => (130820300957 / 200000000000)
  | .inl ((), .inr (.inr (.inl ⟨4, _⟩))) => (130820300957 / 200000000000)
  | .inl ((), .inr (.inr (.inl ⟨5, _⟩))) => (-1034790047847 / 500000000000)
  | .inl ((), .inr (.inr (.inr ⟨0, _⟩))) => (209331340909 / 500000000000)
  | .inl ((), .inr (.inr (.inr ⟨1, _⟩))) => (-209331340909 / 250000000000)
  | .inl ((), .inr (.inr (.inr ⟨2, _⟩))) => (209331340909 / 500000000000)
  | .inl ((), .inr (.inr (.inr ⟨6, _⟩))) => (1415478590909 / 1000000000000)
  | .inr (.inl (false, .inl (0, false))) => (277774309091 / 200000000000)
  | .inr (.inl (false, .inl (0, true))) => (256737 / 250000)
  | .inr (.inl (false, .inl (1, false))) => (256737 / 250000)
  | .inr (.inl (false, .inl (1, true))) => (256737 / 250000)
  | .inr (.inl (false, .inl (2, false))) => (239275189091 / 200000000000)
  | .inr (.inl (false, .inl (2, true))) => (1183825727273 / 1000000000000)
  | .inr (.inl (false, .inl (3, false))) => (1183825727273 / 1000000000000)
  | .inr (.inl (false, .inl (3, true))) => (576225090909 / 500000000000)
  | .inr (.inl (false, .inl (4, false))) => (576225090909 / 500000000000)
  | .inr (.inl (false, .inl (4, true))) => (280268659091 / 250000000000)
  | .inr (.inl (false, .inl (5, false))) => (280268659091 / 250000000000)
  | .inr (.inl (false, .inl (5, true))) => (1089699090909 / 1000000000000)
  | .inr (.inl (false, .inl (6, false))) => (1089699090909 / 1000000000000)
  | .inr (.inl (false, .inl (6, true))) => (211664709091 / 200000000000)
  | .inr (.inl (false, .inl (7, false))) => (211664709091 / 200000000000)
  | .inr (.inl (false, .inl (7, true))) => (256737 / 250000)
  | .inr (.inl (false, .inl (8, false))) => (256737 / 250000)
  | .inr (.inl (false, .inl (8, true))) => (256737 / 250000)
  | .inr (.inl (false, .inl (9, false))) => (256737 / 250000)
  | .inr (.inl (false, .inl (9, true))) => (256737 / 250000)
  | .inr (.inl (false, .inl (10, false))) => (256737 / 250000)
  | .inr (.inl (false, .inl (10, true))) => (256737 / 250000)
  | .inr (.inl (false, .inl (11, false))) => (256737 / 250000)
  | .inr (.inl (false, .inl (11, true))) => (256737 / 250000)
  | .inr (.inl (false, .inl (12, false))) => (256737 / 250000)
  | .inr (.inl (false, .inr (0, false))) => (-277774309091 / 200000000000)
  | .inr (.inl (false, .inr (0, true))) => (1415478590909 / 1000000000000)
  | .inr (.inl (false, .inr (1, false))) => (-277774309091 / 200000000000)
  | .inr (.inl (false, .inr (1, true))) => (1415478590909 / 1000000000000)
  | .inr (.inl (false, .inr (2, false))) => (-277774309091 / 200000000000)
  | .inr (.inl (false, .inr (2, true))) => (1415478590909 / 1000000000000)
  | .inr (.inl (false, .inr (3, false))) => (-277774309091 / 200000000000)
  | .inr (.inl (false, .inr (3, true))) => (1415478590909 / 1000000000000)
  | .inr (.inl (false, .inr (4, false))) => (-277774309091 / 200000000000)
  | .inr (.inl (false, .inr (4, true))) => (1415478590909 / 1000000000000)
  | .inr (.inl (false, .inr (5, false))) => (-277774309091 / 200000000000)
  | .inr (.inl (false, .inr (5, true))) => (1415478590909 / 1000000000000)
  | .inr (.inl (true, .inl (0, false))) => (5757 / 250000)
  | .inr (.inl (true, .inl (0, true))) => (-838694727273 / 1000000000000)
  | .inr (.inl (true, .inl (1, false))) => (-838694727273 / 1000000000000)
  | .inr (.inl (true, .inl (1, true))) => (-53247 / 62500)
  | .inr (.inl (true, .inl (2, false))) => (-204275989091 / 200000000000)
  | .inr (.inl (true, .inl (2, true))) => (-1017667909091 / 1000000000000)
  | .inr (.inl (true, .inl (3, false))) => (-1017667909091 / 1000000000000)
  | .inr (.inl (true, .inl (3, true))) => (-256737 / 250000)
  | .inr (.inl (true, .inl (4, false))) => (-256737 / 250000)
  | .inr (.inl (true, .inl (4, true))) => (-256737 / 250000)
  | .inr (.inl (true, .inl (5, false))) => (-256737 / 250000)
  | .inr (.inl (true, .inl (5, true))) => (-256737 / 250000)
  | .inr (.inl (true, .inl (6, false))) => (-256737 / 250000)
  | .inr (.inl (true, .inl (6, true))) => (-256737 / 250000)
  | .inr (.inl (true, .inl (7, false))) => (-256737 / 250000)
  | .inr (.inl (true, .inl (7, true))) => (-256737 / 250000)
  | .inr (.inl (true, .inl (8, false))) => (-256737 / 250000)
  | .inr (.inl (true, .inl (8, true))) => (-256737 / 250000)
  | .inr (.inl (true, .inl (9, false))) => (-256737 / 250000)
  | .inr (.inl (true, .inl (9, true))) => (-256737 / 250000)
  | .inr (.inl (true, .inl (10, false))) => (-256737 / 250000)
  | .inr (.inl (true, .inl (10, true))) => (-256737 / 250000)
  | .inr (.inl (true, .inl (11, false))) => (-256737 / 250000)
  | .inr (.inl (true, .inl (11, true))) => (-256737 / 250000)
  | .inr (.inl (true, .inl (12, false))) => (-256737 / 250000)
  | .inr (.inl (true, .inr (0, false))) => (-5757 / 250000)
  | .inr (.inl (true, .inr (1, false))) => (-5757 / 250000)
  | .inr (.inl (true, .inr (2, false))) => (-5757 / 250000)
  | .inr (.inl (true, .inr (3, false))) => (-5757 / 250000)
  | .inr (.inl (true, .inr (4, false))) => (-5757 / 250000)
  | .inr (.inl (true, .inr (5, false))) => (-5757 / 250000)
  | _ => 0

def certificate : UpperCertificate Row ℚ where
  multiplier := multipliers
  rowCap i := ((data.linearProblem.rows i).support (multipliers i)).getD 0
  residualBound := (63069 / 87719800000000000)

def bound : ℚ := (1874899268548141123 / 86183528681250000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : data.verifyTransportUpper certificate bound = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem payoff_pieces : ∀ h, (payout h).verifyPieces firstGrid.cell lastGrid.cell = true := by
  decide +kernel

theorem witness_gap :
    0 ≤ bound - (DufetelleMath.Examples.ArchivedSPXPrimal.August1545.Fixings13Autocall.pairLeft.price DufetelleMath.Examples.ArchivedSPXPrimal.August1545.Fixings13Autocall.contract - DufetelleMath.Examples.ArchivedSPXPrimal.August1545.Fixings13Autocall.pairRight.price DufetelleMath.Examples.ArchivedSPXPrimal.August1545.Fixings13Autocall.contract) ∧ bound - (DufetelleMath.Examples.ArchivedSPXPrimal.August1545.Fixings13Autocall.pairLeft.price DufetelleMath.Examples.ArchivedSPXPrimal.August1545.Fixings13Autocall.contract - DufetelleMath.Examples.ArchivedSPXPrimal.August1545.Fixings13Autocall.pairRight.price DufetelleMath.Examples.ArchivedSPXPrimal.August1545.Fixings13Autocall.contract) ≤ (1 / 100000 : ℚ) := by
  rw [DufetelleMath.Examples.ArchivedSPXPrimal.August1545.Fixings13Autocall.price_gap]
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
  | .inl ((), .inl false) => (2034147 / 2000000)
  | .inl ((), .inr (.inl (⟨3, _⟩, false))) => (14293963181 / 40000000000)
  | .inl ((), .inr (.inl (⟨4, _⟩, false))) => (186087049293 / 250000000000)
  | .inl ((), .inr (.inl (⟨5, _⟩, true))) => (74434819717 / 500000000000)
  | .inl ((), .inr (.inr (.inl ⟨2, _⟩))) => (14293963181 / 40000000000)
  | .inl ((), .inr (.inr (.inl ⟨3, _⟩))) => (-893217836607 / 1000000000000)
  | .inl ((), .inr (.inr (.inl ⟨4, _⟩))) => (74434819717 / 500000000000)
  | .inl ((), .inr (.inr (.inl ⟨5, _⟩))) => (-164053520561 / 250000000000)
  | .inl ((), .inr (.inr (.inr ⟨0, _⟩))) => (265485133783 / 62500000000)
  | .inl ((), .inr (.inr (.inr ⟨1, _⟩))) => (-6865566711881 / 1000000000000)
  | .inl ((), .inr (.inr (.inr ⟨2, _⟩))) => (4186835415579 / 1000000000000)
  | .inl ((), .inr (.inr (.inr ⟨3, _⟩))) => (-3134692852941 / 1000000000000)
  | .inl ((), .inr (.inr (.inr ⟨4, _⟩))) => (909447926471 / 1000000000000)
  | .inl ((), .inr (.inr (.inr ⟨6, _⟩))) => (83828960511 / 250000000000)
  | .inl ((), .inr (.inr (.inr ⟨7, _⟩))) => (1604491201 / 5000000000)
  | .inr (.inl ((), .inl (1, true))) => (28246811003 / 500000000000)
  | .inr (.inl ((), .inl (2, false))) => (28246811003 / 500000000000)
  | .inr (.inl ((), .inl (2, true))) => (23539009169 / 250000000000)
  | .inr (.inl ((), .inl (3, false))) => (23539009169 / 250000000000)
  | .inr (.inl ((), .inl (3, true))) => (3612969361 / 100000000000)
  | .inr (.inl ((), .inl (4, false))) => (3612969361 / 100000000000)
  | .inr (.inl ((), .inl (4, true))) => (63953045451 / 1000000000000)
  | .inr (.inl ((), .inl (5, false))) => (63953045451 / 1000000000000)
  | .inr (.inl ((), .inl (5, true))) => (70908883411 / 1000000000000)
  | .inr (.inl ((), .inl (6, false))) => (70908883411 / 1000000000000)
  | .inr (.inl ((), .inl (6, true))) => (3620436733 / 100000000000)
  | .inr (.inl ((), .inl (7, false))) => (3620436733 / 100000000000)
  | .inr (.inl ((), .inl (7, true))) => (21658704189 / 1000000000000)
  | .inr (.inl ((), .inl (8, false))) => (21658704189 / 1000000000000)
  | .inr (.inl ((), .inl (8, true))) => (7113041049 / 1000000000000)
  | .inr (.inl ((), .inl (9, false))) => (7113041049 / 1000000000000)
  | .inr (.inl ((), .inr (0, true))) => (1043213199891 / 1000000000000)
  | .inr (.inl ((), .inr (1, true))) => (1043213199891 / 1000000000000)
  | .inr (.inl ((), .inr (2, true))) => (1043213199891 / 1000000000000)
  | .inr (.inl ((), .inr (3, true))) => (1043213199891 / 1000000000000)
  | .inr (.inl ((), .inr (4, false))) => (369321617647 / 1000000000000)
  | .inr (.inl ((), .inr (4, true))) => (164053520561 / 250000000000)
  | .inr (.inl ((), .inr (5, false))) => (369321617647 / 1000000000000)
  | .inr (.inl ((), .inr (5, true))) => (164053520561 / 250000000000)
  | .inr (.inl ((), .inr (6, false))) => (369321617647 / 1000000000000)
  | .inr (.inl ((), .inr (6, true))) => (164053520561 / 250000000000)
  | .inr (.inl ((), .inr (7, false))) => (2034147 / 2000000)
  | .inr (.inl ((), .inr (8, false))) => (2034147 / 2000000)
  | .inr (.inl ((), .inr (9, false))) => (2034147 / 2000000)
  | .inr (.inl ((), .inr (10, false))) => (2034147 / 2000000)
  | .inr (.inl ((), .inr (11, false))) => (2034147 / 2000000)
  | .inr (.inl ((), .inr (12, false))) => (2034147 / 2000000)
  | _ => 0

def certificate : UpperCertificate Row ℚ where
  multiplier := multipliers
  rowCap i := ((data.linearProblem.rows i).support (multipliers i)).getD 0
  residualBound := (88531 / 91698750000000000)

def bound : ℚ := (162487224734399986453531 / 160875920205000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : data.verifyTransportUpper certificate bound = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem payoff_pieces : ∀ h, (payout h).verifyPieces firstGrid.cell lastGrid.cell = true := by
  decide +kernel

theorem witness_gap :
    0 ≤ bound - (DufetelleMath.Examples.ArchivedSPXPrimal.August1545.Fixings13Memory.highLaw.price DufetelleMath.Examples.ArchivedSPXPrimal.August1545.Fixings13Memory.contract) ∧ bound - (DufetelleMath.Examples.ArchivedSPXPrimal.August1545.Fixings13Memory.highLaw.price DufetelleMath.Examples.ArchivedSPXPrimal.August1545.Fixings13Memory.contract) ≤ (1 / 100000 : ℚ) := by
  rw [DufetelleMath.Examples.ArchivedSPXPrimal.August1545.Fixings13Memory.high_price]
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
  | .inl ((), .inl false) => (-1015568097297 / 1000000000000)
  | .inl ((), .inr (.inl (⟨5, _⟩, true))) => (660231 / 500000)
  | .inl ((), .inr (.inl (⟨6, _⟩, false))) => (11456769263 / 100000000000)
  | .inl ((), .inr (.inr (.inl ⟨3, _⟩))) => (-660231 / 500000)
  | .inl ((), .inr (.inr (.inl ⟨4, _⟩))) => (143502969263 / 100000000000)
  | .inl ((), .inr (.inr (.inl ⟨10, _⟩))) => (-11456769263 / 100000000000)
  | .inl ((), .inr (.inr (.inr ⟨1, _⟩))) => (-2990447727273 / 1000000000000)
  | .inl ((), .inr (.inr (.inr ⟨2, _⟩))) => (996815909091 / 250000000000)
  | .inl ((), .inr (.inr (.inr ⟨3, _⟩))) => (-628390844223 / 1000000000000)
  | .inl ((), .inr (.inr (.inr ⟨4, _⟩))) => (513823151593 / 1000000000000)
  | .inl ((), .inr (.inr (.inr ⟨10, _⟩))) => (11456769263 / 100000000000)
  | .inr (.inl ((), .inl (0, false))) => (500683 / 500000)
  | .inr (.inl ((), .inl (0, true))) => (139643272727 / 1000000000000)
  | .inr (.inl ((), .inl (1, false))) => (139643272727 / 1000000000000)
  | .inr (.inl ((), .inl (1, true))) => (63193 / 500000)
  | .inr (.inl ((), .inl (2, false))) => (14583 / 500000)
  | .inr (.inl ((), .inl (2, true))) => (14583 / 500000)
  | .inr (.inl ((), .inl (3, false))) => (14583 / 500000)
  | .inr (.inl ((), .inl (3, true))) => (14583 / 500000)
  | .inr (.inl ((), .inl (4, false))) => (14583 / 500000)
  | .inr (.inl ((), .inl (4, true))) => (14583 / 500000)
  | .inr (.inl ((), .inl (5, false))) => (18284481213 / 1000000000000)
  | .inr (.inl ((), .inl (5, true))) => (14583 / 500000)
  | .inr (.inl ((), .inl (6, false))) => (8888289479 / 500000000000)
  | .inr (.inl ((), .inl (6, true))) => (7618533839 / 500000000000)
  | .inr (.inl ((), .inl (7, false))) => (7618533839 / 500000000000)
  | .inr (.inl ((), .inl (7, true))) => (6348778199 / 500000000000)
  | .inr (.inl ((), .inl (8, false))) => (6348778199 / 500000000000)
  | .inr (.inl ((), .inl (8, true))) => (10158045119 / 1000000000000)
  | .inr (.inl ((), .inl (9, false))) => (10158045119 / 1000000000000)
  | .inr (.inl ((), .inl (9, true))) => (7618533839 / 1000000000000)
  | .inr (.inl ((), .inl (10, false))) => (7618533839 / 1000000000000)
  | .inr (.inl ((), .inl (10, true))) => (5079022559 / 1000000000000)
  | .inr (.inl ((), .inl (11, false))) => (5079022559 / 1000000000000)
  | .inr (.inl ((), .inl (11, true))) => (31743891 / 12500000000)
  | .inr (.inl ((), .inl (12, false))) => (31743891 / 12500000000)
  | .inr (.inl ((), .inr (0, false))) => (-500683 / 500000)
  | .inr (.inl ((), .inr (1, false))) => (-500683 / 500000)
  | .inr (.inl ((), .inr (2, false))) => (-500683 / 500000)
  | .inr (.inl ((), .inr (3, false))) => (-500683 / 500000)
  | .inr (.inl ((), .inr (4, false))) => (-500683 / 500000)
  | .inr (.inl ((), .inr (5, false))) => (-2061979 / 2000000)
  | .inr (.inl ((), .inr (6, false))) => (-2061979 / 2000000)
  | .inr (.inl ((), .inr (7, false))) => (-1141509552703 / 1000000000000)
  | .inr (.inl ((), .inr (7, true))) => (11456769263 / 100000000000)
  | .inr (.inl ((), .inr (8, false))) => (-1141509552703 / 1000000000000)
  | .inr (.inl ((), .inr (8, true))) => (11456769263 / 100000000000)
  | .inr (.inl ((), .inr (9, false))) => (-1141509552703 / 1000000000000)
  | .inr (.inl ((), .inr (9, true))) => (11456769263 / 100000000000)
  | .inr (.inl ((), .inr (10, false))) => (-1141509552703 / 1000000000000)
  | .inr (.inl ((), .inr (10, true))) => (11456769263 / 100000000000)
  | .inr (.inl ((), .inr (11, false))) => (-1141509552703 / 1000000000000)
  | .inr (.inl ((), .inr (11, true))) => (11456769263 / 100000000000)
  | .inr (.inl ((), .inr (12, false))) => (-1015568097297 / 1000000000000)
  | _ => 0

def certificate : UpperCertificate Row ℚ where
  multiplier := multipliers
  rowCap i := ((data.linearProblem.rows i).support (multipliers i)).getD 0
  residualBound := (152841 / 438599000000000000)

def bound : ℚ := (-13530394171802625926267 / 13789364589000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : data.verifyTransportUpper certificate bound = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem payoff_pieces : ∀ h, (payout h).verifyPieces firstGrid.cell lastGrid.cell = true := by
  decide +kernel

theorem witness_gap :
    0 ≤ bound - (-DufetelleMath.Examples.ArchivedSPXPrimal.August1545.Fixings13Memory.lowLaw.price DufetelleMath.Examples.ArchivedSPXPrimal.August1545.Fixings13Memory.contract) ∧ bound - (-DufetelleMath.Examples.ArchivedSPXPrimal.August1545.Fixings13Memory.lowLaw.price DufetelleMath.Examples.ArchivedSPXPrimal.August1545.Fixings13Memory.contract) ≤ (1 / 100000 : ℚ) := by
  rw [DufetelleMath.Examples.ArchivedSPXPrimal.August1545.Fixings13Memory.low_price]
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
  | .inl ((), .inl false) => (111544189 / 500000000000)
  | .inl ((), .inr (.inl (⟨4, _⟩, false))) => (8191882959 / 40000000000)
  | .inl ((), .inr (.inl (⟨5, _⟩, true))) => (8191882959 / 200000000000)
  | .inl ((), .inr (.inl (⟨6, _⟩, false))) => (484058078939 / 1000000000000)
  | .inl ((), .inr (.inr (.inl ⟨3, _⟩))) => (-24575648877 / 100000000000)
  | .inl ((), .inr (.inr (.inl ⟨4, _⟩))) => (262508746867 / 500000000000)
  | .inl ((), .inr (.inr (.inl ⟨5, _⟩))) => (-382890483359 / 250000000000)
  | .inl ((), .inr (.inr (.inl ⟨10, _⟩))) => (-1697799577 / 100000000000)
  | .inl ((), .inr (.inr (.inr ⟨0, _⟩))) => (272463015151 / 1000000000000)
  | .inl ((), .inr (.inr (.inr ⟨1, _⟩))) => (-29057327321 / 250000000000)
  | .inl ((), .inr (.inr (.inr ⟨2, _⟩))) => (32770681939 / 500000000000)
  | .inl ((), .inr (.inr (.inr ⟨3, _⟩))) => (-286503678619 / 1000000000000)
  | .inl ((), .inr (.inr (.inr ⟨4, _⟩))) => (2984413319 / 62500000000)
  | .inl ((), .inr (.inr (.inr ⟨6, _⟩))) => (1269278924243 / 1000000000000)
  | .inl ((), .inr (.inr (.inr ⟨10, _⟩))) => (1697799577 / 100000000000)
  | .inr (.inl (false, .inl (0, false))) => (626305522727 / 500000000000)
  | .inr (.inl (false, .inl (0, true))) => (2034147 / 2000000)
  | .inr (.inl (false, .inl (1, false))) => (2034147 / 2000000)
  | .inr (.inl (false, .inl (1, true))) => (2034147 / 2000000)
  | .inr (.inl (false, .inl (2, false))) => (34790316507 / 31250000000)
  | .inr (.inl (false, .inl (2, true))) => (1104002526133 / 1000000000000)
  | .inr (.inl (false, .inl (3, false))) => (1104002526133 / 1000000000000)
  | .inr (.inl (false, .inl (3, true))) => (1080783520907 / 1000000000000)
  | .inr (.inl (false, .inl (4, false))) => (1080783520907 / 1000000000000)
  | .inr (.inl (false, .inl (4, true))) => (42488332669 / 40000000000)
  | .inr (.inl (false, .inl (5, false))) => (1107105112121 / 1000000000000)
  | .inr (.inl (false, .inl (5, true))) => (275369534091 / 250000000000)
  | .inr (.inl (false, .inl (6, false))) => (275369534091 / 250000000000)
  | .inr (.inl (false, .inl (6, true))) => (134167907197 / 125000000000)
  | .inr (.inl (false, .inl (7, false))) => (134167907197 / 125000000000)
  | .inr (.inl (false, .inl (7, true))) => (261302094697 / 250000000000)
  | .inr (.inl (false, .inl (8, false))) => (261302094697 / 250000000000)
  | .inr (.inl (false, .inl (8, true))) => (2034147 / 2000000)
  | .inr (.inl (false, .inl (9, false))) => (2034147 / 2000000)
  | .inr (.inl (false, .inl (9, true))) => (2034147 / 2000000)
  | .inr (.inl (false, .inl (10, false))) => (2034147 / 2000000)
  | .inr (.inl (false, .inl (10, true))) => (2034147 / 2000000)
  | .inr (.inl (false, .inl (11, false))) => (2034147 / 2000000)
  | .inr (.inl (false, .inl (11, true))) => (2034147 / 2000000)
  | .inr (.inl (false, .inl (12, false))) => (2034147 / 2000000)
  | .inr (.inl (false, .inl (12, true))) => (2034147 / 2000000)
  | .inr (.inl (false, .inl (13, false))) => (2034147 / 2000000)
  | .inr (.inl (false, .inr (0, false))) => (-626305522727 / 500000000000)
  | .inr (.inl (false, .inr (0, true))) => (634639462121 / 500000000000)
  | .inr (.inl (false, .inr (1, false))) => (-626305522727 / 500000000000)
  | .inr (.inl (false, .inr (1, true))) => (634639462121 / 500000000000)
  | .inr (.inl (false, .inr (2, false))) => (-626305522727 / 500000000000)
  | .inr (.inl (false, .inr (2, true))) => (634639462121 / 500000000000)
  | .inr (.inl (false, .inr (3, false))) => (-626305522727 / 500000000000)
  | .inr (.inl (false, .inr (3, true))) => (634639462121 / 500000000000)
  | .inr (.inl (false, .inr (4, false))) => (-1030939235201 / 1000000000000)
  | .inr (.inl (false, .inr (4, true))) => (1047503854497 / 1000000000000)
  | .inr (.inl (false, .inr (5, false))) => (-1030939235201 / 1000000000000)
  | .inr (.inl (false, .inr (5, true))) => (1047503854497 / 1000000000000)
  | .inr (.inl (false, .inr (6, false))) => (-1030939235201 / 1000000000000)
  | .inr (.inl (false, .inr (6, true))) => (1047503854497 / 1000000000000)
  | .inr (.inl (false, .inr (12, false))) => (111544189 / 500000000000)
  | .inr (.inl (true, .inl (0, false))) => (1366453043 / 500000000000)
  | .inr (.inl (true, .inl (0, true))) => (-858989821187 / 1000000000000)
  | .inr (.inl (true, .inl (1, false))) => (-858989821187 / 1000000000000)
  | .inr (.inl (true, .inl (1, true))) => (-436123546957 / 500000000000)
  | .inr (.inl (true, .inl (2, false))) => (-484231861069 / 500000000000)
  | .inr (.inl (true, .inl (2, true))) => (-484007150933 / 500000000000)
  | .inr (.inl (true, .inl (3, false))) => (-484007150933 / 500000000000)
  | .inr (.inl (true, .inl (3, true))) => (-484733546957 / 500000000000)
  | .inr (.inl (true, .inl (4, false))) => (-484733546957 / 500000000000)
  | .inr (.inl (true, .inl (4, true))) => (-484733546957 / 500000000000)
  | .inr (.inl (true, .inl (5, false))) => (-101436388931 / 100000000000)
  | .inr (.inl (true, .inl (5, true))) => (-506690357299 / 500000000000)
  | .inr (.inl (true, .inl (6, false))) => (-1014439156273 / 1000000000000)
  | .inr (.inl (true, .inl (6, true))) => (-253703872773 / 250000000000)
  | .inr (.inl (true, .inl (7, false))) => (-253703872773 / 250000000000)
  | .inr (.inl (true, .inl (7, true))) => (-101519182591 / 100000000000)
  | .inr (.inl (true, .inl (8, false))) => (-101519182591 / 100000000000)
  | .inr (.inl (true, .inl (8, true))) => (-126946020091 / 125000000000)
  | .inr (.inl (true, .inl (9, false))) => (-126946020091 / 125000000000)
  | .inr (.inl (true, .inl (9, true))) => (-507972247773 / 500000000000)
  | .inr (.inl (true, .inl (10, false))) => (-507972247773 / 500000000000)
  | .inr (.inl (true, .inl (10, true))) => (-254080207591 / 250000000000)
  | .inr (.inl (true, .inl (11, false))) => (-254080207591 / 250000000000)
  | .inr (.inl (true, .inl (11, true))) => (-508348582591 / 500000000000)
  | .inr (.inl (true, .inl (12, false))) => (-508348582591 / 500000000000)
  | .inr (.inl (true, .inl (12, true))) => (-2034147 / 2000000)
  | .inr (.inl (true, .inl (13, false))) => (-2034147 / 2000000)
  | .inr (.inl (true, .inr (0, false))) => (-1366453043 / 500000000000)
  | .inr (.inl (true, .inr (1, false))) => (-1366453043 / 500000000000)
  | .inr (.inl (true, .inr (2, false))) => (-1366453043 / 500000000000)
  | .inr (.inl (true, .inr (3, false))) => (-1366453043 / 500000000000)
  | .inr (.inl (true, .inr (4, false))) => (-16178203043 / 500000000000)
  | .inr (.inl (true, .inr (4, true))) => (1697799577 / 100000000000)
  | .inr (.inl (true, .inr (5, false))) => (-16178203043 / 500000000000)
  | .inr (.inl (true, .inr (5, true))) => (1697799577 / 100000000000)
  | .inr (.inl (true, .inr (6, false))) => (-16178203043 / 500000000000)
  | .inr (.inl (true, .inr (6, true))) => (1697799577 / 100000000000)
  | .inr (.inl (true, .inr (7, false))) => (-9220203043 / 500000000000)
  | .inr (.inl (true, .inr (7, true))) => (1697799577 / 100000000000)
  | .inr (.inl (true, .inr (8, false))) => (-9220203043 / 500000000000)
  | .inr (.inl (true, .inr (8, true))) => (1697799577 / 100000000000)
  | .inr (.inl (true, .inr (9, false))) => (-9220203043 / 500000000000)
  | .inr (.inl (true, .inr (9, true))) => (1697799577 / 100000000000)
  | .inr (.inl (true, .inr (10, false))) => (-9220203043 / 500000000000)
  | .inr (.inl (true, .inr (10, true))) => (1697799577 / 100000000000)
  | .inr (.inl (true, .inr (11, false))) => (-9220203043 / 500000000000)
  | .inr (.inl (true, .inr (11, true))) => (1697799577 / 100000000000)
  | _ => 0

def certificate : UpperCertificate Row ℚ where
  multiplier := multipliers
  rowCap i := ((data.linearProblem.rows i).support (multipliers i)).getD 0
  residualBound := (55593 / 109649750000000000)

def bound : ℚ := (494623582047306571619 / 24131388030750000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : data.verifyTransportUpper certificate bound = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem payoff_pieces : ∀ h, (payout h).verifyPieces firstGrid.cell lastGrid.cell = true := by
  decide +kernel

theorem witness_gap :
    0 ≤ bound - (DufetelleMath.Examples.ArchivedSPXPrimal.August1545.Fixings13Memory.pairLeft.price DufetelleMath.Examples.ArchivedSPXPrimal.August1545.Fixings13Memory.contract - DufetelleMath.Examples.ArchivedSPXPrimal.August1545.Fixings13Memory.pairRight.price DufetelleMath.Examples.ArchivedSPXPrimal.August1545.Fixings13Memory.contract) ∧ bound - (DufetelleMath.Examples.ArchivedSPXPrimal.August1545.Fixings13Memory.pairLeft.price DufetelleMath.Examples.ArchivedSPXPrimal.August1545.Fixings13Memory.contract - DufetelleMath.Examples.ArchivedSPXPrimal.August1545.Fixings13Memory.pairRight.price DufetelleMath.Examples.ArchivedSPXPrimal.August1545.Fixings13Memory.contract) ≤ (1 / 100000 : ℚ) := by
  rw [DufetelleMath.Examples.ArchivedSPXPrimal.August1545.Fixings13Memory.price_gap]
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
  | .inl ((), .inl false) => (127803 / 125000)
  | .inl ((), .inr (.inr (.inl ⟨5, _⟩))) => (-1039172727273 / 1000000000000)
  | .inl ((), .inr (.inr (.inr ⟨0, _⟩))) => (518121 / 50000)
  | .inl ((), .inr (.inr (.inr ⟨1, _⟩))) => (-7981114909091 / 500000000000)
  | .inl ((), .inr (.inr (.inr ⟨2, _⟩))) => (4560637090909 / 1000000000000)
  | .inl ((), .inr (.inr (.inr ⟨6, _⟩))) => (86650690909 / 200000000000)
  | .inl ((), .inr (.inr (.inr ⟨7, _⟩))) => (605919272727 / 1000000000000)
  | .inr (.inl ((), .inl (2, false))) => (27563249503 / 200000000000)
  | .inr (.inl ((), .inl (2, true))) => (64301256321 / 500000000000)
  | .inr (.inl ((), .inl (3, false))) => (64301256321 / 500000000000)
  | .inr (.inl ((), .inl (3, true))) => (52784087729 / 500000000000)
  | .inr (.inl ((), .inl (4, false))) => (52784087729 / 500000000000)
  | .inr (.inl ((), .inl (4, true))) => (41266919137 / 500000000000)
  | .inr (.inl ((), .inl (5, false))) => (41266919137 / 500000000000)
  | .inr (.inl ((), .inl (5, true))) => (5949950109 / 100000000000)
  | .inr (.inl ((), .inl (6, false))) => (5949950109 / 100000000000)
  | .inr (.inl ((), .inl (6, true))) => (18232581953 / 500000000000)
  | .inr (.inl ((), .inl (7, false))) => (18232581953 / 500000000000)
  | .inr (.inl ((), .inl (7, true))) => (6715413361 / 500000000000)
  | .inr (.inl ((), .inl (8, false))) => (6715413361 / 500000000000)
  | .inr (.inl ((), .inr (0, true))) => (1039172727273 / 1000000000000)
  | .inr (.inl ((), .inr (1, true))) => (1039172727273 / 1000000000000)
  | .inr (.inl ((), .inr (2, true))) => (1039172727273 / 1000000000000)
  | .inr (.inl ((), .inr (3, true))) => (1039172727273 / 1000000000000)
  | .inr (.inl ((), .inr (4, true))) => (1039172727273 / 1000000000000)
  | .inr (.inl ((), .inr (5, true))) => (1039172727273 / 1000000000000)
  | .inr (.inl ((), .inr (6, false))) => (127803 / 125000)
  | .inr (.inl ((), .inr (7, false))) => (127803 / 125000)
  | .inr (.inl ((), .inr (8, false))) => (127803 / 125000)
  | .inr (.inl ((), .inr (9, false))) => (127803 / 125000)
  | .inr (.inl ((), .inr (10, false))) => (127803 / 125000)
  | .inr (.inl ((), .inr (11, false))) => (127803 / 125000)
  | _ => 0

def certificate : UpperCertificate Row ℚ where
  multiplier := multipliers
  rowCap i := ((data.linearProblem.rows i).support (multipliers i)).getD 0
  residualBound := (53471 / 54824875000000000)

def bound : ℚ := (46732775200357147133 / 45911916750000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : data.verifyTransportUpper certificate bound = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem payoff_pieces : ∀ h, (payout h).verifyPieces firstGrid.cell lastGrid.cell = true := by
  decide +kernel

theorem witness_gap :
    0 ≤ bound - (DufetelleMath.Examples.ArchivedSPXPrimal.August1545.Fixings23Autocall.highLaw.price DufetelleMath.Examples.ArchivedSPXPrimal.August1545.Fixings23Autocall.contract) ∧ bound - (DufetelleMath.Examples.ArchivedSPXPrimal.August1545.Fixings23Autocall.highLaw.price DufetelleMath.Examples.ArchivedSPXPrimal.August1545.Fixings23Autocall.contract) ≤ (1 / 100000 : ℚ) := by
  rw [DufetelleMath.Examples.ArchivedSPXPrimal.August1545.Fixings23Autocall.high_price]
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
  | .inl ((), .inl false) => (-127803 / 125000)
  | .inl ((), .inr (.inl (⟨5, _⟩, false))) => (616073481843 / 500000000000)
  | .inl ((), .inr (.inr (.inl ⟨4, _⟩))) => (616073481843 / 500000000000)
  | .inl ((), .inr (.inr (.inl ⟨5, _⟩))) => (-616073481843 / 500000000000)
  | .inl ((), .inr (.inr (.inr ⟨1, _⟩))) => (-6499239727273 / 1000000000000)
  | .inl ((), .inr (.inr (.inr ⟨2, _⟩))) => (1874013909091 / 250000000000)
  | .inr (.inl ((), .inl (0, false))) => (131247 / 125000)
  | .inr (.inl ((), .inl (0, true))) => (188253272727 / 1000000000000)
  | .inr (.inl ((), .inl (1, false))) => (188253272727 / 1000000000000)
  | .inr (.inl ((), .inl (1, true))) => (43749 / 250000)
  | .inr (.inl ((), .inr (0, false))) => (-131247 / 125000)
  | .inr (.inl ((), .inr (1, false))) => (-131247 / 125000)
  | .inr (.inl ((), .inr (2, false))) => (-131247 / 125000)
  | .inr (.inl ((), .inr (3, false))) => (-131247 / 125000)
  | .inr (.inl ((), .inr (4, false))) => (-131247 / 125000)
  | .inr (.inl ((), .inr (5, false))) => (-131247 / 125000)
  | .inr (.inl ((), .inr (6, false))) => (-127803 / 125000)
  | .inr (.inl ((), .inr (7, false))) => (-127803 / 125000)
  | .inr (.inl ((), .inr (8, false))) => (-127803 / 125000)
  | .inr (.inl ((), .inr (9, false))) => (-127803 / 125000)
  | .inr (.inl ((), .inr (10, false))) => (-127803 / 125000)
  | .inr (.inl ((), .inr (11, false))) => (-127803 / 125000)
  | _ => 0

def certificate : UpperCertificate Row ℚ where
  multiplier := multipliers
  rowCap i := ((data.linearProblem.rows i).support (multipliers i)).getD 0
  residualBound := (3 / 11000000000000)

def bound : ℚ := (-5840364571313534711049 / 5892029316250000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : data.verifyTransportUpper certificate bound = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem payoff_pieces : ∀ h, (payout h).verifyPieces firstGrid.cell lastGrid.cell = true := by
  decide +kernel

theorem witness_gap :
    0 ≤ bound - (-DufetelleMath.Examples.ArchivedSPXPrimal.August1545.Fixings23Autocall.lowLaw.price DufetelleMath.Examples.ArchivedSPXPrimal.August1545.Fixings23Autocall.contract) ∧ bound - (-DufetelleMath.Examples.ArchivedSPXPrimal.August1545.Fixings23Autocall.lowLaw.price DufetelleMath.Examples.ArchivedSPXPrimal.August1545.Fixings23Autocall.contract) ≤ (1 / 100000 : ℚ) := by
  rw [DufetelleMath.Examples.ArchivedSPXPrimal.August1545.Fixings23Autocall.low_price]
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
  | .inl ((), .inr (.inl (⟨5, _⟩, false))) => (860192651927 / 1000000000000)
  | .inl ((), .inr (.inr (.inl ⟨4, _⟩))) => (860192651927 / 1000000000000)
  | .inl ((), .inr (.inr (.inl ⟨5, _⟩))) => (-568917810709 / 250000000000)
  | .inl ((), .inr (.inr (.inr ⟨0, _⟩))) => (209331340909 / 500000000000)
  | .inl ((), .inr (.inr (.inr ⟨1, _⟩))) => (-209331340909 / 250000000000)
  | .inl ((), .inr (.inr (.inr ⟨2, _⟩))) => (209331340909 / 500000000000)
  | .inl ((), .inr (.inr (.inr ⟨6, _⟩))) => (1415478590909 / 1000000000000)
  | .inr (.inl (false, .inl (0, false))) => (276869509091 / 200000000000)
  | .inr (.inl (false, .inl (0, true))) => (127803 / 125000)
  | .inr (.inl (false, .inl (1, false))) => (127803 / 125000)
  | .inr (.inl (false, .inl (1, true))) => (127803 / 125000)
  | .inr (.inl (false, .inl (2, false))) => (238370389091 / 200000000000)
  | .inr (.inl (false, .inl (2, true))) => (1179301727273 / 1000000000000)
  | .inr (.inl (false, .inl (3, false))) => (1179301727273 / 1000000000000)
  | .inr (.inl (false, .inl (3, true))) => (573963090909 / 500000000000)
  | .inr (.inl (false, .inl (4, false))) => (573963090909 / 500000000000)
  | .inr (.inl (false, .inl (4, true))) => (279137659091 / 250000000000)
  | .inr (.inl (false, .inl (5, false))) => (279137659091 / 250000000000)
  | .inr (.inl (false, .inl (5, true))) => (1085175090909 / 1000000000000)
  | .inr (.inl (false, .inl (6, false))) => (1085175090909 / 1000000000000)
  | .inr (.inl (false, .inl (6, true))) => (210759909091 / 200000000000)
  | .inr (.inl (false, .inl (7, false))) => (210759909091 / 200000000000)
  | .inr (.inl (false, .inl (7, true))) => (127803 / 125000)
  | .inr (.inl (false, .inl (8, false))) => (127803 / 125000)
  | .inr (.inl (false, .inl (8, true))) => (127803 / 125000)
  | .inr (.inl (false, .inl (9, false))) => (127803 / 125000)
  | .inr (.inl (false, .inl (9, true))) => (127803 / 125000)
  | .inr (.inl (false, .inl (10, false))) => (127803 / 125000)
  | .inr (.inl (false, .inl (10, true))) => (127803 / 125000)
  | .inr (.inl (false, .inl (11, false))) => (127803 / 125000)
  | .inr (.inl (false, .inl (11, true))) => (127803 / 125000)
  | .inr (.inl (false, .inl (12, false))) => (127803 / 125000)
  | .inr (.inl (false, .inr (0, false))) => (-276869509091 / 200000000000)
  | .inr (.inl (false, .inr (0, true))) => (1415478590909 / 1000000000000)
  | .inr (.inl (false, .inr (1, false))) => (-276869509091 / 200000000000)
  | .inr (.inl (false, .inr (1, true))) => (1415478590909 / 1000000000000)
  | .inr (.inl (false, .inr (2, false))) => (-276869509091 / 200000000000)
  | .inr (.inl (false, .inr (2, true))) => (1415478590909 / 1000000000000)
  | .inr (.inl (false, .inr (3, false))) => (-276869509091 / 200000000000)
  | .inr (.inl (false, .inr (3, true))) => (1415478590909 / 1000000000000)
  | .inr (.inl (false, .inr (4, false))) => (-276869509091 / 200000000000)
  | .inr (.inl (false, .inr (4, true))) => (1415478590909 / 1000000000000)
  | .inr (.inl (false, .inr (5, false))) => (-276869509091 / 200000000000)
  | .inr (.inl (false, .inr (5, true))) => (1415478590909 / 1000000000000)
  | .inr (.inl (true, .inl (0, false))) => (861 / 31250)
  | .inr (.inl (true, .inl (0, true))) => (-834170727273 / 1000000000000)
  | .inr (.inl (true, .inl (1, false))) => (-834170727273 / 1000000000000)
  | .inr (.inl (true, .inl (1, true))) => (-211857 / 250000)
  | .inr (.inl (true, .inl (2, false))) => (-203371189091 / 200000000000)
  | .inr (.inl (true, .inl (2, true))) => (-1013143909091 / 1000000000000)
  | .inr (.inl (true, .inl (3, false))) => (-1013143909091 / 1000000000000)
  | .inr (.inl (true, .inl (3, true))) => (-127803 / 125000)
  | .inr (.inl (true, .inl (4, false))) => (-127803 / 125000)
  | .inr (.inl (true, .inl (4, true))) => (-127803 / 125000)
  | .inr (.inl (true, .inl (5, false))) => (-127803 / 125000)
  | .inr (.inl (true, .inl (5, true))) => (-127803 / 125000)
  | .inr (.inl (true, .inl (6, false))) => (-127803 / 125000)
  | .inr (.inl (true, .inl (6, true))) => (-127803 / 125000)
  | .inr (.inl (true, .inl (7, false))) => (-127803 / 125000)
  | .inr (.inl (true, .inl (7, true))) => (-127803 / 125000)
  | .inr (.inl (true, .inl (8, false))) => (-127803 / 125000)
  | .inr (.inl (true, .inl (8, true))) => (-127803 / 125000)
  | .inr (.inl (true, .inl (9, false))) => (-127803 / 125000)
  | .inr (.inl (true, .inl (9, true))) => (-127803 / 125000)
  | .inr (.inl (true, .inl (10, false))) => (-127803 / 125000)
  | .inr (.inl (true, .inl (10, true))) => (-127803 / 125000)
  | .inr (.inl (true, .inl (11, false))) => (-127803 / 125000)
  | .inr (.inl (true, .inl (11, true))) => (-127803 / 125000)
  | .inr (.inl (true, .inl (12, false))) => (-127803 / 125000)
  | .inr (.inl (true, .inr (0, false))) => (-861 / 31250)
  | .inr (.inl (true, .inr (1, false))) => (-861 / 31250)
  | .inr (.inl (true, .inr (2, false))) => (-861 / 31250)
  | .inr (.inl (true, .inr (3, false))) => (-861 / 31250)
  | .inr (.inl (true, .inr (4, false))) => (-861 / 31250)
  | .inr (.inl (true, .inr (5, false))) => (-861 / 31250)
  | _ => 0

def certificate : UpperCertificate Row ℚ where
  multiplier := multipliers
  rowCap i := ((data.linearProblem.rows i).support (multipliers i)).getD 0
  residualBound := (63069 / 87719800000000000)

def bound : ℚ := (41731856608127227231 / 2754715005000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : data.verifyTransportUpper certificate bound = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem payoff_pieces : ∀ h, (payout h).verifyPieces firstGrid.cell lastGrid.cell = true := by
  decide +kernel

theorem witness_gap :
    0 ≤ bound - (DufetelleMath.Examples.ArchivedSPXPrimal.August1545.Fixings23Autocall.pairLeft.price DufetelleMath.Examples.ArchivedSPXPrimal.August1545.Fixings23Autocall.contract - DufetelleMath.Examples.ArchivedSPXPrimal.August1545.Fixings23Autocall.pairRight.price DufetelleMath.Examples.ArchivedSPXPrimal.August1545.Fixings23Autocall.contract) ∧ bound - (DufetelleMath.Examples.ArchivedSPXPrimal.August1545.Fixings23Autocall.pairLeft.price DufetelleMath.Examples.ArchivedSPXPrimal.August1545.Fixings23Autocall.contract - DufetelleMath.Examples.ArchivedSPXPrimal.August1545.Fixings23Autocall.pairRight.price DufetelleMath.Examples.ArchivedSPXPrimal.August1545.Fixings23Autocall.contract) ≤ (1 / 100000 : ℚ) := by
  rw [DufetelleMath.Examples.ArchivedSPXPrimal.August1545.Fixings23Autocall.price_gap]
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
  | .inl ((), .inl false) => (1012593 / 1000000)
  | .inl ((), .inr (.inl (⟨3, _⟩, false))) => (52180011951 / 125000000000)
  | .inl ((), .inr (.inl (⟨4, _⟩, false))) => (160887842651 / 200000000000)
  | .inl ((), .inr (.inl (⟨5, _⟩, true))) => (160887842651 / 1000000000000)
  | .inl ((), .inr (.inr (.inl ⟨2, _⟩))) => (52180011951 / 125000000000)
  | .inl ((), .inr (.inr (.inl ⟨3, _⟩))) => (-965327055907 / 1000000000000)
  | .inl ((), .inr (.inr (.inl ⟨4, _⟩))) => (160887842651 / 1000000000000)
  | .inl ((), .inr (.inr (.inl ⟨5, _⟩))) => (-653941700133 / 1000000000000)
  | .inl ((), .inr (.inr (.inr ⟨0, _⟩))) => (1099434839957 / 250000000000)
  | .inl ((), .inr (.inr (.inr ⟨1, _⟩))) => (-3536176741973 / 500000000000)
  | .inl ((), .inr (.inr (.inr ⟨2, _⟩))) => (849183470091 / 200000000000)
  | .inl ((), .inr (.inr (.inr ⟨3, _⟩))) => (-3134692852941 / 1000000000000)
  | .inl ((), .inr (.inr (.inr ⟨4, _⟩))) => (909447926471 / 1000000000000)
  | .inl ((), .inr (.inr (.inr ⟨6, _⟩))) => (57696566239 / 250000000000)
  | .inl ((), .inr (.inr (.inr ⟨7, _⟩))) => (423155435177 / 1000000000000)
  | .inr (.inl ((), .inl (1, true))) => (2924413101 / 50000000000)
  | .inr (.inl ((), .inl (2, false))) => (2924413101 / 50000000000)
  | .inr (.inl ((), .inl (2, true))) => (974804367 / 10000000000)
  | .inr (.inl ((), .inl (3, false))) => (974804367 / 10000000000)
  | .inr (.inl ((), .inl (3, true))) => (11935891 / 312500000)
  | .inr (.inl ((), .inl (4, false))) => (11935891 / 312500000)
  | .inr (.inl ((), .inl (4, true))) => (66058498799 / 1000000000000)
  | .inr (.inl ((), .inl (5, false))) => (66058498799 / 1000000000000)
  | .inr (.inl ((), .inl (5, true))) => (73024410699 / 1000000000000)
  | .inr (.inl ((), .inl (6, false))) => (73024410699 / 1000000000000)
  | .inr (.inl ((), .inl (6, true))) => (7674052863 / 200000000000)
  | .inr (.inl ((), .inl (7, false))) => (7674052863 / 200000000000)
  | .inr (.inl ((), .inl (7, true))) => (2984371359 / 125000000000)
  | .inr (.inl ((), .inl (8, false))) => (2984371359 / 125000000000)
  | .inr (.inl ((), .inl (8, true))) => (9379677429 / 1000000000000)
  | .inr (.inl ((), .inl (9, false))) => (9379677429 / 1000000000000)
  | .inr (.inl ((), .inr (0, true))) => (52047040889 / 50000000000)
  | .inr (.inl ((), .inr (1, true))) => (52047040889 / 50000000000)
  | .inr (.inl ((), .inr (2, true))) => (52047040889 / 50000000000)
  | .inr (.inl ((), .inr (3, true))) => (52047040889 / 50000000000)
  | .inr (.inl ((), .inr (4, false))) => (369191117647 / 1000000000000)
  | .inr (.inl ((), .inr (4, true))) => (653941700133 / 1000000000000)
  | .inr (.inl ((), .inr (5, false))) => (369191117647 / 1000000000000)
  | .inr (.inl ((), .inr (5, true))) => (653941700133 / 1000000000000)
  | .inr (.inl ((), .inr (6, false))) => (369191117647 / 1000000000000)
  | .inr (.inl ((), .inr (6, true))) => (653941700133 / 1000000000000)
  | .inr (.inl ((), .inr (7, false))) => (1012593 / 1000000)
  | .inr (.inl ((), .inr (8, false))) => (1012593 / 1000000)
  | .inr (.inl ((), .inr (9, false))) => (1012593 / 1000000)
  | .inr (.inl ((), .inr (10, false))) => (1012593 / 1000000)
  | .inr (.inl ((), .inr (11, false))) => (1012593 / 1000000)
  | .inr (.inl ((), .inr (12, false))) => (1012593 / 1000000)
  | _ => 0

def certificate : UpperCertificate Row ℚ where
  multiplier := multipliers
  rowCap i := ((data.linearProblem.rows i).support (multipliers i)).getD 0
  residualBound := (137653 / 219299500000000000)

def bound : ℚ := (19326578660104470253547 / 19283005035000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : data.verifyTransportUpper certificate bound = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem payoff_pieces : ∀ h, (payout h).verifyPieces firstGrid.cell lastGrid.cell = true := by
  decide +kernel

theorem witness_gap :
    0 ≤ bound - (DufetelleMath.Examples.ArchivedSPXPrimal.August1545.Fixings23Memory.highLaw.price DufetelleMath.Examples.ArchivedSPXPrimal.August1545.Fixings23Memory.contract) ∧ bound - (DufetelleMath.Examples.ArchivedSPXPrimal.August1545.Fixings23Memory.highLaw.price DufetelleMath.Examples.ArchivedSPXPrimal.August1545.Fixings23Memory.contract) ≤ (1 / 100000 : ℚ) := by
  rw [DufetelleMath.Examples.ArchivedSPXPrimal.August1545.Fixings23Memory.high_price]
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
  | .inl ((), .inl false) => (-1012593 / 1000000)
  | .inl ((), .inr (.inl (⟨5, _⟩, true))) => (26379 / 20000)
  | .inl ((), .inr (.inl (⟨6, _⟩, false))) => (408434894721 / 500000000000)
  | .inl ((), .inr (.inr (.inl ⟨3, _⟩))) => (-26379 / 20000)
  | .inl ((), .inr (.inr (.inl ⟨4, _⟩))) => (1067909894721 / 500000000000)
  | .inl ((), .inr (.inr (.inl ⟨5, _⟩))) => (-408434894721 / 500000000000)
  | .inl ((), .inr (.inr (.inr ⟨1, _⟩))) => (-2990447727273 / 1000000000000)
  | .inl ((), .inr (.inr (.inr ⟨2, _⟩))) => (996815909091 / 250000000000)
  | .inl ((), .inr (.inr (.inr ⟨3, _⟩))) => (-1315797 / 1000000)
  | .inl ((), .inr (.inr (.inr ⟨4, _⟩))) => (1315797 / 1000000)
  | .inr (.inl ((), .inl (0, false))) => (500683 / 500000)
  | .inr (.inl ((), .inl (0, true))) => (139643272727 / 1000000000000)
  | .inr (.inl ((), .inl (1, false))) => (139643272727 / 1000000000000)
  | .inr (.inl ((), .inl (1, true))) => (63193 / 500000)
  | .inr (.inl ((), .inl (2, false))) => (14583 / 500000)
  | .inr (.inl ((), .inl (2, true))) => (14583 / 500000)
  | .inr (.inl ((), .inl (3, false))) => (14583 / 500000)
  | .inr (.inl ((), .inl (3, true))) => (14583 / 500000)
  | .inr (.inl ((), .inl (4, false))) => (14583 / 500000)
  | .inr (.inl ((), .inl (4, true))) => (14583 / 500000)
  | .inr (.inl ((), .inl (5, true))) => (14583 / 500000)
  | .inr (.inl ((), .inr (0, false))) => (-500683 / 500000)
  | .inr (.inl ((), .inr (1, false))) => (-500683 / 500000)
  | .inr (.inl ((), .inr (2, false))) => (-500683 / 500000)
  | .inr (.inl ((), .inr (3, false))) => (-500683 / 500000)
  | .inr (.inl ((), .inr (4, false))) => (-500683 / 500000)
  | .inr (.inl ((), .inr (5, false))) => (-1030859 / 1000000)
  | .inr (.inl ((), .inr (6, false))) => (-1030859 / 1000000)
  | .inr (.inl ((), .inr (7, false))) => (-1012593 / 1000000)
  | .inr (.inl ((), .inr (8, false))) => (-1012593 / 1000000)
  | .inr (.inl ((), .inr (9, false))) => (-1012593 / 1000000)
  | .inr (.inl ((), .inr (10, false))) => (-1012593 / 1000000)
  | .inr (.inl ((), .inr (11, false))) => (-1012593 / 1000000)
  | .inr (.inl ((), .inr (12, false))) => (-1012593 / 1000000)
  | _ => 0

def certificate : UpperCertificate Row ℚ where
  multiplier := multipliers
  rowCap i := ((data.linearProblem.rows i).support (multipliers i)).getD 0
  residualBound := (3 / 11000000000000)

def bound : ℚ := (-720039204507269436201 / 736503664531250000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : data.verifyTransportUpper certificate bound = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem payoff_pieces : ∀ h, (payout h).verifyPieces firstGrid.cell lastGrid.cell = true := by
  decide +kernel

theorem witness_gap :
    0 ≤ bound - (-DufetelleMath.Examples.ArchivedSPXPrimal.August1545.Fixings23Memory.lowLaw.price DufetelleMath.Examples.ArchivedSPXPrimal.August1545.Fixings23Memory.contract) ∧ bound - (-DufetelleMath.Examples.ArchivedSPXPrimal.August1545.Fixings23Memory.lowLaw.price DufetelleMath.Examples.ArchivedSPXPrimal.August1545.Fixings23Memory.contract) ≤ (1 / 100000 : ℚ) := by
  rw [DufetelleMath.Examples.ArchivedSPXPrimal.August1545.Fixings23Memory.low_price]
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
  | .inl ((), .inl false) => (408151 / 2500000000)
  | .inl ((), .inr (.inl (⟨4, _⟩, false))) => (15382814719 / 50000000000)
  | .inl ((), .inr (.inl (⟨5, _⟩, true))) => (15382814719 / 250000000000)
  | .inl ((), .inr (.inl (⟨6, _⟩, false))) => (606887298671 / 1000000000000)
  | .inl ((), .inr (.inr (.inl ⟨3, _⟩))) => (-46148444157 / 125000000000)
  | .inl ((), .inr (.inr (.inl ⟨4, _⟩))) => (334209278773 / 500000000000)
  | .inl ((), .inr (.inr (.inl ⟨5, _⟩))) => (-321108526127 / 200000000000)
  | .inl ((), .inr (.inr (.inl ⟨10, _⟩))) => (-8546008177 / 500000000000)
  | .inl ((), .inr (.inr (.inr ⟨0, _⟩))) => (326587733607 / 1000000000000)
  | .inl ((), .inr (.inr (.inr ⟨1, _⟩))) => (-311623399417 / 1000000000000)
  | .inl ((), .inr (.inr (.inr ⟨2, _⟩))) => (9680749267 / 31250000000)
  | .inl ((), .inr (.inr (.inr ⟨3, _⟩))) => (-205104196253 / 500000000000)
  | .inl ((), .inr (.inr (.inr ⟨4, _⟩))) => (34184032709 / 500000000000)
  | .inl ((), .inr (.inr (.inr ⟨5, _⟩))) => (162374155367 / 500000000000)
  | .inl ((), .inr (.inr (.inr ⟨6, _⟩))) => (249663832991 / 250000000000)
  | .inl ((), .inr (.inr (.inr ⟨10, _⟩))) => (8546008177 / 500000000000)
  | .inr (.inl (false, .inl (0, false))) => (1294756767019 / 1000000000000)
  | .inr (.inl (false, .inl (0, true))) => (2531074349 / 2500000000)
  | .inr (.inl (false, .inl (1, false))) => (2531074349 / 2500000000)
  | .inr (.inl (false, .inl (1, true))) => (2531074349 / 2500000000)
  | .inr (.inl (false, .inl (2, false))) => (1105306246871 / 1000000000000)
  | .inr (.inl (false, .inl (2, true))) => (109394487587 / 100000000000)
  | .inr (.inl (false, .inl (3, false))) => (109394487587 / 100000000000)
  | .inr (.inl (false, .inl (3, true))) => (133976081077 / 125000000000)
  | .inr (.inl (false, .inl (4, false))) => (133976081077 / 125000000000)
  | .inr (.inl (false, .inl (4, true))) => (1054099666813 / 1000000000000)
  | .inr (.inl (false, .inl (5, false))) => (549551053431 / 500000000000)
  | .inr (.inl (false, .inl (5, true))) => (1093235185043 / 1000000000000)
  | .inr (.inl (false, .inl (6, false))) => (1093235185043 / 1000000000000)
  | .inr (.inl (false, .inl (6, true))) => (1063900575949 / 1000000000000)
  | .inr (.inl (false, .inl (7, false))) => (1063900575949 / 1000000000000)
  | .inr (.inl (false, .inl (7, true))) => (517282983427 / 500000000000)
  | .inr (.inl (false, .inl (8, false))) => (517282983427 / 500000000000)
  | .inr (.inl (false, .inl (8, true))) => (2531074349 / 2500000000)
  | .inr (.inl (false, .inl (9, false))) => (2531074349 / 2500000000)
  | .inr (.inl (false, .inl (9, true))) => (2531074349 / 2500000000)
  | .inr (.inl (false, .inl (10, false))) => (2531074349 / 2500000000)
  | .inr (.inl (false, .inl (10, true))) => (2531074349 / 2500000000)
  | .inr (.inl (false, .inl (11, false))) => (2531074349 / 2500000000)
  | .inr (.inl (false, .inl (11, true))) => (2531074349 / 2500000000)
  | .inr (.inl (false, .inl (12, false))) => (2531074349 / 2500000000)
  | .inr (.inl (false, .inl (12, true))) => (2531074349 / 2500000000)
  | .inr (.inl (false, .inl (13, false))) => (2531074349 / 2500000000)
  | .inr (.inl (false, .inr (0, false))) => (-1294756767019 / 1000000000000)
  | .inr (.inl (false, .inr (0, true))) => (661701821349 / 500000000000)
  | .inr (.inl (false, .inr (1, false))) => (-1294756767019 / 1000000000000)
  | .inr (.inl (false, .inr (1, true))) => (661701821349 / 500000000000)
  | .inr (.inl (false, .inr (2, false))) => (-1294756767019 / 1000000000000)
  | .inr (.inl (false, .inr (2, true))) => (661701821349 / 500000000000)
  | .inr (.inl (false, .inr (3, false))) => (-1294756767019 / 1000000000000)
  | .inr (.inl (false, .inr (3, true))) => (661701821349 / 500000000000)
  | .inr (.inl (false, .inr (4, false))) => (-244425241507 / 250000000000)
  | .inr (.inl (false, .inr (4, true))) => (249663832991 / 250000000000)
  | .inr (.inl (false, .inr (5, false))) => (-244425241507 / 250000000000)
  | .inr (.inl (false, .inr (5, true))) => (249663832991 / 250000000000)
  | .inr (.inl (false, .inr (6, false))) => (-244425241507 / 250000000000)
  | .inr (.inl (false, .inr (6, true))) => (249663832991 / 250000000000)
  | .inr (.inl (false, .inr (7, false))) => (408151 / 2500000000)
  | .inr (.inl (false, .inr (8, false))) => (408151 / 2500000000)
  | .inr (.inl (false, .inr (9, false))) => (408151 / 2500000000)
  | .inr (.inl (false, .inr (10, false))) => (408151 / 2500000000)
  | .inr (.inl (false, .inr (11, false))) => (408151 / 2500000000)
  | .inr (.inl (false, .inr (12, false))) => (408151 / 2500000000)
  | .inr (.inl (true, .inl (0, false))) => (1500101661 / 200000000000)
  | .inr (.inl (true, .inl (0, true))) => (-106777777371 / 125000000000)
  | .inr (.inl (true, .inl (1, false))) => (-106777777371 / 125000000000)
  | .inr (.inl (true, .inl (1, true))) => (-173495898339 / 200000000000)
  | .inr (.inl (true, .inl (2, false))) => (-480177999483 / 500000000000)
  | .inr (.inl (true, .inl (2, true))) => (-957832809783 / 1000000000000)
  | .inr (.inl (true, .inl (3, false))) => (-957832809783 / 1000000000000)
  | .inr (.inl (true, .inl (3, true))) => (-192939898339 / 200000000000)
  | .inr (.inl (true, .inl (4, false))) => (-192939898339 / 200000000000)
  | .inr (.inl (true, .inl (4, true))) => (-192939898339 / 200000000000)
  | .inr (.inl (true, .inl (5, false))) => (-201940386349 / 200000000000)
  | .inr (.inl (true, .inl (5, true))) => (-1008262255377 / 1000000000000)
  | .inr (.inl (true, .inl (6, false))) => (-201955540837 / 200000000000)
  | .inr (.inl (true, .inl (6, true))) => (-1010156566387 / 1000000000000)
  | .inr (.inl (true, .inl (7, false))) => (-1010156566387 / 1000000000000)
  | .inr (.inl (true, .inl (7, true))) => (-1010535428589 / 1000000000000)
  | .inr (.inl (true, .inl (8, false))) => (-1010535428589 / 1000000000000)
  | .inr (.inl (true, .inl (8, true))) => (-126364286349 / 125000000000)
  | .inr (.inl (true, .inl (9, false))) => (-126364286349 / 125000000000)
  | .inr (.inl (true, .inl (9, true))) => (-505646576497 / 500000000000)
  | .inr (.inl (true, .inl (10, false))) => (-505646576497 / 500000000000)
  | .inr (.inl (true, .inl (10, true))) => (-252918003799 / 250000000000)
  | .inr (.inl (true, .inl (11, false))) => (-252918003799 / 250000000000)
  | .inr (.inl (true, .inl (11, true))) => (-506025438699 / 500000000000)
  | .inr (.inl (true, .inl (12, false))) => (-506025438699 / 500000000000)
  | .inr (.inl (true, .inl (12, true))) => (-2531074349 / 2500000000)
  | .inr (.inl (true, .inl (13, false))) => (-2531074349 / 2500000000)
  | .inr (.inl (true, .inr (0, false))) => (-1500101661 / 200000000000)
  | .inr (.inl (true, .inr (1, false))) => (-1500101661 / 200000000000)
  | .inr (.inl (true, .inr (2, false))) => (-1500101661 / 200000000000)
  | .inr (.inl (true, .inr (3, false))) => (-1500101661 / 200000000000)
  | .inr (.inl (true, .inr (4, false))) => (-7398701661 / 200000000000)
  | .inr (.inl (true, .inr (4, true))) => (8546008177 / 500000000000)
  | .inr (.inl (true, .inr (5, false))) => (-7398701661 / 200000000000)
  | .inr (.inl (true, .inr (5, true))) => (8546008177 / 500000000000)
  | .inr (.inl (true, .inr (6, false))) => (-7398701661 / 200000000000)
  | .inr (.inl (true, .inr (6, true))) => (8546008177 / 500000000000)
  | .inr (.inl (true, .inr (7, false))) => (-3745501661 / 200000000000)
  | .inr (.inl (true, .inr (7, true))) => (8546008177 / 500000000000)
  | .inr (.inl (true, .inr (8, false))) => (-3745501661 / 200000000000)
  | .inr (.inl (true, .inr (8, true))) => (8546008177 / 500000000000)
  | .inr (.inl (true, .inr (9, false))) => (-3745501661 / 200000000000)
  | .inr (.inl (true, .inr (9, true))) => (8546008177 / 500000000000)
  | .inr (.inl (true, .inr (10, false))) => (-3745501661 / 200000000000)
  | .inr (.inl (true, .inr (10, true))) => (8546008177 / 500000000000)
  | .inr (.inl (true, .inr (11, false))) => (-3745501661 / 200000000000)
  | .inr (.inl (true, .inr (11, true))) => (8546008177 / 500000000000)
  | _ => 0

def certificate : UpperCertificate Row ℚ where
  multiplier := multipliers
  rowCap i := ((data.linearProblem.rows i).support (multipliers i)).getD 0
  residualBound := (61949 / 62657000000000000)

def bound : ℚ := (28162661346983387071 / 1928300503500000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : data.verifyTransportUpper certificate bound = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem payoff_pieces : ∀ h, (payout h).verifyPieces firstGrid.cell lastGrid.cell = true := by
  decide +kernel

theorem witness_gap :
    0 ≤ bound - (DufetelleMath.Examples.ArchivedSPXPrimal.August1545.Fixings23Memory.pairLeft.price DufetelleMath.Examples.ArchivedSPXPrimal.August1545.Fixings23Memory.contract - DufetelleMath.Examples.ArchivedSPXPrimal.August1545.Fixings23Memory.pairRight.price DufetelleMath.Examples.ArchivedSPXPrimal.August1545.Fixings23Memory.contract) ∧ bound - (DufetelleMath.Examples.ArchivedSPXPrimal.August1545.Fixings23Memory.pairLeft.price DufetelleMath.Examples.ArchivedSPXPrimal.August1545.Fixings23Memory.contract - DufetelleMath.Examples.ArchivedSPXPrimal.August1545.Fixings23Memory.pairRight.price DufetelleMath.Examples.ArchivedSPXPrimal.August1545.Fixings23Memory.contract) ≤ (1 / 100000 : ℚ) := by
  rw [DufetelleMath.Examples.ArchivedSPXPrimal.August1545.Fixings23Memory.price_gap]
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

end DufetelleMath.Examples.ArchivedSPXDual.August1545
