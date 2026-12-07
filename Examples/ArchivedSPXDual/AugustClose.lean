import Examples.ArchivedSPXDual.Common
import Examples.ArchivedSPXPrimal.AugustClose

/-! SPX continuous upper certificates. Regenerate with `scripts/import_v13_spx_duals.py`. -/

namespace DufetelleMath.Examples.ArchivedSPXDual.AugustClose

open DufetelleMath.MeasureTheory DufetelleMath.MathematicalFinance DufetelleMath.Optimization

open DufetelleMath.Examples.ArchivedSPXPrimal

open DufetelleMath.Examples.ArchivedSPXPrimal.AugustClose

namespace Fixings01Autocall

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
  | .inl ((), .inl false) => (257829 / 250000)
  | .inl ((), .inr (.inl (⟨6, _⟩, true))) => (208029 / 312500)
  | .inl ((), .inr (.inr (.inl ⟨5, _⟩))) => (-430137 / 250000)
  | .inl ((), .inr (.inr (.inl ⟨6, _⟩))) => (208029 / 312500)
  | .inl ((), .inr (.inr (.inr ⟨0, _⟩))) => (11867121 / 1250000)
  | .inl ((), .inr (.inr (.inr ⟨1, _⟩))) => (-9229983 / 625000)
  | .inl ((), .inr (.inr (.inr ⟨2, _⟩))) => (1318569 / 312500)
  | .inl ((), .inr (.inr (.inr ⟨6, _⟩))) => (1318569 / 1250000)
  | .inr (.inl ((), .inl (2, false))) => (800037 / 6250000)
  | .inr (.inl ((), .inl (2, true))) => (29631 / 250000)
  | .inr (.inl ((), .inl (3, false))) => (29631 / 250000)
  | .inr (.inl ((), .inl (3, true))) => (29631 / 312500)
  | .inr (.inl ((), .inl (4, false))) => (29631 / 312500)
  | .inr (.inl ((), .inl (4, true))) => (88893 / 1250000)
  | .inr (.inl ((), .inl (5, false))) => (88893 / 1250000)
  | .inr (.inl ((), .inl (5, true))) => (29631 / 625000)
  | .inr (.inl ((), .inl (6, false))) => (29631 / 625000)
  | .inr (.inl ((), .inl (6, true))) => (29631 / 1250000)
  | .inr (.inl ((), .inl (7, false))) => (29631 / 1250000)
  | .inr (.inl ((), .inr (0, true))) => (1318569 / 1250000)
  | .inr (.inl ((), .inr (1, true))) => (1318569 / 1250000)
  | .inr (.inl ((), .inr (2, true))) => (1318569 / 1250000)
  | .inr (.inl ((), .inr (3, true))) => (1318569 / 1250000)
  | .inr (.inl ((), .inr (4, true))) => (1318569 / 1250000)
  | .inr (.inl ((), .inr (5, true))) => (1318569 / 1250000)
  | .inr (.inl ((), .inr (6, false))) => (257829 / 250000)
  | .inr (.inl ((), .inr (7, false))) => (257829 / 250000)
  | .inr (.inl ((), .inr (8, false))) => (257829 / 250000)
  | .inr (.inl ((), .inr (9, false))) => (257829 / 250000)
  | .inr (.inl ((), .inr (10, false))) => (257829 / 250000)
  | .inr (.inl ((), .inr (11, false))) => (257829 / 250000)
  | _ => 0

def certificate : UpperCertificate Row ℚ where
  multiplier := multipliers
  rowCap i := ((data.linearProblem.rows i).support (multipliers i)).getD 0
  residualBound := 0

def bound : ℚ := (9545395193 / 9164250000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : data.verifyTransportUpper certificate bound = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem payoff_pieces : ∀ h, (payout h).verifyPieces firstGrid.cell lastGrid.cell = true := by
  decide +kernel

theorem witness_gap :
    0 ≤ bound - (DufetelleMath.Examples.ArchivedSPXPrimal.AugustClose.Fixings01Autocall.highLaw.price DufetelleMath.Examples.ArchivedSPXPrimal.AugustClose.Fixings01Autocall.contract) ∧ bound - (DufetelleMath.Examples.ArchivedSPXPrimal.AugustClose.Fixings01Autocall.highLaw.price DufetelleMath.Examples.ArchivedSPXPrimal.AugustClose.Fixings01Autocall.contract) ≤ (1 / 100000 : ℚ) := by
  rw [DufetelleMath.Examples.ArchivedSPXPrimal.AugustClose.Fixings01Autocall.high_price]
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
  | .inl ((), .inl false) => (-257829 / 250000)
  | .inl ((), .inr (.inl (⟨5, _⟩, false))) => (785150688247 / 500000000000)
  | .inl ((), .inr (.inr (.inl ⟨4, _⟩))) => (785150688247 / 500000000000)
  | .inl ((), .inr (.inr (.inl ⟨5, _⟩))) => (-785150688247 / 500000000000)
  | .inl ((), .inr (.inr (.inr ⟨1, _⟩))) => (-6512931727273 / 1000000000000)
  | .inl ((), .inr (.inr (.inr ⟨2, _⟩))) => (1877961909091 / 250000000000)
  | .inr (.inl ((), .inl (0, false))) => (266679 / 250000)
  | .inr (.inl ((), .inl (0, true))) => (47813659091 / 250000000000)
  | .inr (.inl ((), .inl (1, false))) => (47813659091 / 250000000000)
  | .inr (.inl ((), .inl (1, true))) => (88893 / 500000)
  | .inr (.inl ((), .inr (0, false))) => (-266679 / 250000)
  | .inr (.inl ((), .inr (1, false))) => (-266679 / 250000)
  | .inr (.inl ((), .inr (2, false))) => (-266679 / 250000)
  | .inr (.inl ((), .inr (3, false))) => (-266679 / 250000)
  | .inr (.inl ((), .inr (4, false))) => (-266679 / 250000)
  | .inr (.inl ((), .inr (5, false))) => (-266679 / 250000)
  | .inr (.inl ((), .inr (6, false))) => (-257829 / 250000)
  | .inr (.inl ((), .inr (7, false))) => (-257829 / 250000)
  | .inr (.inl ((), .inr (8, false))) => (-257829 / 250000)
  | .inr (.inl ((), .inr (9, false))) => (-257829 / 250000)
  | .inr (.inl ((), .inr (10, false))) => (-257829 / 250000)
  | .inr (.inl ((), .inr (11, false))) => (-257829 / 250000)
  | _ => 0

def certificate : UpperCertificate Row ℚ where
  multiplier := multipliers
  rowCap i := ((data.linearProblem.rows i).support (multipliers i)).getD 0
  residualBound := (22191 / 62789000000000000)

def bound : ℚ := (-511462260653248906583 / 503487331593750000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : data.verifyTransportUpper certificate bound = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem payoff_pieces : ∀ h, (payout h).verifyPieces firstGrid.cell lastGrid.cell = true := by
  decide +kernel

theorem witness_gap :
    0 ≤ bound - (-DufetelleMath.Examples.ArchivedSPXPrimal.AugustClose.Fixings01Autocall.lowLaw.price DufetelleMath.Examples.ArchivedSPXPrimal.AugustClose.Fixings01Autocall.contract) ∧ bound - (-DufetelleMath.Examples.ArchivedSPXPrimal.AugustClose.Fixings01Autocall.lowLaw.price DufetelleMath.Examples.ArchivedSPXPrimal.AugustClose.Fixings01Autocall.contract) ≤ (1 / 100000 : ℚ) := by
  rw [DufetelleMath.Examples.ArchivedSPXPrimal.AugustClose.Fixings01Autocall.low_price]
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
  | .inl ((), .inr (.inr (.inl ⟨5, _⟩))) => (-871356677557 / 500000000000)
  | .inl ((), .inr (.inr (.inr ⟨5, _⟩))) => (1499238117617 / 1000000000000)
  | .inl ((), .inr (.inr (.inr ⟨6, _⟩))) => (243475237497 / 1000000000000)
  | .inr (.inl (false, .inl (0, false))) => (1693217425011 / 1000000000000)
  | .inr (.inl (false, .inl (0, true))) => (104134480947 / 100000000000)
  | .inr (.inl (false, .inl (1, false))) => (104134480947 / 100000000000)
  | .inr (.inl (false, .inl (1, true))) => (257829 / 250000)
  | .inr (.inl (false, .inl (2, false))) => (604551 / 500000)
  | .inr (.inl (false, .inl (2, true))) => (1193437036111 / 1000000000000)
  | .inr (.inl (false, .inl (3, false))) => (1193437036111 / 1000000000000)
  | .inr (.inl (false, .inl (3, true))) => (288568656597 / 250000000000)
  | .inr (.inl (false, .inl (4, false))) => (288568656597 / 250000000000)
  | .inr (.inl (false, .inl (4, true))) => (557556108333 / 500000000000)
  | .inr (.inl (false, .inl (5, false))) => (557556108333 / 500000000000)
  | .inr (.inl (false, .inl (5, true))) => (1075949806943 / 1000000000000)
  | .inr (.inl (false, .inl (6, false))) => (1075949806943 / 1000000000000)
  | .inr (.inl (false, .inl (6, true))) => (1036787397221 / 1000000000000)
  | .inr (.inl (false, .inl (7, false))) => (1036787397221 / 1000000000000)
  | .inr (.inl (false, .inl (7, true))) => (257829 / 250000)
  | .inr (.inl (false, .inl (8, false))) => (257829 / 250000)
  | .inr (.inl (false, .inl (8, true))) => (257829 / 250000)
  | .inr (.inl (false, .inl (9, false))) => (257829 / 250000)
  | .inr (.inl (false, .inl (9, true))) => (257829 / 250000)
  | .inr (.inl (false, .inl (10, false))) => (257829 / 250000)
  | .inr (.inl (false, .inl (10, true))) => (257829 / 250000)
  | .inr (.inl (false, .inl (11, false))) => (257829 / 250000)
  | .inr (.inl (false, .inl (11, true))) => (257829 / 250000)
  | .inr (.inl (false, .inl (12, false))) => (257829 / 250000)
  | .inr (.inl (false, .inr (0, false))) => (-1693217425011 / 1000000000000)
  | .inr (.inl (false, .inr (0, true))) => (871356677557 / 500000000000)
  | .inr (.inl (false, .inr (1, false))) => (-1693217425011 / 1000000000000)
  | .inr (.inl (false, .inr (1, true))) => (871356677557 / 500000000000)
  | .inr (.inl (false, .inr (2, false))) => (-1693217425011 / 1000000000000)
  | .inr (.inl (false, .inr (2, true))) => (871356677557 / 500000000000)
  | .inr (.inl (false, .inr (3, false))) => (-1693217425011 / 1000000000000)
  | .inr (.inl (false, .inr (3, true))) => (871356677557 / 500000000000)
  | .inr (.inl (false, .inr (4, false))) => (-1693217425011 / 1000000000000)
  | .inr (.inl (false, .inr (4, true))) => (871356677557 / 500000000000)
  | .inr (.inl (false, .inr (5, false))) => (-1693217425011 / 1000000000000)
  | .inr (.inl (false, .inr (5, true))) => (871356677557 / 500000000000)
  | .inr (.inl (true, .inl (0, false))) => (177 / 5000)
  | .inr (.inl (true, .inl (0, true))) => (-210015340909 / 250000000000)
  | .inr (.inl (true, .inl (1, false))) => (-210015340909 / 250000000000)
  | .inr (.inl (true, .inl (1, true))) => (-85353 / 100000)
  | .inr (.inl (true, .inl (2, false))) => (-257829 / 250000)
  | .inr (.inl (true, .inl (2, true))) => (-257829 / 250000)
  | .inr (.inl (true, .inl (3, false))) => (-257829 / 250000)
  | .inr (.inl (true, .inl (3, true))) => (-257829 / 250000)
  | .inr (.inl (true, .inl (4, false))) => (-257829 / 250000)
  | .inr (.inl (true, .inl (4, true))) => (-257829 / 250000)
  | .inr (.inl (true, .inl (5, false))) => (-257829 / 250000)
  | .inr (.inl (true, .inl (5, true))) => (-257829 / 250000)
  | .inr (.inl (true, .inl (6, false))) => (-257829 / 250000)
  | .inr (.inl (true, .inl (6, true))) => (-257829 / 250000)
  | .inr (.inl (true, .inl (7, false))) => (-257829 / 250000)
  | .inr (.inl (true, .inl (7, true))) => (-257829 / 250000)
  | .inr (.inl (true, .inl (8, false))) => (-257829 / 250000)
  | .inr (.inl (true, .inl (8, true))) => (-257829 / 250000)
  | .inr (.inl (true, .inl (9, false))) => (-257829 / 250000)
  | .inr (.inl (true, .inl (9, true))) => (-257829 / 250000)
  | .inr (.inl (true, .inl (10, false))) => (-257829 / 250000)
  | .inr (.inl (true, .inl (10, true))) => (-257829 / 250000)
  | .inr (.inl (true, .inl (11, false))) => (-257829 / 250000)
  | .inr (.inl (true, .inl (11, true))) => (-257829 / 250000)
  | .inr (.inl (true, .inl (12, false))) => (-257829 / 250000)
  | .inr (.inl (true, .inr (0, false))) => (-177 / 5000)
  | .inr (.inl (true, .inr (1, false))) => (-177 / 5000)
  | .inr (.inl (true, .inr (2, false))) => (-177 / 5000)
  | .inr (.inl (true, .inr (3, false))) => (-177 / 5000)
  | .inr (.inl (true, .inr (4, false))) => (-177 / 5000)
  | .inr (.inl (true, .inr (5, false))) => (-177 / 5000)
  | _ => 0

def certificate : UpperCertificate Row ℚ where
  multiplier := multipliers
  rowCap i := ((data.linearProblem.rows i).support (multipliers i)).getD 0
  residualBound := (3993 / 6278900000000000)

def bound : ℚ := (25583261256873764027 / 2416739191650000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : data.verifyTransportUpper certificate bound = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem payoff_pieces : ∀ h, (payout h).verifyPieces firstGrid.cell lastGrid.cell = true := by
  decide +kernel

theorem witness_gap :
    0 ≤ bound - (DufetelleMath.Examples.ArchivedSPXPrimal.AugustClose.Fixings01Autocall.pairLeft.price DufetelleMath.Examples.ArchivedSPXPrimal.AugustClose.Fixings01Autocall.contract - DufetelleMath.Examples.ArchivedSPXPrimal.AugustClose.Fixings01Autocall.pairRight.price DufetelleMath.Examples.ArchivedSPXPrimal.AugustClose.Fixings01Autocall.contract) ∧ bound - (DufetelleMath.Examples.ArchivedSPXPrimal.AugustClose.Fixings01Autocall.pairLeft.price DufetelleMath.Examples.ArchivedSPXPrimal.AugustClose.Fixings01Autocall.contract - DufetelleMath.Examples.ArchivedSPXPrimal.AugustClose.Fixings01Autocall.pairRight.price DufetelleMath.Examples.ArchivedSPXPrimal.AugustClose.Fixings01Autocall.contract) ≤ (1 / 100000 : ℚ) := by
  rw [DufetelleMath.Examples.ArchivedSPXPrimal.AugustClose.Fixings01Autocall.price_gap]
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
  | .inl ((), .inl false) => (2042799 / 2000000)
  | .inl ((), .inr (.inl (⟨4, _⟩, false))) => (567508925527 / 1000000000000)
  | .inl ((), .inr (.inl (⟨5, _⟩, true))) => (22700357021 / 200000000000)
  | .inl ((), .inr (.inl (⟨7, _⟩, true))) => (88090647439 / 125000000000)
  | .inl ((), .inr (.inr (.inl ⟨3, _⟩))) => (-85126338829 / 125000000000)
  | .inl ((), .inr (.inr (.inl ⟨4, _⟩))) => (22700357021 / 200000000000)
  | .inl ((), .inr (.inr (.inl ⟨5, _⟩))) => (-1211336636159 / 1000000000000)
  | .inl ((), .inr (.inr (.inl ⟨6, _⟩))) => (88090647439 / 125000000000)
  | .inl ((), .inr (.inr (.inr ⟨0, _⟩))) => (1180944054913 / 500000000000)
  | .inl ((), .inr (.inr (.inr ⟨1, _⟩))) => (-4015899393063 / 1000000000000)
  | .inl ((), .inr (.inr (.inr ⟨2, _⟩))) => (288317278139 / 100000000000)
  | .inl ((), .inr (.inr (.inr ⟨3, _⟩))) => (-2152976909601 / 1000000000000)
  | .inl ((), .inr (.inr (.inr ⟨4, _⟩))) => (417203954801 / 1000000000000)
  | .inl ((), .inr (.inr (.inr ⟨6, _⟩))) => (506611456647 / 1000000000000)
  | .inr (.inl ((), .inl (1, true))) => (31845935973 / 1000000000000)
  | .inr (.inl ((), .inl (2, false))) => (31845935973 / 1000000000000)
  | .inr (.inl ((), .inl (2, true))) => (26538279977 / 500000000000)
  | .inr (.inl ((), .inl (3, false))) => (26538279977 / 500000000000)
  | .inr (.inl ((), .inl (3, true))) => (15907471091 / 1000000000000)
  | .inr (.inl ((), .inl (4, false))) => (15907471091 / 1000000000000)
  | .inr (.inl ((), .inl (4, true))) => (7600986483 / 200000000000)
  | .inr (.inl ((), .inl (5, false))) => (7600986483 / 200000000000)
  | .inr (.inl ((), .inl (5, true))) => (43529297747 / 1000000000000)
  | .inr (.inl ((), .inl (6, false))) => (43529297747 / 1000000000000)
  | .inr (.inl ((), .inl (6, true))) => (4553847109 / 200000000000)
  | .inr (.inl ((), .inl (7, false))) => (4553847109 / 200000000000)
  | .inr (.inl ((), .inl (7, true))) => (11384617773 / 1000000000000)
  | .inr (.inl ((), .inl (8, false))) => (11384617773 / 1000000000000)
  | .inr (.inl ((), .inr (0, true))) => (537060191087 / 500000000000)
  | .inr (.inl ((), .inr (1, true))) => (537060191087 / 500000000000)
  | .inr (.inl ((), .inr (2, true))) => (537060191087 / 500000000000)
  | .inr (.inl ((), .inr (3, true))) => (537060191087 / 500000000000)
  | .inr (.inl ((), .inr (4, false))) => (534772700229 / 1000000000000)
  | .inr (.inl ((), .inr (4, true))) => (506611456647 / 1000000000000)
  | .inr (.inl ((), .inr (5, false))) => (534772700229 / 1000000000000)
  | .inr (.inl ((), .inr (5, true))) => (506611456647 / 1000000000000)
  | .inr (.inl ((), .inr (6, false))) => (534772700229 / 1000000000000)
  | .inr (.inl ((), .inr (6, true))) => (506611456647 / 1000000000000)
  | .inr (.inl ((), .inr (7, false))) => (2042799 / 2000000)
  | .inr (.inl ((), .inr (8, false))) => (2042799 / 2000000)
  | .inr (.inl ((), .inr (9, false))) => (2042799 / 2000000)
  | .inr (.inl ((), .inr (10, false))) => (2042799 / 2000000)
  | .inr (.inl ((), .inr (11, false))) => (2042799 / 2000000)
  | .inr (.inl ((), .inr (12, false))) => (2042799 / 2000000)
  | _ => 0

def certificate : UpperCertificate Row ℚ where
  multiplier := multipliers
  rowCap i := ((data.linearProblem.rows i).support (multipliers i)).getD 0
  residualBound := (242399 / 313945000000000000)

def bound : ℚ := (30934762933184056303921 / 30209239895625000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : data.verifyTransportUpper certificate bound = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem payoff_pieces : ∀ h, (payout h).verifyPieces firstGrid.cell lastGrid.cell = true := by
  decide +kernel

theorem witness_gap :
    0 ≤ bound - (DufetelleMath.Examples.ArchivedSPXPrimal.AugustClose.Fixings01Memory.highLaw.price DufetelleMath.Examples.ArchivedSPXPrimal.AugustClose.Fixings01Memory.contract) ∧ bound - (DufetelleMath.Examples.ArchivedSPXPrimal.AugustClose.Fixings01Memory.highLaw.price DufetelleMath.Examples.ArchivedSPXPrimal.AugustClose.Fixings01Memory.contract) ≤ (1 / 100000 : ℚ) := by
  rw [DufetelleMath.Examples.ArchivedSPXPrimal.AugustClose.Fixings01Memory.high_price]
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
  | .inl ((), .inl false) => (-2042799 / 2000000)
  | .inl ((), .inr (.inl (⟨5, _⟩, true))) => (329913 / 250000)
  | .inl ((), .inr (.inl (⟨6, _⟩, false))) => (1139178238693 / 1000000000000)
  | .inl ((), .inr (.inr (.inl ⟨3, _⟩))) => (-329913 / 250000)
  | .inl ((), .inr (.inr (.inl ⟨4, _⟩))) => (2458830238693 / 1000000000000)
  | .inl ((), .inr (.inr (.inl ⟨5, _⟩))) => (-1139178238693 / 1000000000000)
  | .inl ((), .inr (.inr (.inr ⟨1, _⟩))) => (-2996747727273 / 1000000000000)
  | .inl ((), .inr (.inr (.inr ⟨2, _⟩))) => (998915909091 / 250000000000)
  | .inl ((), .inr (.inr (.inr ⟨3, _⟩))) => (-1318569 / 1000000)
  | .inl ((), .inr (.inr (.inr ⟨4, _⟩))) => (1318569 / 1000000)
  | .inr (.inl ((), .inl (0, false))) => (1017331 / 1000000)
  | .inr (.inl ((), .inl (0, true))) => (35467409091 / 250000000000)
  | .inr (.inl ((), .inl (1, false))) => (35467409091 / 250000000000)
  | .inr (.inl ((), .inl (1, true))) => (128401 / 1000000)
  | .inr (.inl ((), .inl (2, false))) => (29631 / 1000000)
  | .inr (.inl ((), .inl (2, true))) => (29631 / 1000000)
  | .inr (.inl ((), .inl (3, false))) => (29631 / 1000000)
  | .inr (.inl ((), .inl (3, true))) => (29631 / 1000000)
  | .inr (.inl ((), .inl (4, false))) => (29631 / 1000000)
  | .inr (.inl ((), .inl (4, true))) => (29631 / 1000000)
  | .inr (.inl ((), .inr (0, false))) => (-1017331 / 1000000)
  | .inr (.inl ((), .inr (1, false))) => (-1017331 / 1000000)
  | .inr (.inl ((), .inr (2, false))) => (-1017331 / 1000000)
  | .inr (.inl ((), .inr (3, false))) => (-1017331 / 1000000)
  | .inr (.inl ((), .inr (4, false))) => (-1017331 / 1000000)
  | .inr (.inl ((), .inr (5, false))) => (-2094161 / 2000000)
  | .inr (.inl ((), .inr (6, false))) => (-2094161 / 2000000)
  | .inr (.inl ((), .inr (7, false))) => (-2042799 / 2000000)
  | .inr (.inl ((), .inr (8, false))) => (-2042799 / 2000000)
  | .inr (.inl ((), .inr (9, false))) => (-2042799 / 2000000)
  | .inr (.inl ((), .inr (10, false))) => (-2042799 / 2000000)
  | .inr (.inl ((), .inr (11, false))) => (-2042799 / 2000000)
  | .inr (.inl ((), .inr (12, false))) => (-2042799 / 2000000)
  | _ => 0

def certificate : UpperCertificate Row ℚ where
  multiplier := multipliers
  rowCap i := ((data.linearProblem.rows i).support (multipliers i)).getD 0
  residualBound := (22191 / 62789000000000000)

def bound : ℚ := (-4029169304885426886899 / 4027898652750000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : data.verifyTransportUpper certificate bound = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem payoff_pieces : ∀ h, (payout h).verifyPieces firstGrid.cell lastGrid.cell = true := by
  decide +kernel

theorem witness_gap :
    0 ≤ bound - (-DufetelleMath.Examples.ArchivedSPXPrimal.AugustClose.Fixings01Memory.lowLaw.price DufetelleMath.Examples.ArchivedSPXPrimal.AugustClose.Fixings01Memory.contract) ∧ bound - (-DufetelleMath.Examples.ArchivedSPXPrimal.AugustClose.Fixings01Memory.lowLaw.price DufetelleMath.Examples.ArchivedSPXPrimal.AugustClose.Fixings01Memory.contract) ≤ (1 / 100000 : ℚ) := by
  rw [DufetelleMath.Examples.ArchivedSPXPrimal.AugustClose.Fixings01Memory.low_price]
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
  | .inl ((), .inl false) => (-18353288547 / 1000000000000)
  | .inl ((), .inl true) => (260432027 / 15625000000)
  | .inl ((), .inr (.inl (⟨4, _⟩, false))) => (281961074567 / 500000000000)
  | .inl ((), .inr (.inl (⟨5, _⟩, true))) => (112784429827 / 1000000000000)
  | .inl ((), .inr (.inl (⟨12, _⟩, false))) => (260432027 / 15625000000)
  | .inl ((), .inr (.inr (.inl ⟨3, _⟩))) => (-676706578961 / 1000000000000)
  | .inl ((), .inr (.inr (.inl ⟨4, _⟩))) => (112784429827 / 1000000000000)
  | .inl ((), .inr (.inr (.inl ⟨5, _⟩))) => (-275961756653 / 250000000000)
  | .inl ((), .inr (.inr (.inr ⟨0, _⟩))) => (39347350569 / 500000000000)
  | .inl ((), .inr (.inr (.inr ⟨2, _⟩))) => (20075803909 / 40000000000)
  | .inl ((), .inr (.inr (.inr ⟨3, _⟩))) => (-716708938309 / 1000000000000)
  | .inl ((), .inr (.inr (.inr ⟨4, _⟩))) => (700041288581 / 1000000000000)
  | .inl ((), .inr (.inr (.inr ⟨5, _⟩))) => (949628080521 / 1000000000000)
  | .inl ((), .inr (.inr (.inr ⟨6, _⟩))) => (154218946091 / 1000000000000)
  | .inl ((), .inr (.inr (.inr ⟨10, _⟩))) => (260432027 / 15625000000)
  | .inr (.inl (false, .inl (0, false))) => (1630321611947 / 1000000000000)
  | .inr (.inl (false, .inl (0, true))) => (1029523215609 / 1000000000000)
  | .inr (.inl (false, .inl (1, false))) => (1029523215609 / 1000000000000)
  | .inr (.inl (false, .inl (1, true))) => (1021341223957 / 1000000000000)
  | .inr (.inl (false, .inl (2, false))) => (559525081679 / 500000000000)
  | .inr (.inl (false, .inl (2, true))) => (551954518807 / 500000000000)
  | .inr (.inl (false, .inl (3, false))) => (551954518807 / 500000000000)
  | .inr (.inl (false, .inl (3, true))) => (1069593091921 / 1000000000000)
  | .inr (.inl (false, .inl (4, false))) => (1069593091921 / 1000000000000)
  | .inr (.inl (false, .inl (4, true))) => (131218561621 / 125000000000)
  | .inr (.inl (false, .inl (5, false))) => (1095035971769 / 1000000000000)
  | .inr (.inl (false, .inl (5, true))) => (543732704449 / 500000000000)
  | .inr (.inl (false, .inl (6, false))) => (543732704449 / 500000000000)
  | .inr (.inl (false, .inl (6, true))) => (1049612594539 / 1000000000000)
  | .inr (.inl (false, .inl (7, false))) => (1049612594539 / 1000000000000)
  | .inr (.inl (false, .inl (7, true))) => (128100855731 / 125000000000)
  | .inr (.inl (false, .inl (8, false))) => (128100855731 / 125000000000)
  | .inr (.inl (false, .inl (8, true))) => (1021341223957 / 1000000000000)
  | .inr (.inl (false, .inl (9, false))) => (1021341223957 / 1000000000000)
  | .inr (.inl (false, .inl (9, true))) => (1021341223957 / 1000000000000)
  | .inr (.inl (false, .inl (10, false))) => (1021341223957 / 1000000000000)
  | .inr (.inl (false, .inl (10, true))) => (1021341223957 / 1000000000000)
  | .inr (.inl (false, .inl (11, false))) => (1021341223957 / 1000000000000)
  | .inr (.inl (false, .inl (11, true))) => (1021341223957 / 1000000000000)
  | .inr (.inl (false, .inl (12, false))) => (1021341223957 / 1000000000000)
  | .inr (.inl (false, .inl (12, true))) => (1021341223957 / 1000000000000)
  | .inr (.inl (false, .inl (13, false))) => (1021341223957 / 1000000000000)
  | .inr (.inl (false, .inr (0, false))) => (-1630321611947 / 1000000000000)
  | .inr (.inl (false, .inr (0, true))) => (67377473019 / 40000000000)
  | .inr (.inl (false, .inr (1, false))) => (-1630321611947 / 1000000000000)
  | .inr (.inl (false, .inr (1, true))) => (67377473019 / 40000000000)
  | .inr (.inl (false, .inr (2, false))) => (-1630321611947 / 1000000000000)
  | .inr (.inl (false, .inr (2, true))) => (67377473019 / 40000000000)
  | .inr (.inl (false, .inr (3, false))) => (-1630321611947 / 1000000000000)
  | .inr (.inl (false, .inr (3, true))) => (67377473019 / 40000000000)
  | .inr (.inl (false, .inr (4, false))) => (-534589644123 / 500000000000)
  | .inr (.inl (false, .inr (4, true))) => (275961756653 / 250000000000)
  | .inr (.inl (false, .inr (5, false))) => (-534589644123 / 500000000000)
  | .inr (.inl (false, .inr (5, true))) => (275961756653 / 250000000000)
  | .inr (.inl (false, .inr (6, false))) => (-534589644123 / 500000000000)
  | .inr (.inl (false, .inr (6, true))) => (275961756653 / 250000000000)
  | .inr (.inl (false, .inr (7, false))) => (58276043 / 1000000000000)
  | .inr (.inl (false, .inr (8, false))) => (58276043 / 1000000000000)
  | .inr (.inl (false, .inr (9, false))) => (58276043 / 1000000000000)
  | .inr (.inl (false, .inr (10, false))) => (58276043 / 1000000000000)
  | .inr (.inl (false, .inr (11, false))) => (58276043 / 1000000000000)
  | .inr (.inl (false, .inr (12, false))) => (58276043 / 1000000000000)
  | .inr (.inl (true, .inl (0, false))) => (1434306459 / 100000000000)
  | .inr (.inl (true, .inl (0, true))) => (-861118299047 / 1000000000000)
  | .inr (.inl (true, .inl (1, false))) => (-861118299047 / 1000000000000)
  | .inr (.inl (true, .inl (1, true))) => (-87458693541 / 100000000000)
  | .inr (.inl (true, .inl (2, false))) => (-972295874811 / 1000000000000)
  | .inr (.inl (true, .inl (2, true))) => (-485794250539 / 500000000000)
  | .inr (.inl (true, .inl (3, false))) => (-485794250539 / 500000000000)
  | .inr (.inl (true, .inl (3, true))) => (-97335693541 / 100000000000)
  | .inr (.inl (true, .inl (4, false))) => (-97335693541 / 100000000000)
  | .inr (.inl (true, .inl (4, true))) => (-97335693541 / 100000000000)
  | .inr (.inl (true, .inl (5, false))) => (-1018644414211 / 1000000000000)
  | .inr (.inl (true, .inl (5, true))) => (-1018719325593 / 1000000000000)
  | .inr (.inl (true, .inl (6, false))) => (-508017500539 / 500000000000)
  | .inr (.inl (true, .inl (6, true))) => (-509546941251 / 500000000000)
  | .inr (.inl (true, .inl (7, false))) => (-509546941251 / 500000000000)
  | .inr (.inl (true, .inl (7, true))) => (-1019468439411 / 1000000000000)
  | .inr (.inl (true, .inl (8, false))) => (-1019468439411 / 1000000000000)
  | .inr (.inl (true, .inl (8, true))) => (-1019842996321 / 1000000000000)
  | .inr (.inl (true, .inl (9, false))) => (-1019842996321 / 1000000000000)
  | .inr (.inl (true, .inl (9, true))) => (-102021755323 / 100000000000)
  | .inr (.inl (true, .inl (10, false))) => (-102021755323 / 100000000000)
  | .inr (.inl (true, .inl (10, true))) => (-1020592110139 / 1000000000000)
  | .inr (.inl (true, .inl (11, false))) => (-1020592110139 / 1000000000000)
  | .inr (.inl (true, .inl (11, true))) => (-127620833381 / 125000000000)
  | .inr (.inl (true, .inl (12, false))) => (-127620833381 / 125000000000)
  | .inr (.inl (true, .inl (12, true))) => (-1021341223957 / 1000000000000)
  | .inr (.inl (true, .inl (13, false))) => (-1021341223957 / 1000000000000)
  | .inr (.inl (true, .inr (0, false))) => (-1434306459 / 100000000000)
  | .inr (.inl (true, .inr (1, false))) => (-1434306459 / 100000000000)
  | .inr (.inl (true, .inr (2, false))) => (-1434306459 / 100000000000)
  | .inr (.inl (true, .inr (3, false))) => (-1434306459 / 100000000000)
  | .inr (.inl (true, .inr (4, false))) => (-4409256459 / 100000000000)
  | .inr (.inl (true, .inr (4, true))) => (260432027 / 15625000000)
  | .inr (.inl (true, .inr (5, false))) => (-4409256459 / 100000000000)
  | .inr (.inl (true, .inr (5, true))) => (260432027 / 15625000000)
  | .inr (.inl (true, .inr (6, false))) => (-4409256459 / 100000000000)
  | .inr (.inl (true, .inr (6, true))) => (260432027 / 15625000000)
  | .inr (.inl (true, .inr (7, false))) => (-1841156459 / 100000000000)
  | .inr (.inl (true, .inr (7, true))) => (260432027 / 15625000000)
  | .inr (.inl (true, .inr (8, false))) => (-1841156459 / 100000000000)
  | .inr (.inl (true, .inr (8, true))) => (260432027 / 15625000000)
  | .inr (.inl (true, .inr (9, false))) => (-1841156459 / 100000000000)
  | .inr (.inl (true, .inr (9, true))) => (260432027 / 15625000000)
  | .inr (.inl (true, .inr (10, false))) => (-1841156459 / 100000000000)
  | .inr (.inl (true, .inr (10, true))) => (260432027 / 15625000000)
  | .inr (.inl (true, .inr (11, false))) => (-1841156459 / 100000000000)
  | .inr (.inl (true, .inr (11, true))) => (260432027 / 15625000000)
  | _ => 0

def certificate : UpperCertificate Row ℚ where
  multiplier := multipliers
  rowCap i := ((data.linearProblem.rows i).support (multipliers i)).getD 0
  residualBound := (1 / 1000000000000)

def bound : ℚ := (114450588346739311231 / 10741063074000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : data.verifyTransportUpper certificate bound = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem payoff_pieces : ∀ h, (payout h).verifyPieces firstGrid.cell lastGrid.cell = true := by
  decide +kernel

theorem witness_gap :
    0 ≤ bound - (DufetelleMath.Examples.ArchivedSPXPrimal.AugustClose.Fixings01Memory.pairLeft.price DufetelleMath.Examples.ArchivedSPXPrimal.AugustClose.Fixings01Memory.contract - DufetelleMath.Examples.ArchivedSPXPrimal.AugustClose.Fixings01Memory.pairRight.price DufetelleMath.Examples.ArchivedSPXPrimal.AugustClose.Fixings01Memory.contract) ∧ bound - (DufetelleMath.Examples.ArchivedSPXPrimal.AugustClose.Fixings01Memory.pairLeft.price DufetelleMath.Examples.ArchivedSPXPrimal.AugustClose.Fixings01Memory.contract - DufetelleMath.Examples.ArchivedSPXPrimal.AugustClose.Fixings01Memory.pairRight.price DufetelleMath.Examples.ArchivedSPXPrimal.AugustClose.Fixings01Memory.contract) ≤ (1 / 100000 : ℚ) := by
  rw [DufetelleMath.Examples.ArchivedSPXPrimal.AugustClose.Fixings01Memory.price_gap]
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
  | .inl ((), .inl false) => (257829 / 250000)
  | .inl ((), .inr (.inl (⟨6, _⟩, true))) => (47214 / 78125)
  | .inl ((), .inr (.inr (.inl ⟨5, _⟩))) => (-8289 / 5000)
  | .inl ((), .inr (.inr (.inl ⟨6, _⟩))) => (47214 / 78125)
  | .inl ((), .inr (.inr (.inr ⟨0, _⟩))) => (5925717 / 625000)
  | .inl ((), .inr (.inr (.inr ⟨1, _⟩))) => (-4608891 / 312500)
  | .inl ((), .inr (.inr (.inr ⟨2, _⟩))) => (658413 / 156250)
  | .inl ((), .inr (.inr (.inr ⟨6, _⟩))) => (658413 / 625000)
  | .inr (.inl ((), .inl (2, false))) => (1592703 / 12500000)
  | .inr (.inl ((), .inl (2, true))) => (58989 / 500000)
  | .inr (.inl ((), .inl (3, false))) => (58989 / 500000)
  | .inr (.inl ((), .inl (3, true))) => (58989 / 625000)
  | .inr (.inl ((), .inl (4, false))) => (58989 / 625000)
  | .inr (.inl ((), .inl (4, true))) => (176967 / 2500000)
  | .inr (.inl ((), .inl (5, false))) => (176967 / 2500000)
  | .inr (.inl ((), .inl (5, true))) => (58989 / 1250000)
  | .inr (.inl ((), .inl (6, false))) => (58989 / 1250000)
  | .inr (.inl ((), .inl (6, true))) => (58989 / 2500000)
  | .inr (.inl ((), .inl (7, false))) => (58989 / 2500000)
  | .inr (.inl ((), .inr (0, true))) => (658413 / 625000)
  | .inr (.inl ((), .inr (1, true))) => (658413 / 625000)
  | .inr (.inl ((), .inr (2, true))) => (658413 / 625000)
  | .inr (.inl ((), .inr (3, true))) => (658413 / 625000)
  | .inr (.inl ((), .inr (4, true))) => (658413 / 625000)
  | .inr (.inl ((), .inr (5, true))) => (658413 / 625000)
  | .inr (.inl ((), .inr (6, false))) => (257829 / 250000)
  | .inr (.inl ((), .inr (7, false))) => (257829 / 250000)
  | .inr (.inl ((), .inr (8, false))) => (257829 / 250000)
  | .inr (.inl ((), .inr (9, false))) => (257829 / 250000)
  | .inr (.inl ((), .inr (10, false))) => (257829 / 250000)
  | .inr (.inl ((), .inr (11, false))) => (257829 / 250000)
  | _ => 0

def certificate : UpperCertificate Row ℚ where
  multiplier := multipliers
  rowCap i := ((data.linearProblem.rows i).support (multipliers i)).getD 0
  residualBound := 0

def bound : ℚ := (3174062737 / 3054750000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : data.verifyTransportUpper certificate bound = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem payoff_pieces : ∀ h, (payout h).verifyPieces firstGrid.cell lastGrid.cell = true := by
  decide +kernel

theorem witness_gap :
    0 ≤ bound - (DufetelleMath.Examples.ArchivedSPXPrimal.AugustClose.Fixings02Autocall.highLaw.price DufetelleMath.Examples.ArchivedSPXPrimal.AugustClose.Fixings02Autocall.contract) ∧ bound - (DufetelleMath.Examples.ArchivedSPXPrimal.AugustClose.Fixings02Autocall.highLaw.price DufetelleMath.Examples.ArchivedSPXPrimal.AugustClose.Fixings02Autocall.contract) ≤ (1 / 100000 : ℚ) := by
  rw [DufetelleMath.Examples.ArchivedSPXPrimal.AugustClose.Fixings02Autocall.high_price]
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
  | .inl ((), .inl false) => (-257829 / 250000)
  | .inl ((), .inr (.inl (⟨5, _⟩, false))) => (676161126607 / 500000000000)
  | .inl ((), .inr (.inr (.inl ⟨4, _⟩))) => (676161126607 / 500000000000)
  | .inl ((), .inr (.inr (.inl ⟨5, _⟩))) => (-676161126607 / 500000000000)
  | .inl ((), .inr (.inr (.inr ⟨1, _⟩))) => (-1626080590909 / 250000000000)
  | .inl ((), .inr (.inr (.inr ⟨2, _⟩))) => (3750958909091 / 500000000000)
  | .inr (.inl ((), .inl (0, false))) => (530901 / 500000)
  | .inr (.inl ((), .inl (0, true))) => (190373590909 / 1000000000000)
  | .inr (.inl ((), .inl (1, false))) => (190373590909 / 1000000000000)
  | .inr (.inl ((), .inl (1, true))) => (176967 / 1000000)
  | .inr (.inl ((), .inr (0, false))) => (-530901 / 500000)
  | .inr (.inl ((), .inr (1, false))) => (-530901 / 500000)
  | .inr (.inl ((), .inr (2, false))) => (-530901 / 500000)
  | .inr (.inl ((), .inr (3, false))) => (-530901 / 500000)
  | .inr (.inl ((), .inr (4, false))) => (-530901 / 500000)
  | .inr (.inl ((), .inr (5, false))) => (-530901 / 500000)
  | .inr (.inl ((), .inr (6, false))) => (-257829 / 250000)
  | .inr (.inl ((), .inr (7, false))) => (-257829 / 250000)
  | .inr (.inl ((), .inr (8, false))) => (-257829 / 250000)
  | .inr (.inl ((), .inr (9, false))) => (-257829 / 250000)
  | .inr (.inl ((), .inr (10, false))) => (-257829 / 250000)
  | .inr (.inl ((), .inr (11, false))) => (-257829 / 250000)
  | _ => 0

def certificate : UpperCertificate Row ℚ where
  multiplier := multipliers
  rowCap i := ((data.linearProblem.rows i).support (multipliers i)).getD 0
  residualBound := (1 / 11000000000000)

def bound : ℚ := (-303800753506005790057 / 301008955500000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : data.verifyTransportUpper certificate bound = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem payoff_pieces : ∀ h, (payout h).verifyPieces firstGrid.cell lastGrid.cell = true := by
  decide +kernel

theorem witness_gap :
    0 ≤ bound - (-DufetelleMath.Examples.ArchivedSPXPrimal.AugustClose.Fixings02Autocall.lowLaw.price DufetelleMath.Examples.ArchivedSPXPrimal.AugustClose.Fixings02Autocall.contract) ∧ bound - (-DufetelleMath.Examples.ArchivedSPXPrimal.AugustClose.Fixings02Autocall.lowLaw.price DufetelleMath.Examples.ArchivedSPXPrimal.AugustClose.Fixings02Autocall.contract) ≤ (1 / 100000 : ℚ) := by
  rw [DufetelleMath.Examples.ArchivedSPXPrimal.AugustClose.Fixings02Autocall.low_price]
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
  | .inl ((), .inr (.inr (.inl ⟨5, _⟩))) => (-804060319749 / 500000000000)
  | .inl ((), .inr (.inr (.inr ⟨0, _⟩))) => (610525184953 / 1000000000000)
  | .inl ((), .inr (.inr (.inr ⟨1, _⟩))) => (-610525184953 / 500000000000)
  | .inl ((), .inr (.inr (.inr ⟨2, _⟩))) => (610525184953 / 1000000000000)
  | .inl ((), .inr (.inr (.inr ⟨5, _⟩))) => (1149210564263 / 1000000000000)
  | .inl ((), .inr (.inr (.inr ⟨6, _⟩))) => (91782015047 / 200000000000)
  | .inr (.inl (false, .inl (0, false))) => (312925472409 / 200000000000)
  | .inr (.inl (false, .inl (0, true))) => (257829 / 250000)
  | .inr (.inl (false, .inl (1, false))) => (257829 / 250000)
  | .inr (.inl (false, .inl (1, true))) => (257829 / 250000)
  | .inr (.inl (false, .inl (2, false))) => (240015641963 / 200000000000)
  | .inr (.inl (false, .inl (2, true))) => (592835311209 / 500000000000)
  | .inr (.inl (false, .inl (3, false))) => (592835311209 / 500000000000)
  | .inr (.inl (false, .inl (3, true))) => (143706456741 / 125000000000)
  | .inr (.inl (false, .inl (4, false))) => (143706456741 / 125000000000)
  | .inr (.inl (false, .inl (4, true))) => (1113632685437 / 1000000000000)
  | .inr (.inl (false, .inl (5, false))) => (1113632685437 / 1000000000000)
  | .inr (.inl (false, .inl (5, true))) => (538806858473 / 500000000000)
  | .inr (.inl (false, .inl (6, false))) => (538806858473 / 500000000000)
  | .inr (.inl (false, .inl (6, true))) => (130199343557 / 125000000000)
  | .inr (.inl (false, .inl (7, false))) => (130199343557 / 125000000000)
  | .inr (.inl (false, .inl (7, true))) => (257829 / 250000)
  | .inr (.inl (false, .inl (8, false))) => (257829 / 250000)
  | .inr (.inl (false, .inl (8, true))) => (257829 / 250000)
  | .inr (.inl (false, .inl (9, false))) => (257829 / 250000)
  | .inr (.inl (false, .inl (9, true))) => (257829 / 250000)
  | .inr (.inl (false, .inl (10, false))) => (257829 / 250000)
  | .inr (.inl (false, .inl (10, true))) => (257829 / 250000)
  | .inr (.inl (false, .inl (11, false))) => (257829 / 250000)
  | .inr (.inl (false, .inl (11, true))) => (257829 / 250000)
  | .inr (.inl (false, .inl (12, false))) => (257829 / 250000)
  | .inr (.inl (false, .inr (0, false))) => (-312925472409 / 200000000000)
  | .inr (.inl (false, .inr (0, true))) => (804060319749 / 500000000000)
  | .inr (.inl (false, .inr (1, false))) => (-312925472409 / 200000000000)
  | .inr (.inl (false, .inr (1, true))) => (804060319749 / 500000000000)
  | .inr (.inl (false, .inr (2, false))) => (-312925472409 / 200000000000)
  | .inr (.inl (false, .inr (2, true))) => (804060319749 / 500000000000)
  | .inr (.inl (false, .inr (3, false))) => (-312925472409 / 200000000000)
  | .inr (.inl (false, .inr (3, true))) => (804060319749 / 500000000000)
  | .inr (.inl (false, .inr (4, false))) => (-312925472409 / 200000000000)
  | .inr (.inl (false, .inr (4, true))) => (804060319749 / 500000000000)
  | .inr (.inl (false, .inr (5, false))) => (-312925472409 / 200000000000)
  | .inr (.inl (false, .inr (5, true))) => (804060319749 / 500000000000)
  | .inr (.inl (true, .inl (0, false))) => (15243 / 500000)
  | .inr (.inl (true, .inl (0, true))) => (-840942409091 / 1000000000000)
  | .inr (.inl (true, .inl (1, false))) => (-840942409091 / 1000000000000)
  | .inr (.inl (true, .inl (1, true))) => (-854349 / 1000000)
  | .inr (.inl (true, .inl (2, false))) => (-204622241963 / 200000000000)
  | .inr (.inl (true, .inl (2, true))) => (-1017641349691 / 1000000000000)
  | .inr (.inl (true, .inl (3, false))) => (-1017641349691 / 1000000000000)
  | .inr (.inl (true, .inl (3, true))) => (-257829 / 250000)
  | .inr (.inl (true, .inl (4, false))) => (-257829 / 250000)
  | .inr (.inl (true, .inl (4, true))) => (-257829 / 250000)
  | .inr (.inl (true, .inl (5, false))) => (-257829 / 250000)
  | .inr (.inl (true, .inl (5, true))) => (-257829 / 250000)
  | .inr (.inl (true, .inl (6, false))) => (-257829 / 250000)
  | .inr (.inl (true, .inl (6, true))) => (-257829 / 250000)
  | .inr (.inl (true, .inl (7, false))) => (-257829 / 250000)
  | .inr (.inl (true, .inl (7, true))) => (-257829 / 250000)
  | .inr (.inl (true, .inl (8, false))) => (-257829 / 250000)
  | .inr (.inl (true, .inl (8, true))) => (-257829 / 250000)
  | .inr (.inl (true, .inl (9, false))) => (-257829 / 250000)
  | .inr (.inl (true, .inl (9, true))) => (-257829 / 250000)
  | .inr (.inl (true, .inl (10, false))) => (-257829 / 250000)
  | .inr (.inl (true, .inl (10, true))) => (-257829 / 250000)
  | .inr (.inl (true, .inl (11, false))) => (-257829 / 250000)
  | .inr (.inl (true, .inl (11, true))) => (-257829 / 250000)
  | .inr (.inl (true, .inl (12, false))) => (-257829 / 250000)
  | .inr (.inl (true, .inr (0, false))) => (-15243 / 500000)
  | .inr (.inl (true, .inr (1, false))) => (-15243 / 500000)
  | .inr (.inl (true, .inr (2, false))) => (-15243 / 500000)
  | .inr (.inl (true, .inr (3, false))) => (-15243 / 500000)
  | .inr (.inl (true, .inr (4, false))) => (-15243 / 500000)
  | .inr (.inl (true, .inr (5, false))) => (-15243 / 500000)
  | _ => 0

def certificate : UpperCertificate Row ℚ where
  multiplier := multipliers
  rowCap i := ((data.linearProblem.rows i).support (multipliers i)).getD 0
  residualBound := (18477 / 20902000000000000)

def bound : ℚ := (24139173199217653861 / 1340858074500000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : data.verifyTransportUpper certificate bound = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem payoff_pieces : ∀ h, (payout h).verifyPieces firstGrid.cell lastGrid.cell = true := by
  decide +kernel

theorem witness_gap :
    0 ≤ bound - (DufetelleMath.Examples.ArchivedSPXPrimal.AugustClose.Fixings02Autocall.pairLeft.price DufetelleMath.Examples.ArchivedSPXPrimal.AugustClose.Fixings02Autocall.contract - DufetelleMath.Examples.ArchivedSPXPrimal.AugustClose.Fixings02Autocall.pairRight.price DufetelleMath.Examples.ArchivedSPXPrimal.AugustClose.Fixings02Autocall.contract) ∧ bound - (DufetelleMath.Examples.ArchivedSPXPrimal.AugustClose.Fixings02Autocall.pairLeft.price DufetelleMath.Examples.ArchivedSPXPrimal.AugustClose.Fixings02Autocall.contract - DufetelleMath.Examples.ArchivedSPXPrimal.AugustClose.Fixings02Autocall.pairRight.price DufetelleMath.Examples.ArchivedSPXPrimal.AugustClose.Fixings02Autocall.contract) ≤ (1 / 100000 : ℚ) := by
  rw [DufetelleMath.Examples.ArchivedSPXPrimal.AugustClose.Fixings02Autocall.price_gap]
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
  | .inl ((), .inl false) => (2042799 / 2000000)
  | .inl ((), .inr (.inl (⟨4, _⟩, false))) => (268748701187 / 500000000000)
  | .inl ((), .inr (.inl (⟨5, _⟩, true))) => (4299979219 / 40000000000)
  | .inl ((), .inr (.inl (⟨7, _⟩, true))) => (276888266323 / 500000000000)
  | .inl ((), .inr (.inr (.inl ⟨3, _⟩))) => (-644996882849 / 1000000000000)
  | .inl ((), .inr (.inr (.inl ⟨4, _⟩))) => (4299979219 / 40000000000)
  | .inl ((), .inr (.inr (.inl ⟨5, _⟩))) => (-1085468285223 / 1000000000000)
  | .inl ((), .inr (.inr (.inl ⟨6, _⟩))) => (276888266323 / 500000000000)
  | .inl ((), .inr (.inr (.inr ⟨0, _⟩))) => (647628943299 / 250000000000)
  | .inl ((), .inr (.inr (.inr ⟨1, _⟩))) => (-4371090536083 / 1000000000000)
  | .inl ((), .inr (.inr (.inr ⟨2, _⟩))) => (153141507689 / 50000000000)
  | .inl ((), .inr (.inr (.inr ⟨3, _⟩))) => (-1155534143471 / 500000000000)
  | .inl ((), .inr (.inr (.inr ⟨4, _⟩))) => (497121143471 / 1000000000000)
  | .inl ((), .inr (.inr (.inr ⟨6, _⟩))) => (531691752577 / 1000000000000)
  | .inr (.inl ((), .inl (1, true))) => (3481369633 / 100000000000)
  | .inr (.inl ((), .inl (2, false))) => (3481369633 / 100000000000)
  | .inr (.inl ((), .inl (2, true))) => (58022827217 / 1000000000000)
  | .inr (.inl ((), .inl (3, false))) => (58022827217 / 1000000000000)
  | .inr (.inl ((), .inl (3, true))) => (3628240197 / 200000000000)
  | .inr (.inl ((), .inl (4, false))) => (3628240197 / 200000000000)
  | .inr (.inl ((), .inl (4, true))) => (20558673063 / 500000000000)
  | .inr (.inl ((), .inl (5, false))) => (20558673063 / 500000000000)
  | .inr (.inl ((), .inl (5, true))) => (46861382411 / 1000000000000)
  | .inr (.inl ((), .inl (6, false))) => (46861382411 / 1000000000000)
  | .inr (.inl ((), .inl (6, true))) => (23817850493 / 1000000000000)
  | .inr (.inl ((), .inl (7, false))) => (23817850493 / 1000000000000)
  | .inr (.inl ((), .inl (7, true))) => (5954462623 / 500000000000)
  | .inr (.inl ((), .inl (8, false))) => (5954462623 / 500000000000)
  | .inr (.inl ((), .inr (0, true))) => (133648644369 / 125000000000)
  | .inr (.inl ((), .inr (1, true))) => (133648644369 / 125000000000)
  | .inr (.inl ((), .inr (2, true))) => (133648644369 / 125000000000)
  | .inr (.inl ((), .inr (3, true))) => (133648644369 / 125000000000)
  | .inr (.inl ((), .inr (4, false))) => (126623090979 / 250000000000)
  | .inr (.inl ((), .inr (4, true))) => (531691752577 / 1000000000000)
  | .inr (.inl ((), .inr (5, false))) => (126623090979 / 250000000000)
  | .inr (.inl ((), .inr (5, true))) => (531691752577 / 1000000000000)
  | .inr (.inl ((), .inr (6, false))) => (126623090979 / 250000000000)
  | .inr (.inl ((), .inr (6, true))) => (531691752577 / 1000000000000)
  | .inr (.inl ((), .inr (7, false))) => (2042799 / 2000000)
  | .inr (.inl ((), .inr (8, false))) => (2042799 / 2000000)
  | .inr (.inl ((), .inr (9, false))) => (2042799 / 2000000)
  | .inr (.inl ((), .inr (10, false))) => (2042799 / 2000000)
  | .inr (.inl ((), .inr (11, false))) => (2042799 / 2000000)
  | .inr (.inl ((), .inr (12, false))) => (2042799 / 2000000)
  | _ => 0

def certificate : UpperCertificate Row ℚ where
  multiplier := multipliers
  rowCap i := ((data.linearProblem.rows i).support (multipliers i)).getD 0
  residualBound := (1 / 1000000000000)

def bound : ℚ := (609002237412838418747 / 595936922000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : data.verifyTransportUpper certificate bound = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem payoff_pieces : ∀ h, (payout h).verifyPieces firstGrid.cell lastGrid.cell = true := by
  decide +kernel

theorem witness_gap :
    0 ≤ bound - (DufetelleMath.Examples.ArchivedSPXPrimal.AugustClose.Fixings02Memory.highLaw.price DufetelleMath.Examples.ArchivedSPXPrimal.AugustClose.Fixings02Memory.contract) ∧ bound - (DufetelleMath.Examples.ArchivedSPXPrimal.AugustClose.Fixings02Memory.highLaw.price DufetelleMath.Examples.ArchivedSPXPrimal.AugustClose.Fixings02Memory.contract) ≤ (1 / 100000 : ℚ) := by
  rw [DufetelleMath.Examples.ArchivedSPXPrimal.AugustClose.Fixings02Memory.high_price]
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
  | .inl ((), .inl false) => (-30030310757 / 25000000000)
  | .inl ((), .inl true) => (20479634713 / 125000000000)
  | .inl ((), .inr (.inl (⟨5, _⟩, true))) => (329913 / 250000)
  | .inl ((), .inr (.inl (⟨6, _⟩, false))) => (20479634713 / 125000000000)
  | .inl ((), .inr (.inr (.inl ⟨3, _⟩))) => (-329913 / 250000)
  | .inl ((), .inr (.inr (.inl ⟨4, _⟩))) => (185436134713 / 125000000000)
  | .inl ((), .inr (.inr (.inr ⟨1, _⟩))) => (-748196590909 / 250000000000)
  | .inl ((), .inr (.inr (.inr ⟨2, _⟩))) => (1995190909091 / 500000000000)
  | .inl ((), .inr (.inr (.inr ⟨3, _⟩))) => (-20862720861 / 62500000000)
  | .inl ((), .inr (.inr (.inr ⟨4, _⟩))) => (21245807009 / 125000000000)
  | .inl ((), .inr (.inr (.inr ⟨10, _⟩))) => (20479634713 / 125000000000)
  | .inr (.inl ((), .inl (0, false))) => (2025289 / 2000000)
  | .inr (.inl ((), .inl (0, true))) => (141216090909 / 1000000000000)
  | .inr (.inl ((), .inl (1, false))) => (141216090909 / 1000000000000)
  | .inr (.inl ((), .inl (1, true))) => (255619 / 2000000)
  | .inr (.inl ((), .inl (2, false))) => (34494725401 / 1000000000000)
  | .inr (.inl ((), .inl (2, true))) => (6605372949 / 200000000000)
  | .inr (.inl ((), .inl (3, false))) => (6605372949 / 200000000000)
  | .inr (.inl ((), .inl (3, true))) => (58989 / 2000000)
  | .inr (.inl ((), .inl (4, false))) => (58989 / 2000000)
  | .inr (.inl ((), .inl (4, true))) => (58989 / 2000000)
  | .inr (.inl ((), .inl (5, false))) => (6605372949 / 250000000000)
  | .inr (.inl ((), .inl (5, true))) => (58989 / 2000000)
  | .inr (.inl ((), .inl (6, false))) => (58989 / 2000000)
  | .inr (.inl ((), .inl (6, true))) => (2201790983 / 100000000000)
  | .inr (.inl ((), .inl (7, false))) => (2201790983 / 100000000000)
  | .inr (.inl ((), .inl (7, true))) => (1146766137 / 62500000000)
  | .inr (.inl ((), .inl (8, false))) => (1146766137 / 62500000000)
  | .inr (.inl ((), .inl (8, true))) => (14678606553 / 1000000000000)
  | .inr (.inl ((), .inl (9, false))) => (14678606553 / 1000000000000)
  | .inr (.inl ((), .inl (9, true))) => (2201790983 / 200000000000)
  | .inr (.inl ((), .inl (10, false))) => (2201790983 / 200000000000)
  | .inr (.inl ((), .inl (10, true))) => (7339303277 / 1000000000000)
  | .inr (.inl ((), .inl (11, false))) => (7339303277 / 1000000000000)
  | .inr (.inl ((), .inl (11, true))) => (1834825819 / 500000000000)
  | .inr (.inl ((), .inl (12, false))) => (1834825819 / 500000000000)
  | .inr (.inl ((), .inr (0, false))) => (-2025289 / 2000000)
  | .inr (.inl ((), .inr (1, false))) => (-2025289 / 2000000)
  | .inr (.inl ((), .inr (2, false))) => (-2025289 / 2000000)
  | .inr (.inl ((), .inr (3, false))) => (-2025289 / 2000000)
  | .inr (.inl ((), .inr (4, false))) => (-2025289 / 2000000)
  | .inr (.inl ((), .inr (5, false))) => (-521197 / 500000)
  | .inr (.inl ((), .inr (6, false))) => (-521197 / 500000)
  | .inr (.inl ((), .inr (7, false))) => (-30030310757 / 25000000000)
  | .inr (.inl ((), .inr (7, true))) => (20479634713 / 125000000000)
  | .inr (.inl ((), .inr (8, false))) => (-30030310757 / 25000000000)
  | .inr (.inl ((), .inr (8, true))) => (20479634713 / 125000000000)
  | .inr (.inl ((), .inr (9, false))) => (-30030310757 / 25000000000)
  | .inr (.inl ((), .inr (9, true))) => (20479634713 / 125000000000)
  | .inr (.inl ((), .inr (10, false))) => (-30030310757 / 25000000000)
  | .inr (.inl ((), .inr (10, true))) => (20479634713 / 125000000000)
  | .inr (.inl ((), .inr (11, false))) => (-30030310757 / 25000000000)
  | .inr (.inl ((), .inr (11, true))) => (20479634713 / 125000000000)
  | .inr (.inl ((), .inr (12, false))) => (-30030310757 / 25000000000)
  | .inr (.inl ((), .inr (12, true))) => (20479634713 / 125000000000)
  | _ => 0

def certificate : UpperCertificate Row ℚ where
  multiplier := multipliers
  rowCap i := ((data.linearProblem.rows i).support (multipliers i)).getD 0
  residualBound := (6367 / 10451000000000000)

def bound : ℚ := (-4001383370173697539319 / 4022574223500000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : data.verifyTransportUpper certificate bound = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem payoff_pieces : ∀ h, (payout h).verifyPieces firstGrid.cell lastGrid.cell = true := by
  decide +kernel

theorem witness_gap :
    0 ≤ bound - (-DufetelleMath.Examples.ArchivedSPXPrimal.AugustClose.Fixings02Memory.lowLaw.price DufetelleMath.Examples.ArchivedSPXPrimal.AugustClose.Fixings02Memory.contract) ∧ bound - (-DufetelleMath.Examples.ArchivedSPXPrimal.AugustClose.Fixings02Memory.lowLaw.price DufetelleMath.Examples.ArchivedSPXPrimal.AugustClose.Fixings02Memory.contract) ≤ (1 / 100000 : ℚ) := by
  rw [DufetelleMath.Examples.ArchivedSPXPrimal.AugustClose.Fixings02Memory.low_price]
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
  | .inl ((), .inl false) => (-18359088647 / 1000000000000)
  | .inl ((), .inl true) => (8363968677 / 500000000000)
  | .inl ((), .inr (.inl (⟨4, _⟩, false))) => (75275718093 / 250000000000)
  | .inl ((), .inr (.inl (⟨5, _⟩, true))) => (30110287237 / 500000000000)
  | .inl ((), .inr (.inl (⟨12, _⟩, false))) => (8363968677 / 500000000000)
  | .inl ((), .inr (.inr (.inl ⟨3, _⟩))) => (-180661723423 / 500000000000)
  | .inl ((), .inr (.inr (.inl ⟨4, _⟩))) => (30110287237 / 500000000000)
  | .inl ((), .inr (.inr (.inl ⟨5, _⟩))) => (-285338336557 / 250000000000)
  | .inl ((), .inr (.inr (.inr ⟨0, _⟩))) => (14424646919 / 31250000000)
  | .inl ((), .inr (.inr (.inr ⟨1, _⟩))) => (-279921915997 / 500000000000)
  | .inl ((), .inr (.inr (.inr ⟨2, _⟩))) => (52010742539 / 125000000000)
  | .inl ((), .inr (.inr (.inr ⟨3, _⟩))) => (-25091906031 / 62500000000)
  | .inl ((), .inr (.inr (.inr ⟨4, _⟩))) => (8363968677 / 125000000000)
  | .inl ((), .inr (.inr (.inr ⟨5, _⟩))) => (566737831497 / 500000000000)
  | .inl ((), .inr (.inr (.inr ⟨6, _⟩))) => (325708492959 / 1000000000000)
  | .inl ((), .inr (.inr (.inr ⟨10, _⟩))) => (8363968677 / 500000000000)
  | .inr (.inl (false, .inl (0, false))) => (1424491475627 / 1000000000000)
  | .inr (.inl (false, .inl (0, true))) => (510640214307 / 500000000000)
  | .inr (.inl (false, .inl (1, false))) => (510640214307 / 500000000000)
  | .inr (.inl (false, .inl (1, true))) => (510640214307 / 500000000000)
  | .inr (.inl (false, .inl (2, false))) => (1113392181737 / 1000000000000)
  | .inr (.inl (false, .inl (2, true))) => (55066906769 / 50000000000)
  | .inr (.inl (false, .inl (3, false))) => (55066906769 / 50000000000)
  | .inr (.inl (false, .inl (3, true))) => (537886951347 / 500000000000)
  | .inr (.inl (false, .inl (4, false))) => (537886951347 / 500000000000)
  | .inr (.inl (false, .inl (4, true))) => (527661258273 / 500000000000)
  | .inr (.inl (false, .inl (5, false))) => (1100478443187 / 1000000000000)
  | .inr (.inl (false, .inl (5, true))) => (17092841103 / 15625000000)
  | .inr (.inl (false, .inl (6, false))) => (17092841103 / 15625000000)
  | .inr (.inl (false, .inl (6, true))) => (212251753523 / 200000000000)
  | .inr (.inl (false, .inl (7, false))) => (212251753523 / 200000000000)
  | .inr (.inl (false, .inl (7, true))) => (514287852319 / 500000000000)
  | .inr (.inl (false, .inl (8, false))) => (514287852319 / 500000000000)
  | .inr (.inl (false, .inl (8, true))) => (510640214307 / 500000000000)
  | .inr (.inl (false, .inl (9, false))) => (510640214307 / 500000000000)
  | .inr (.inl (false, .inl (9, true))) => (510640214307 / 500000000000)
  | .inr (.inl (false, .inl (10, false))) => (510640214307 / 500000000000)
  | .inr (.inl (false, .inl (10, true))) => (510640214307 / 500000000000)
  | .inr (.inl (false, .inl (11, false))) => (510640214307 / 500000000000)
  | .inr (.inl (false, .inl (11, true))) => (510640214307 / 500000000000)
  | .inr (.inl (false, .inl (12, false))) => (510640214307 / 500000000000)
  | .inr (.inl (false, .inl (12, true))) => (510640214307 / 500000000000)
  | .inr (.inl (false, .inl (13, false))) => (510640214307 / 500000000000)
  | .inr (.inl (false, .inr (0, false))) => (-1424491475627 / 1000000000000)
  | .inr (.inl (false, .inr (0, true))) => (729592077977 / 500000000000)
  | .inr (.inl (false, .inr (1, false))) => (-1424491475627 / 1000000000000)
  | .inr (.inl (false, .inr (1, true))) => (729592077977 / 500000000000)
  | .inr (.inl (false, .inr (2, false))) => (-1424491475627 / 1000000000000)
  | .inr (.inl (false, .inr (2, true))) => (729592077977 / 500000000000)
  | .inr (.inl (false, .inr (3, false))) => (-1424491475627 / 1000000000000)
  | .inr (.inl (false, .inr (3, true))) => (729592077977 / 500000000000)
  | .inr (.inl (false, .inr (4, false))) => (-2777519857 / 2500000000)
  | .inr (.inl (false, .inr (4, true))) => (285338336557 / 250000000000)
  | .inr (.inl (false, .inr (5, false))) => (-2777519857 / 2500000000)
  | .inr (.inl (false, .inr (5, true))) => (285338336557 / 250000000000)
  | .inr (.inl (false, .inr (6, false))) => (-2777519857 / 2500000000)
  | .inr (.inl (false, .inr (6, true))) => (285338336557 / 250000000000)
  | .inr (.inl (false, .inr (7, false))) => (59535693 / 500000000000)
  | .inr (.inl (false, .inr (8, false))) => (59535693 / 500000000000)
  | .inr (.inl (false, .inr (9, false))) => (59535693 / 500000000000)
  | .inr (.inl (false, .inr (10, false))) => (59535693 / 500000000000)
  | .inr (.inl (false, .inr (11, false))) => (59535693 / 500000000000)
  | .inr (.inl (false, .inr (12, false))) => (59535693 / 500000000000)
  | .inr (.inl (true, .inl (0, false))) => (9723160033 / 1000000000000)
  | .inr (.inl (true, .inl (0, true))) => (-430852624529 / 500000000000)
  | .inr (.inl (true, .inl (1, false))) => (-430852624529 / 500000000000)
  | .inr (.inl (true, .inl (1, true))) => (-875111839967 / 1000000000000)
  | .inr (.inl (true, .inl (2, false))) => (-96722359309 / 100000000000)
  | .inr (.inl (true, .inl (2, true))) => (-482053637003 / 500000000000)
  | .inr (.inl (true, .inl (3, false))) => (-482053637003 / 500000000000)
  | .inr (.inl (true, .inl (3, true))) => (-973426839967 / 1000000000000)
  | .inr (.inl (true, .inl (4, false))) => (-973426839967 / 1000000000000)
  | .inr (.inl (true, .inl (4, true))) => (-973426839967 / 1000000000000)
  | .inr (.inl (true, .inl (5, false))) => (-1018582766609 / 1000000000000)
  | .inr (.inl (true, .inl (5, true))) => (-20343180011 / 20000000000)
  | .inr (.inl (true, .inl (6, false))) => (-31833053177 / 31250000000)
  | .inr (.inl (true, .inl (6, true))) => (-1019032376943 / 1000000000000)
  | .inr (.inl (true, .inl (7, false))) => (-1019032376943 / 1000000000000)
  | .inr (.inl (true, .inl (7, true))) => (-1019407052221 / 1000000000000)
  | .inr (.inl (true, .inl (8, false))) => (-1019407052221 / 1000000000000)
  | .inr (.inl (true, .inl (8, true))) => (-407912691 / 400000000)
  | .inr (.inl (true, .inl (9, false))) => (-407912691 / 400000000)
  | .inr (.inl (true, .inl (9, true))) => (-510078201389 / 500000000000)
  | .inr (.inl (true, .inl (10, false))) => (-510078201389 / 500000000000)
  | .inr (.inl (true, .inl (10, true))) => (-1020531078057 / 1000000000000)
  | .inr (.inl (true, .inl (11, false))) => (-1020531078057 / 1000000000000)
  | .inr (.inl (true, .inl (11, true))) => (-204181150667 / 200000000000)
  | .inr (.inl (true, .inl (12, false))) => (-204181150667 / 200000000000)
  | .inr (.inl (true, .inl (12, true))) => (-510640214307 / 500000000000)
  | .inr (.inl (true, .inl (13, false))) => (-510640214307 / 500000000000)
  | .inr (.inl (true, .inr (0, false))) => (-9723160033 / 1000000000000)
  | .inr (.inl (true, .inr (1, false))) => (-9723160033 / 1000000000000)
  | .inr (.inl (true, .inr (2, false))) => (-9723160033 / 1000000000000)
  | .inr (.inl (true, .inr (3, false))) => (-9723160033 / 1000000000000)
  | .inr (.inl (true, .inr (4, false))) => (-39472660033 / 1000000000000)
  | .inr (.inl (true, .inr (4, true))) => (8363968677 / 500000000000)
  | .inr (.inl (true, .inr (5, false))) => (-39472660033 / 1000000000000)
  | .inr (.inl (true, .inr (5, true))) => (8363968677 / 500000000000)
  | .inr (.inl (true, .inr (6, false))) => (-39472660033 / 1000000000000)
  | .inr (.inl (true, .inr (6, true))) => (8363968677 / 500000000000)
  | .inr (.inl (true, .inr (7, false))) => (-18478160033 / 1000000000000)
  | .inr (.inl (true, .inr (7, true))) => (8363968677 / 500000000000)
  | .inr (.inl (true, .inr (8, false))) => (-18478160033 / 1000000000000)
  | .inr (.inl (true, .inr (8, true))) => (8363968677 / 500000000000)
  | .inr (.inl (true, .inr (9, false))) => (-18478160033 / 1000000000000)
  | .inr (.inl (true, .inr (9, true))) => (8363968677 / 500000000000)
  | .inr (.inl (true, .inr (10, false))) => (-18478160033 / 1000000000000)
  | .inr (.inl (true, .inr (10, true))) => (8363968677 / 500000000000)
  | .inr (.inl (true, .inr (11, false))) => (-18478160033 / 1000000000000)
  | .inr (.inl (true, .inr (11, true))) => (8363968677 / 500000000000)
  | _ => 0

def certificate : UpperCertificate Row ℚ where
  multiplier := multipliers
  rowCap i := ((data.linearProblem.rows i).support (multipliers i)).getD 0
  residualBound := (53729 / 41804000000000000)

def bound : ℚ := (1970044551269508071 / 114930692100000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : data.verifyTransportUpper certificate bound = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem payoff_pieces : ∀ h, (payout h).verifyPieces firstGrid.cell lastGrid.cell = true := by
  decide +kernel

theorem witness_gap :
    0 ≤ bound - (DufetelleMath.Examples.ArchivedSPXPrimal.AugustClose.Fixings02Memory.pairLeft.price DufetelleMath.Examples.ArchivedSPXPrimal.AugustClose.Fixings02Memory.contract - DufetelleMath.Examples.ArchivedSPXPrimal.AugustClose.Fixings02Memory.pairRight.price DufetelleMath.Examples.ArchivedSPXPrimal.AugustClose.Fixings02Memory.contract) ∧ bound - (DufetelleMath.Examples.ArchivedSPXPrimal.AugustClose.Fixings02Memory.pairLeft.price DufetelleMath.Examples.ArchivedSPXPrimal.AugustClose.Fixings02Memory.contract - DufetelleMath.Examples.ArchivedSPXPrimal.AugustClose.Fixings02Memory.pairRight.price DufetelleMath.Examples.ArchivedSPXPrimal.AugustClose.Fixings02Memory.contract) ≤ (1 / 100000 : ℚ) := by
  rw [DufetelleMath.Examples.ArchivedSPXPrimal.AugustClose.Fixings02Memory.price_gap]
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
  | .inl ((), .inl false) => (257829 / 250000)
  | .inl ((), .inr (.inr (.inl ⟨5, _⟩))) => (-519862909091 / 500000000000)
  | .inl ((), .inr (.inr (.inr ⟨0, _⟩))) => (1277487 / 125000)
  | .inl ((), .inr (.inr (.inr ⟨1, _⟩))) => (-3152694109091 / 200000000000)
  | .inl ((), .inr (.inr (.inr ⟨2, _⟩))) => (4503848727273 / 1000000000000)
  | .inl ((), .inr (.inr (.inr ⟨6, _⟩))) => (130576909091 / 250000000000)
  | .inl ((), .inr (.inr (.inr ⟨7, _⟩))) => (258709090909 / 500000000000)
  | .inr (.inl ((), .inl (2, false))) => (1063636767 / 7812500000)
  | .inr (.inl ((), .inl (2, true))) => (19829941 / 156250000)
  | .inr (.inl ((), .inl (3, false))) => (19829941 / 156250000)
  | .inr (.inl ((), .inl (3, true))) => (324459103 / 3125000000)
  | .inr (.inl ((), .inl (4, false))) => (324459103 / 3125000000)
  | .inr (.inl ((), .inl (4, true))) => (126159693 / 1562500000)
  | .inr (.inl ((), .inl (5, false))) => (126159693 / 1562500000)
  | .inr (.inl ((), .inl (5, true))) => (180179669 / 3125000000)
  | .inr (.inl ((), .inl (6, false))) => (180179669 / 3125000000)
  | .inr (.inl ((), .inl (6, true))) => (6752497 / 195312500)
  | .inr (.inl ((), .inl (7, false))) => (6752497 / 195312500)
  | .inr (.inl ((), .inl (7, true))) => (7180047 / 625000000)
  | .inr (.inl ((), .inl (8, false))) => (7180047 / 625000000)
  | .inr (.inl ((), .inr (0, true))) => (519862909091 / 500000000000)
  | .inr (.inl ((), .inr (1, true))) => (519862909091 / 500000000000)
  | .inr (.inl ((), .inr (2, true))) => (519862909091 / 500000000000)
  | .inr (.inl ((), .inr (3, true))) => (519862909091 / 500000000000)
  | .inr (.inl ((), .inr (4, true))) => (519862909091 / 500000000000)
  | .inr (.inl ((), .inr (5, true))) => (519862909091 / 500000000000)
  | .inr (.inl ((), .inr (6, false))) => (257829 / 250000)
  | .inr (.inl ((), .inr (7, false))) => (257829 / 250000)
  | .inr (.inl ((), .inr (8, false))) => (257829 / 250000)
  | .inr (.inl ((), .inr (9, false))) => (257829 / 250000)
  | .inr (.inl ((), .inr (10, false))) => (257829 / 250000)
  | .inr (.inl ((), .inr (11, false))) => (257829 / 250000)
  | _ => 0

def certificate : UpperCertificate Row ℚ where
  multiplier := multipliers
  rowCap i := ((data.linearProblem.rows i).support (multipliers i)).getD 0
  residualBound := (3439 / 8760200000000000)

def bound : ℚ := (199322958769392245749 / 192673590840000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : data.verifyTransportUpper certificate bound = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem payoff_pieces : ∀ h, (payout h).verifyPieces firstGrid.cell lastGrid.cell = true := by
  decide +kernel

theorem witness_gap :
    0 ≤ bound - (DufetelleMath.Examples.ArchivedSPXPrimal.AugustClose.Fixings03Autocall.highLaw.price DufetelleMath.Examples.ArchivedSPXPrimal.AugustClose.Fixings03Autocall.contract) ∧ bound - (DufetelleMath.Examples.ArchivedSPXPrimal.AugustClose.Fixings03Autocall.highLaw.price DufetelleMath.Examples.ArchivedSPXPrimal.AugustClose.Fixings03Autocall.contract) ≤ (1 / 100000 : ℚ) := by
  rw [DufetelleMath.Examples.ArchivedSPXPrimal.AugustClose.Fixings03Autocall.high_price]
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
  | .inl ((), .inl false) => (-257829 / 250000)
  | .inl ((), .inr (.inl (⟨5, _⟩, false))) => (421053691121 / 500000000000)
  | .inl ((), .inr (.inr (.inl ⟨4, _⟩))) => (421053691121 / 500000000000)
  | .inl ((), .inr (.inr (.inl ⟨5, _⟩))) => (-421053691121 / 500000000000)
  | .inl ((), .inr (.inr (.inr ⟨1, _⟩))) => (-3245255909091 / 500000000000)
  | .inl ((), .inr (.inr (.inr ⟨2, _⟩))) => (7485989090909 / 1000000000000)
  | .inr (.inl ((), .inl (0, false))) => (10503 / 10000)
  | .inr (.inl ((), .inl (0, true))) => (47077840909 / 250000000000)
  | .inr (.inl ((), .inl (1, false))) => (47077840909 / 250000000000)
  | .inr (.inl ((), .inl (1, true))) => (3501 / 20000)
  | .inr (.inl ((), .inr (0, false))) => (-10503 / 10000)
  | .inr (.inl ((), .inr (1, false))) => (-10503 / 10000)
  | .inr (.inl ((), .inr (2, false))) => (-10503 / 10000)
  | .inr (.inl ((), .inr (3, false))) => (-10503 / 10000)
  | .inr (.inl ((), .inr (4, false))) => (-10503 / 10000)
  | .inr (.inl ((), .inr (5, false))) => (-10503 / 10000)
  | .inr (.inl ((), .inr (6, false))) => (-257829 / 250000)
  | .inr (.inl ((), .inr (7, false))) => (-257829 / 250000)
  | .inr (.inl ((), .inr (8, false))) => (-257829 / 250000)
  | .inr (.inl ((), .inr (9, false))) => (-257829 / 250000)
  | .inr (.inl ((), .inr (10, false))) => (-257829 / 250000)
  | .inr (.inl ((), .inr (11, false))) => (-257829 / 250000)
  | _ => 0

def certificate : UpperCertificate Row ℚ where
  multiplier := multipliers
  rowCap i := ((data.linearProblem.rows i).support (multipliers i)).getD 0
  residualBound := (1 / 2750000000000)

def bound : ℚ := (-4401475546615353006479 / 4415436456750000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : data.verifyTransportUpper certificate bound = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem payoff_pieces : ∀ h, (payout h).verifyPieces firstGrid.cell lastGrid.cell = true := by
  decide +kernel

theorem witness_gap :
    0 ≤ bound - (-DufetelleMath.Examples.ArchivedSPXPrimal.AugustClose.Fixings03Autocall.lowLaw.price DufetelleMath.Examples.ArchivedSPXPrimal.AugustClose.Fixings03Autocall.contract) ∧ bound - (-DufetelleMath.Examples.ArchivedSPXPrimal.AugustClose.Fixings03Autocall.lowLaw.price DufetelleMath.Examples.ArchivedSPXPrimal.AugustClose.Fixings03Autocall.contract) ≤ (1 / 100000 : ℚ) := by
  rw [DufetelleMath.Examples.ArchivedSPXPrimal.AugustClose.Fixings03Autocall.low_price]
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
  | .inl ((), .inr (.inl (⟨5, _⟩, false))) => (168093691121 / 500000000000)
  | .inl ((), .inr (.inr (.inl ⟨4, _⟩))) => (168093691121 / 500000000000)
  | .inl ((), .inr (.inr (.inl ⟨5, _⟩))) => (-693705691121 / 500000000000)
  | .inl ((), .inr (.inr (.inr ⟨1, _⟩))) => (-1142807909091 / 500000000000)
  | .inl ((), .inr (.inr (.inr ⟨2, _⟩))) => (2229869090909 / 1000000000000)
  | .inl ((), .inr (.inr (.inr ⟨6, _⟩))) => (131403 / 125000)
  | .inr (.inl (false, .inl (0, false))) => (257829 / 250000)
  | .inr (.inl (false, .inl (0, true))) => (257829 / 250000)
  | .inr (.inl (false, .inl (1, false))) => (257829 / 250000)
  | .inr (.inl (false, .inl (1, true))) => (257829 / 250000)
  | .inr (.inl (false, .inl (2, false))) => (144669 / 125000)
  | .inr (.inl (false, .inl (2, true))) => (71751 / 62500)
  | .inr (.inl (false, .inl (3, false))) => (71751 / 62500)
  | .inr (.inl (false, .inl (3, true))) => (281169 / 250000)
  | .inr (.inl (false, .inl (4, false))) => (281169 / 250000)
  | .inr (.inl (false, .inl (4, true))) => (137667 / 125000)
  | .inr (.inl (false, .inl (5, false))) => (137667 / 125000)
  | .inr (.inl (false, .inl (5, true))) => (269499 / 250000)
  | .inr (.inl (false, .inl (6, false))) => (269499 / 250000)
  | .inr (.inl (false, .inl (6, true))) => (16479 / 15625)
  | .inr (.inl (false, .inl (7, false))) => (16479 / 15625)
  | .inr (.inl (false, .inl (7, true))) => (257829 / 250000)
  | .inr (.inl (false, .inl (8, false))) => (257829 / 250000)
  | .inr (.inl (false, .inl (8, true))) => (257829 / 250000)
  | .inr (.inl (false, .inl (9, false))) => (257829 / 250000)
  | .inr (.inl (false, .inl (9, true))) => (257829 / 250000)
  | .inr (.inl (false, .inl (10, false))) => (257829 / 250000)
  | .inr (.inl (false, .inl (10, true))) => (257829 / 250000)
  | .inr (.inl (false, .inl (11, false))) => (257829 / 250000)
  | .inr (.inl (false, .inl (11, true))) => (257829 / 250000)
  | .inr (.inl (false, .inl (12, false))) => (257829 / 250000)
  | .inr (.inl (false, .inr (0, false))) => (-257829 / 250000)
  | .inr (.inl (false, .inr (0, true))) => (131403 / 125000)
  | .inr (.inl (false, .inr (1, false))) => (-257829 / 250000)
  | .inr (.inl (false, .inr (1, true))) => (131403 / 125000)
  | .inr (.inl (false, .inr (2, false))) => (-257829 / 250000)
  | .inr (.inl (false, .inr (2, true))) => (131403 / 125000)
  | .inr (.inl (false, .inr (3, false))) => (-257829 / 250000)
  | .inr (.inl (false, .inr (3, true))) => (131403 / 125000)
  | .inr (.inl (false, .inr (4, false))) => (-257829 / 250000)
  | .inr (.inl (false, .inr (4, true))) => (131403 / 125000)
  | .inr (.inl (false, .inr (5, false))) => (-257829 / 250000)
  | .inr (.inl (false, .inr (5, true))) => (131403 / 125000)
  | .inr (.inl (true, .inl (0, false))) => (2373 / 125000)
  | .inr (.inl (true, .inl (0, true))) => (-210751159091 / 250000000000)
  | .inr (.inl (true, .inl (1, false))) => (-210751159091 / 250000000000)
  | .inr (.inl (true, .inl (1, true))) => (-428133 / 500000)
  | .inr (.inl (true, .inl (2, false))) => (-491151 / 500000)
  | .inr (.inl (true, .inl (2, true))) => (-981806909091 / 1000000000000)
  | .inr (.inl (true, .inl (3, false))) => (-981806909091 / 1000000000000)
  | .inr (.inl (true, .inl (3, true))) => (-257829 / 250000)
  | .inr (.inl (true, .inl (4, false))) => (-257829 / 250000)
  | .inr (.inl (true, .inl (4, true))) => (-257829 / 250000)
  | .inr (.inl (true, .inl (5, false))) => (-257829 / 250000)
  | .inr (.inl (true, .inl (5, true))) => (-257829 / 250000)
  | .inr (.inl (true, .inl (6, false))) => (-257829 / 250000)
  | .inr (.inl (true, .inl (6, true))) => (-257829 / 250000)
  | .inr (.inl (true, .inl (7, false))) => (-257829 / 250000)
  | .inr (.inl (true, .inl (7, true))) => (-257829 / 250000)
  | .inr (.inl (true, .inl (8, false))) => (-257829 / 250000)
  | .inr (.inl (true, .inl (8, true))) => (-257829 / 250000)
  | .inr (.inl (true, .inl (9, false))) => (-257829 / 250000)
  | .inr (.inl (true, .inl (9, true))) => (-257829 / 250000)
  | .inr (.inl (true, .inl (10, false))) => (-257829 / 250000)
  | .inr (.inl (true, .inl (10, true))) => (-257829 / 250000)
  | .inr (.inl (true, .inl (11, false))) => (-257829 / 250000)
  | .inr (.inl (true, .inl (11, true))) => (-257829 / 250000)
  | .inr (.inl (true, .inl (12, false))) => (-257829 / 250000)
  | .inr (.inl (true, .inr (0, false))) => (-2373 / 125000)
  | .inr (.inl (true, .inr (1, false))) => (-2373 / 125000)
  | .inr (.inl (true, .inr (2, false))) => (-2373 / 125000)
  | .inr (.inl (true, .inr (3, false))) => (-2373 / 125000)
  | .inr (.inl (true, .inr (4, false))) => (-2373 / 125000)
  | .inr (.inl (true, .inr (5, false))) => (-2373 / 125000)
  | _ => 0

def certificate : UpperCertificate Row ℚ where
  multiplier := multipliers
  rowCap i := ((data.linearProblem.rows i).support (multipliers i)).getD 0
  residualBound := (1 / 2750000000000)

def bound : ℚ := (24913621638899844007 / 883087291350000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : data.verifyTransportUpper certificate bound = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem payoff_pieces : ∀ h, (payout h).verifyPieces firstGrid.cell lastGrid.cell = true := by
  decide +kernel

theorem witness_gap :
    0 ≤ bound - (DufetelleMath.Examples.ArchivedSPXPrimal.AugustClose.Fixings03Autocall.pairLeft.price DufetelleMath.Examples.ArchivedSPXPrimal.AugustClose.Fixings03Autocall.contract - DufetelleMath.Examples.ArchivedSPXPrimal.AugustClose.Fixings03Autocall.pairRight.price DufetelleMath.Examples.ArchivedSPXPrimal.AugustClose.Fixings03Autocall.contract) ∧ bound - (DufetelleMath.Examples.ArchivedSPXPrimal.AugustClose.Fixings03Autocall.pairLeft.price DufetelleMath.Examples.ArchivedSPXPrimal.AugustClose.Fixings03Autocall.contract - DufetelleMath.Examples.ArchivedSPXPrimal.AugustClose.Fixings03Autocall.pairRight.price DufetelleMath.Examples.ArchivedSPXPrimal.AugustClose.Fixings03Autocall.contract) ≤ (1 / 100000 : ℚ) := by
  rw [DufetelleMath.Examples.ArchivedSPXPrimal.AugustClose.Fixings03Autocall.price_gap]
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
  | .inl ((), .inl false) => (2042799 / 2000000)
  | .inl ((), .inr (.inl (⟨2, _⟩, false))) => (73176137 / 781250000)
  | .inl ((), .inr (.inl (⟨4, _⟩, false))) => (40334158337 / 1000000000000)
  | .inl ((), .inr (.inl (⟨5, _⟩, true))) => (8066831667 / 1000000000000)
  | .inl ((), .inr (.inr (.inl ⟨1, _⟩))) => (73176137 / 781250000)
  | .inl ((), .inr (.inr (.inl ⟨2, _⟩))) => (-650617660659 / 1000000000000)
  | .inl ((), .inr (.inr (.inl ⟨3, _⟩))) => (-9680198001 / 200000000000)
  | .inl ((), .inr (.inr (.inl ⟨4, _⟩))) => (8066831667 / 1000000000000)
  | .inl ((), .inr (.inr (.inl ⟨5, _⟩))) => (-18812162099 / 40000000000)
  | .inl ((), .inr (.inr (.inr ⟨0, _⟩))) => (635174800837 / 250000000000)
  | .inl ((), .inr (.inr (.inr ⟨1, _⟩))) => (-4215404558151 / 1000000000000)
  | .inl ((), .inr (.inr (.inr ⟨2, _⟩))) => (2846938802329 / 1000000000000)
  | .inl ((), .inr (.inr (.inr ⟨3, _⟩))) => (-394209 / 200000)
  | .inl ((), .inr (.inr (.inr ⟨4, _⟩))) => (131403 / 400000)
  | .inl ((), .inr (.inr (.inr ⟨6, _⟩))) => (42874103457 / 250000000000)
  | .inl ((), .inr (.inr (.inr ⟨7, _⟩))) => (149403819323 / 500000000000)
  | .inr (.inl ((), .inl (1, true))) => (16923106609 / 500000000000)
  | .inr (.inl ((), .inl (2, false))) => (16923106609 / 500000000000)
  | .inr (.inl ((), .inl (2, true))) => (56410355363 / 1000000000000)
  | .inr (.inl ((), .inl (3, false))) => (56410355363 / 1000000000000)
  | .inr (.inl ((), .inl (3, true))) => (19227392473 / 1000000000000)
  | .inr (.inl ((), .inl (4, false))) => (19227392473 / 1000000000000)
  | .inr (.inl ((), .inl (4, true))) => (40048780619 / 1000000000000)
  | .inr (.inl ((), .inl (5, false))) => (40048780619 / 1000000000000)
  | .inr (.inl ((), .inl (5, true))) => (9050825531 / 200000000000)
  | .inr (.inl ((), .inl (6, false))) => (9050825531 / 200000000000)
  | .inr (.inl ((), .inl (6, true))) => (13759181419 / 500000000000)
  | .inr (.inl ((), .inl (7, false))) => (13759181419 / 500000000000)
  | .inr (.inl ((), .inl (7, true))) => (853817401 / 50000000000)
  | .inr (.inl ((), .inl (8, false))) => (853817401 / 50000000000)
  | .inr (.inl ((), .inl (8, true))) => (3317166601 / 500000000000)
  | .inr (.inl ((), .inl (9, false))) => (3317166601 / 500000000000)
  | .inr (.inl ((), .inr (0, true))) => (1067590416111 / 1000000000000)
  | .inr (.inl ((), .inr (1, true))) => (1067590416111 / 1000000000000)
  | .inr (.inl ((), .inr (2, true))) => (1067590416111 / 1000000000000)
  | .inr (.inl ((), .inr (3, false))) => (258445990063 / 500000000000)
  | .inr (.inl ((), .inr (3, true))) => (127659552703 / 250000000000)
  | .inr (.inl ((), .inr (4, false))) => (1109799 / 2000000)
  | .inr (.inl ((), .inr (4, true))) => (18812162099 / 40000000000)
  | .inr (.inl ((), .inr (5, false))) => (1109799 / 2000000)
  | .inr (.inl ((), .inr (5, true))) => (18812162099 / 40000000000)
  | .inr (.inl ((), .inr (6, false))) => (1109799 / 2000000)
  | .inr (.inl ((), .inr (6, true))) => (18812162099 / 40000000000)
  | .inr (.inl ((), .inr (7, false))) => (2042799 / 2000000)
  | .inr (.inl ((), .inr (8, false))) => (2042799 / 2000000)
  | .inr (.inl ((), .inr (9, false))) => (2042799 / 2000000)
  | .inr (.inl ((), .inr (10, false))) => (2042799 / 2000000)
  | .inr (.inl ((), .inr (11, false))) => (2042799 / 2000000)
  | .inr (.inl ((), .inr (12, false))) => (2042799 / 2000000)
  | _ => 0

def certificate : UpperCertificate Row ℚ where
  multiplier := multipliers
  rowCap i := ((data.linearProblem.rows i).support (multipliers i)).getD 0
  residualBound := (261379 / 183285000000000000)

def bound : ℚ := (49027672533333956688689 / 48168397710000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : data.verifyTransportUpper certificate bound = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem payoff_pieces : ∀ h, (payout h).verifyPieces firstGrid.cell lastGrid.cell = true := by
  decide +kernel

theorem witness_gap :
    0 ≤ bound - (DufetelleMath.Examples.ArchivedSPXPrimal.AugustClose.Fixings03Memory.highLaw.price DufetelleMath.Examples.ArchivedSPXPrimal.AugustClose.Fixings03Memory.contract) ∧ bound - (DufetelleMath.Examples.ArchivedSPXPrimal.AugustClose.Fixings03Memory.highLaw.price DufetelleMath.Examples.ArchivedSPXPrimal.AugustClose.Fixings03Memory.contract) ≤ (1 / 100000 : ℚ) := by
  rw [DufetelleMath.Examples.ArchivedSPXPrimal.AugustClose.Fixings03Memory.high_price]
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
  | .inl ((), .inl false) => (-1134985049801 / 1000000000000)
  | .inl ((), .inl true) => (10440502947 / 100000000000)
  | .inl ((), .inr (.inl (⟨4, _⟩, true))) => (15710142857 / 500000000000)
  | .inl ((), .inr (.inl (⟨5, _⟩, true))) => (329913 / 250000)
  | .inl ((), .inr (.inr (.inl ⟨3, _⟩))) => (-329913 / 250000)
  | .inl ((), .inr (.inr (.inl ⟨4, _⟩))) => (329913 / 250000)
  | .inl ((), .inr (.inr (.inl ⟨5, _⟩))) => (10440502947 / 100000000000)
  | .inl ((), .inr (.inr (.inr ⟨1, _⟩))) => (-1493215909091 / 500000000000)
  | .inl ((), .inr (.inr (.inr ⟨2, _⟩))) => (3981909090909 / 1000000000000)
  | .inl ((), .inr (.inr (.inr ⟨3, _⟩))) => (-687599823179 / 1000000000000)
  | .inl ((), .inr (.inr (.inr ⟨4, _⟩))) => (583194793709 / 1000000000000)
  | .inl ((), .inr (.inr (.inr ⟨10, _⟩))) => (10440502947 / 100000000000)
  | .inr (.inl ((), .inl (0, false))) => (40067 / 40000)
  | .inr (.inl ((), .inl (0, true))) => (34921590909 / 250000000000)
  | .inr (.inl ((), .inl (1, false))) => (34921590909 / 250000000000)
  | .inr (.inl ((), .inl (1, true))) => (5057 / 40000)
  | .inr (.inl ((), .inl (2, false))) => (1167 / 40000)
  | .inr (.inl ((), .inl (2, true))) => (1167 / 40000)
  | .inr (.inl ((), .inl (3, false))) => (1167 / 40000)
  | .inr (.inl ((), .inl (3, true))) => (1167 / 40000)
  | .inr (.inl ((), .inl (4, false))) => (1167 / 40000)
  | .inr (.inl ((), .inl (4, true))) => (1167 / 40000)
  | .inr (.inl ((), .inl (5, false))) => (16690121603 / 1000000000000)
  | .inr (.inl ((), .inl (5, true))) => (1167 / 40000)
  | .inr (.inl ((), .inl (6, false))) => (1167 / 40000)
  | .inr (.inl ((), .inl (6, true))) => (13908434669 / 1000000000000)
  | .inr (.inl ((), .inl (7, false))) => (13908434669 / 1000000000000)
  | .inr (.inl ((), .inl (7, true))) => (463614489 / 40000000000)
  | .inr (.inl ((), .inl (8, false))) => (463614489 / 40000000000)
  | .inr (.inl ((), .inl (8, true))) => (463614489 / 50000000000)
  | .inr (.inl ((), .inl (9, false))) => (463614489 / 50000000000)
  | .inr (.inl ((), .inl (9, true))) => (1390843467 / 200000000000)
  | .inr (.inl ((), .inl (10, false))) => (1390843467 / 200000000000)
  | .inr (.inl ((), .inl (10, true))) => (463614489 / 100000000000)
  | .inr (.inl ((), .inl (11, false))) => (463614489 / 100000000000)
  | .inr (.inl ((), .inl (11, true))) => (463614489 / 200000000000)
  | .inr (.inl ((), .inl (12, false))) => (463614489 / 200000000000)
  | .inr (.inl ((), .inr (0, false))) => (-40067 / 40000)
  | .inr (.inl ((), .inr (1, false))) => (-40067 / 40000)
  | .inr (.inl ((), .inr (2, false))) => (-40067 / 40000)
  | .inr (.inl ((), .inr (3, false))) => (-40067 / 40000)
  | .inr (.inl ((), .inr (4, false))) => (-2062849 / 2000000)
  | .inr (.inl ((), .inr (4, true))) => (15710142857 / 500000000000)
  | .inr (.inl ((), .inr (5, false))) => (-2062849 / 2000000)
  | .inr (.inl ((), .inr (6, false))) => (-2062849 / 2000000)
  | .inr (.inl ((), .inr (7, false))) => (-1134985049801 / 1000000000000)
  | .inr (.inl ((), .inr (7, true))) => (10440502947 / 100000000000)
  | .inr (.inl ((), .inr (8, false))) => (-1134985049801 / 1000000000000)
  | .inr (.inl ((), .inr (8, true))) => (10440502947 / 100000000000)
  | .inr (.inl ((), .inr (9, false))) => (-1134985049801 / 1000000000000)
  | .inr (.inl ((), .inr (9, true))) => (10440502947 / 100000000000)
  | .inr (.inl ((), .inr (10, false))) => (-1134985049801 / 1000000000000)
  | .inr (.inl ((), .inr (10, true))) => (10440502947 / 100000000000)
  | .inr (.inl ((), .inr (11, false))) => (-1134985049801 / 1000000000000)
  | .inr (.inl ((), .inr (11, true))) => (10440502947 / 100000000000)
  | .inr (.inl ((), .inr (12, false))) => (-1134985049801 / 1000000000000)
  | .inr (.inl ((), .inr (12, true))) => (10440502947 / 100000000000)
  | _ => 0

def certificate : UpperCertificate Row ℚ where
  multiplier := multipliers
  rowCap i := ((data.linearProblem.rows i).support (multipliers i)).getD 0
  residualBound := (35007 / 43801000000000000)

def bound : ℚ := (-175656182992018751079 / 178401473000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : data.verifyTransportUpper certificate bound = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem payoff_pieces : ∀ h, (payout h).verifyPieces firstGrid.cell lastGrid.cell = true := by
  decide +kernel

theorem witness_gap :
    0 ≤ bound - (-DufetelleMath.Examples.ArchivedSPXPrimal.AugustClose.Fixings03Memory.lowLaw.price DufetelleMath.Examples.ArchivedSPXPrimal.AugustClose.Fixings03Memory.contract) ∧ bound - (-DufetelleMath.Examples.ArchivedSPXPrimal.AugustClose.Fixings03Memory.lowLaw.price DufetelleMath.Examples.ArchivedSPXPrimal.AugustClose.Fixings03Memory.contract) ≤ (1 / 100000 : ℚ) := by
  rw [DufetelleMath.Examples.ArchivedSPXPrimal.AugustClose.Fixings03Memory.low_price]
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
  | .inl ((), .inl false) => (-3768900721 / 200000000000)
  | .inl ((), .inl true) => (3464280373 / 200000000000)
  | .inl ((), .inr (.inl (⟨4, _⟩, false))) => (208939410001 / 1000000000000)
  | .inl ((), .inr (.inl (⟨5, _⟩, true))) => (20893941 / 500000000)
  | .inl ((), .inr (.inl (⟨6, _⟩, false))) => (32200275291 / 125000000000)
  | .inl ((), .inr (.inl (⟨12, _⟩, false))) => (3464280373 / 200000000000)
  | .inl ((), .inr (.inr (.inl ⟨3, _⟩))) => (-250727292001 / 1000000000000)
  | .inl ((), .inr (.inr (.inl ⟨4, _⟩))) => (37423760541 / 125000000000)
  | .inl ((), .inr (.inr (.inl ⟨5, _⟩))) => (-21261965587 / 20000000000)
  | .inl ((), .inr (.inr (.inr ⟨1, _⟩))) => (-269619377523 / 250000000000)
  | .inl ((), .inr (.inr (.inr ⟨2, _⟩))) => (1268458705797 / 1000000000000)
  | .inl ((), .inr (.inr (.inr ⟨3, _⟩))) => (-146149328239 / 500000000000)
  | .inl ((), .inr (.inr (.inr ⟨4, _⟩))) => (24358221373 / 500000000000)
  | .inl ((), .inr (.inr (.inr ⟨6, _⟩))) => (1031756888889 / 1000000000000)
  | .inl ((), .inr (.inr (.inr ⟨10, _⟩))) => (3464280373 / 200000000000)
  | .inr (.inl (false, .inl (0, false))) => (255277571407 / 250000000000)
  | .inr (.inl (false, .inl (0, true))) => (255277571407 / 250000000000)
  | .inr (.inl (false, .inl (1, false))) => (255277571407 / 250000000000)
  | .inr (.inl (false, .inl (1, true))) => (255277571407 / 250000000000)
  | .inr (.inl (false, .inl (2, false))) => (544254926763 / 500000000000)
  | .inr (.inl (false, .inl (2, true))) => (108135618183 / 100000000000)
  | .inr (.inl (false, .inl (3, false))) => (108135618183 / 100000000000)
  | .inr (.inl (false, .inl (3, true))) => (106347200259 / 100000000000)
  | .inr (.inl (false, .inl (4, false))) => (106347200259 / 100000000000)
  | .inr (.inl (false, .inl (4, true))) => (1049164659197 / 1000000000000)
  | .inr (.inl (false, .inl (5, false))) => (1094415174517 / 1000000000000)
  | .inr (.inl (false, .inl (5, true))) => (544916809481 / 500000000000)
  | .inr (.inl (false, .inl (6, false))) => (544916809481 / 500000000000)
  | .inr (.inl (false, .inl (6, true))) => (33341432537 / 31250000000)
  | .inr (.inl (false, .inl (7, false))) => (33341432537 / 31250000000)
  | .inr (.inl (false, .inl (7, true))) => (522009031703 / 500000000000)
  | .inr (.inl (false, .inl (8, false))) => (522009031703 / 500000000000)
  | .inr (.inl (false, .inl (8, true))) => (255277571407 / 250000000000)
  | .inr (.inl (false, .inl (9, false))) => (255277571407 / 250000000000)
  | .inr (.inl (false, .inl (9, true))) => (255277571407 / 250000000000)
  | .inr (.inl (false, .inl (10, false))) => (255277571407 / 250000000000)
  | .inr (.inl (false, .inl (10, true))) => (255277571407 / 250000000000)
  | .inr (.inl (false, .inl (11, false))) => (255277571407 / 250000000000)
  | .inr (.inl (false, .inl (11, true))) => (255277571407 / 250000000000)
  | .inr (.inl (false, .inl (12, false))) => (255277571407 / 250000000000)
  | .inr (.inl (false, .inl (12, true))) => (255277571407 / 250000000000)
  | .inr (.inl (false, .inl (13, false))) => (255277571407 / 250000000000)
  | .inr (.inl (false, .inr (0, false))) => (-255277571407 / 250000000000)
  | .inr (.inl (false, .inr (0, true))) => (1031756888889 / 1000000000000)
  | .inr (.inl (false, .inr (1, false))) => (-255277571407 / 250000000000)
  | .inr (.inl (false, .inr (1, true))) => (1031756888889 / 1000000000000)
  | .inr (.inl (false, .inr (2, false))) => (-255277571407 / 250000000000)
  | .inr (.inl (false, .inr (2, true))) => (1031756888889 / 1000000000000)
  | .inr (.inl (false, .inr (3, false))) => (-255277571407 / 250000000000)
  | .inr (.inl (false, .inr (3, true))) => (1031756888889 / 1000000000000)
  | .inr (.inl (false, .inr (4, false))) => (-397236925721 / 500000000000)
  | .inr (.inl (false, .inr (4, true))) => (402748038511 / 500000000000)
  | .inr (.inl (false, .inr (5, false))) => (-397236925721 / 500000000000)
  | .inr (.inl (false, .inr (5, true))) => (402748038511 / 500000000000)
  | .inr (.inl (false, .inr (6, false))) => (-397236925721 / 500000000000)
  | .inr (.inl (false, .inr (6, true))) => (402748038511 / 500000000000)
  | .inr (.inl (false, .inr (7, false))) => (72303593 / 250000000000)
  | .inr (.inl (false, .inr (8, false))) => (72303593 / 250000000000)
  | .inr (.inl (false, .inr (9, false))) => (72303593 / 250000000000)
  | .inr (.inl (false, .inr (10, false))) => (72303593 / 250000000000)
  | .inr (.inl (false, .inr (11, false))) => (72303593 / 250000000000)
  | .inr (.inl (false, .inr (12, false))) => (72303593 / 250000000000)
  | .inr (.inl (true, .inl (0, false))) => (-73847753 / 125000000000)
  | .inr (.inl (true, .inl (0, true))) => (-862579418387 / 1000000000000)
  | .inr (.inl (true, .inl (1, false))) => (-862579418387 / 1000000000000)
  | .inr (.inl (true, .inl (1, true))) => (-109480097753 / 125000000000)
  | .inr (.inl (true, .inl (2, false))) => (-943240349921 / 1000000000000)
  | .inr (.inl (true, .inl (2, true))) => (-236231896829 / 250000000000)
  | .inr (.inl (true, .inl (3, false))) => (-236231896829 / 250000000000)
  | .inr (.inl (true, .inl (3, true))) => (-121636347753 / 125000000000)
  | .inr (.inl (true, .inl (4, false))) => (-121636347753 / 125000000000)
  | .inr (.inl (true, .inl (4, true))) => (-121636347753 / 125000000000)
  | .inr (.inl (true, .inl (5, false))) => (-15911582771 / 15625000000)
  | .inr (.inl (true, .inl (5, true))) => (-203683642737 / 200000000000)
  | .inr (.inl (true, .inl (6, false))) => (-203683642737 / 200000000000)
  | .inr (.inl (true, .inl (6, true))) => (-1018802795391 / 1000000000000)
  | .inr (.inl (true, .inl (7, false))) => (-1018802795391 / 1000000000000)
  | .inr (.inl (true, .inl (7, true))) => (-1019187377097 / 1000000000000)
  | .inr (.inl (true, .inl (8, false))) => (-1019187377097 / 1000000000000)
  | .inr (.inl (true, .inl (8, true))) => (-1019571958803 / 1000000000000)
  | .inr (.inl (true, .inl (9, false))) => (-1019571958803 / 1000000000000)
  | .inr (.inl (true, .inl (9, true))) => (-101995654051 / 100000000000)
  | .inr (.inl (true, .inl (10, false))) => (-101995654051 / 100000000000)
  | .inr (.inl (true, .inl (10, true))) => (-127542640277 / 125000000000)
  | .inr (.inl (true, .inl (11, false))) => (-127542640277 / 125000000000)
  | .inr (.inl (true, .inl (11, true))) => (-510362851961 / 500000000000)
  | .inr (.inl (true, .inl (12, false))) => (-510362851961 / 500000000000)
  | .inr (.inl (true, .inl (12, true))) => (-255277571407 / 250000000000)
  | .inr (.inl (true, .inl (13, false))) => (-255277571407 / 250000000000)
  | .inr (.inl (true, .inr (0, false))) => (73847753 / 125000000000)
  | .inr (.inl (true, .inr (1, false))) => (73847753 / 125000000000)
  | .inr (.inl (true, .inr (2, false))) => (73847753 / 125000000000)
  | .inr (.inl (true, .inr (3, false))) => (73847753 / 125000000000)
  | .inr (.inl (true, .inr (4, false))) => (-3644839747 / 125000000000)
  | .inr (.inl (true, .inr (4, true))) => (3464280373 / 200000000000)
  | .inr (.inl (true, .inr (5, false))) => (-3644839747 / 125000000000)
  | .inr (.inl (true, .inr (5, true))) => (3464280373 / 200000000000)
  | .inr (.inl (true, .inr (6, false))) => (-3644839747 / 125000000000)
  | .inr (.inl (true, .inr (6, true))) => (3464280373 / 200000000000)
  | .inr (.inl (true, .inr (7, false))) => (-2391714747 / 125000000000)
  | .inr (.inl (true, .inr (7, true))) => (3464280373 / 200000000000)
  | .inr (.inl (true, .inr (8, false))) => (-2391714747 / 125000000000)
  | .inr (.inl (true, .inr (8, true))) => (3464280373 / 200000000000)
  | .inr (.inl (true, .inr (9, false))) => (-2391714747 / 125000000000)
  | .inr (.inl (true, .inr (9, true))) => (3464280373 / 200000000000)
  | .inr (.inl (true, .inr (10, false))) => (-2391714747 / 125000000000)
  | .inr (.inl (true, .inr (10, true))) => (3464280373 / 200000000000)
  | .inr (.inl (true, .inr (11, false))) => (-2391714747 / 125000000000)
  | .inr (.inl (true, .inr (11, true))) => (3464280373 / 200000000000)
  | _ => 0

def certificate : UpperCertificate Row ℚ where
  multiplier := multipliers
  rowCap i := ((data.linearProblem.rows i).support (multipliers i)).getD 0
  residualBound := (316877 / 293256000000000000)

def bound : ℚ := (9406332511911368379 / 356802946000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : data.verifyTransportUpper certificate bound = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem payoff_pieces : ∀ h, (payout h).verifyPieces firstGrid.cell lastGrid.cell = true := by
  decide +kernel

theorem witness_gap :
    0 ≤ bound - (DufetelleMath.Examples.ArchivedSPXPrimal.AugustClose.Fixings03Memory.pairLeft.price DufetelleMath.Examples.ArchivedSPXPrimal.AugustClose.Fixings03Memory.contract - DufetelleMath.Examples.ArchivedSPXPrimal.AugustClose.Fixings03Memory.pairRight.price DufetelleMath.Examples.ArchivedSPXPrimal.AugustClose.Fixings03Memory.contract) ∧ bound - (DufetelleMath.Examples.ArchivedSPXPrimal.AugustClose.Fixings03Memory.pairLeft.price DufetelleMath.Examples.ArchivedSPXPrimal.AugustClose.Fixings03Memory.contract - DufetelleMath.Examples.ArchivedSPXPrimal.AugustClose.Fixings03Memory.pairRight.price DufetelleMath.Examples.ArchivedSPXPrimal.AugustClose.Fixings03Memory.contract) ≤ (1 / 100000 : ℚ) := by
  rw [DufetelleMath.Examples.ArchivedSPXPrimal.AugustClose.Fixings03Memory.price_gap]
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
  | .inl ((), .inl false) => (128401 / 125000)
  | .inl ((), .inr (.inl (⟨6, _⟩, true))) => (166252364659 / 500000000000)
  | .inl ((), .inr (.inr (.inl ⟨5, _⟩))) => (-1749090274773 / 1000000000000)
  | .inl ((), .inr (.inr (.inl ⟨6, _⟩))) => (166252364659 / 500000000000)
  | .inl ((), .inr (.inr (.inr ⟨0, _⟩))) => (658413 / 50000)
  | .inl ((), .inr (.inr (.inr ⟨1, _⟩))) => (-4958049409091 / 250000000000)
  | .inl ((), .inr (.inr (.inr ⟨2, _⟩))) => (2833171090909 / 500000000000)
  | .inl ((), .inr (.inr (.inr ⟨6, _⟩))) => (283317109091 / 200000000000)
  | .inr (.inl ((), .inl (0, false))) => (182999965909 / 500000000000)
  | .inr (.inl ((), .inl (2, false))) => (85668115909 / 500000000000)
  | .inr (.inl ((), .inl (2, true))) => (158644659091 / 1000000000000)
  | .inr (.inl ((), .inl (3, false))) => (158644659091 / 1000000000000)
  | .inr (.inl ((), .inl (3, true))) => (126915727273 / 1000000000000)
  | .inr (.inl ((), .inl (4, false))) => (126915727273 / 1000000000000)
  | .inr (.inl ((), .inl (4, true))) => (19037359091 / 200000000000)
  | .inr (.inl ((), .inl (5, false))) => (19037359091 / 200000000000)
  | .inr (.inl ((), .inl (5, true))) => (15864465909 / 250000000000)
  | .inr (.inl ((), .inl (6, false))) => (15864465909 / 250000000000)
  | .inr (.inl ((), .inl (6, true))) => (15864465909 / 500000000000)
  | .inr (.inl ((), .inl (7, false))) => (15864465909 / 500000000000)
  | .inr (.inl ((), .inr (0, false))) => (-182999965909 / 500000000000)
  | .inr (.inl ((), .inr (0, true))) => (283317109091 / 200000000000)
  | .inr (.inl ((), .inr (1, false))) => (-182999965909 / 500000000000)
  | .inr (.inl ((), .inr (1, true))) => (283317109091 / 200000000000)
  | .inr (.inl ((), .inr (2, false))) => (-182999965909 / 500000000000)
  | .inr (.inl ((), .inr (2, true))) => (283317109091 / 200000000000)
  | .inr (.inl ((), .inr (3, false))) => (-182999965909 / 500000000000)
  | .inr (.inl ((), .inr (3, true))) => (283317109091 / 200000000000)
  | .inr (.inl ((), .inr (4, false))) => (-182999965909 / 500000000000)
  | .inr (.inl ((), .inr (4, true))) => (283317109091 / 200000000000)
  | .inr (.inl ((), .inr (5, false))) => (-182999965909 / 500000000000)
  | .inr (.inl ((), .inr (5, true))) => (283317109091 / 200000000000)
  | .inr (.inl ((), .inr (6, false))) => (128401 / 125000)
  | .inr (.inl ((), .inr (7, false))) => (128401 / 125000)
  | .inr (.inl ((), .inr (8, false))) => (128401 / 125000)
  | .inr (.inl ((), .inr (9, false))) => (128401 / 125000)
  | .inr (.inl ((), .inr (10, false))) => (128401 / 125000)
  | .inr (.inl ((), .inr (11, false))) => (128401 / 125000)
  | _ => 0

def certificate : UpperCertificate Row ℚ where
  multiplier := multipliers
  rowCap i := ((data.linearProblem.rows i).support (multipliers i)).getD 0
  residualBound := (1003 / 1569725000000000)

def bound : ℚ := (192996210968241977 / 187487954000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : data.verifyTransportUpper certificate bound = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem payoff_pieces : ∀ h, (payout h).verifyPieces firstGrid.cell lastGrid.cell = true := by
  decide +kernel

theorem witness_gap :
    0 ≤ bound - (DufetelleMath.Examples.ArchivedSPXPrimal.AugustClose.Fixings12Autocall.highLaw.price DufetelleMath.Examples.ArchivedSPXPrimal.AugustClose.Fixings12Autocall.contract) ∧ bound - (DufetelleMath.Examples.ArchivedSPXPrimal.AugustClose.Fixings12Autocall.highLaw.price DufetelleMath.Examples.ArchivedSPXPrimal.AugustClose.Fixings12Autocall.contract) ≤ (1 / 100000 : ℚ) := by
  rw [DufetelleMath.Examples.ArchivedSPXPrimal.AugustClose.Fixings12Autocall.high_price]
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
  | .inl ((), .inl false) => (-128401 / 125000)
  | .inl ((), .inr (.inl (⟨5, _⟩, false))) => (769710370659 / 500000000000)
  | .inl ((), .inr (.inr (.inl ⟨4, _⟩))) => (769710370659 / 500000000000)
  | .inl ((), .inr (.inr (.inl ⟨5, _⟩))) => (-769710370659 / 500000000000)
  | .inl ((), .inr (.inr (.inr ⟨1, _⟩))) => (-1626080590909 / 250000000000)
  | .inl ((), .inr (.inr (.inr ⟨2, _⟩))) => (3750958909091 / 500000000000)
  | .inr (.inl ((), .inl (0, false))) => (530901 / 500000)
  | .inr (.inl ((), .inl (0, true))) => (190373590909 / 1000000000000)
  | .inr (.inl ((), .inl (1, false))) => (190373590909 / 1000000000000)
  | .inr (.inl ((), .inl (1, true))) => (176967 / 1000000)
  | .inr (.inl ((), .inr (0, false))) => (-530901 / 500000)
  | .inr (.inl ((), .inr (1, false))) => (-530901 / 500000)
  | .inr (.inl ((), .inr (2, false))) => (-530901 / 500000)
  | .inr (.inl ((), .inr (3, false))) => (-530901 / 500000)
  | .inr (.inl ((), .inr (4, false))) => (-530901 / 500000)
  | .inr (.inl ((), .inr (5, false))) => (-530901 / 500000)
  | .inr (.inl ((), .inr (6, false))) => (-128401 / 125000)
  | .inr (.inl ((), .inr (7, false))) => (-128401 / 125000)
  | .inr (.inl ((), .inr (8, false))) => (-128401 / 125000)
  | .inr (.inl ((), .inr (9, false))) => (-128401 / 125000)
  | .inr (.inl ((), .inr (10, false))) => (-128401 / 125000)
  | .inr (.inl ((), .inr (11, false))) => (-128401 / 125000)
  | _ => 0

def certificate : UpperCertificate Row ℚ where
  multiplier := multipliers
  rowCap i := ((data.linearProblem.rows i).support (multipliers i)).getD 0
  residualBound := (1 / 11000000000000)

def bound : ℚ := (-1556624444242155856727 / 1546775620500000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : data.verifyTransportUpper certificate bound = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem payoff_pieces : ∀ h, (payout h).verifyPieces firstGrid.cell lastGrid.cell = true := by
  decide +kernel

theorem witness_gap :
    0 ≤ bound - (-DufetelleMath.Examples.ArchivedSPXPrimal.AugustClose.Fixings12Autocall.lowLaw.price DufetelleMath.Examples.ArchivedSPXPrimal.AugustClose.Fixings12Autocall.contract) ∧ bound - (-DufetelleMath.Examples.ArchivedSPXPrimal.AugustClose.Fixings12Autocall.lowLaw.price DufetelleMath.Examples.ArchivedSPXPrimal.AugustClose.Fixings12Autocall.contract) ≤ (1 / 100000 : ℚ) := by
  rw [DufetelleMath.Examples.ArchivedSPXPrimal.AugustClose.Fixings12Autocall.low_price]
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
  | .inl ((), .inr (.inr (.inl ⟨5, _⟩))) => (-1738308065309 / 1000000000000)
  | .inl ((), .inr (.inr (.inr ⟨5, _⟩))) => (1485907552671 / 1000000000000)
  | .inl ((), .inr (.inr (.inr ⟨6, _⟩))) => (126200256319 / 500000000000)
  | .inr (.inl (false, .inl (0, false))) => (842098100469 / 500000000000)
  | .inr (.inl (false, .inl (0, true))) => (1037162366681 / 1000000000000)
  | .inr (.inl (false, .inl (1, false))) => (1037162366681 / 1000000000000)
  | .inr (.inl (false, .inl (1, true))) => (128401 / 125000)
  | .inr (.inl (false, .inl (2, false))) => (48167 / 40000)
  | .inr (.inl (false, .inl (2, true))) => (1188601028273 / 1000000000000)
  | .inr (.inl (false, .inl (3, false))) => (1188601028273 / 1000000000000)
  | .inr (.inl (false, .inl (3, true))) => (1149666098957 / 1000000000000)
  | .inr (.inl (false, .inl (4, false))) => (1149666098957 / 1000000000000)
  | .inr (.inl (false, .inl (4, true))) => (27768279241 / 25000000000)
  | .inr (.inl (false, .inl (5, false))) => (27768279241 / 25000000000)
  | .inr (.inl (false, .inl (5, true))) => (267949060081 / 250000000000)
  | .inr (.inl (false, .inl (6, false))) => (267949060081 / 250000000000)
  | .inr (.inl (false, .inl (6, true))) => (1032861311007 / 1000000000000)
  | .inr (.inl (false, .inl (7, false))) => (1032861311007 / 1000000000000)
  | .inr (.inl (false, .inl (7, true))) => (128401 / 125000)
  | .inr (.inl (false, .inl (8, false))) => (128401 / 125000)
  | .inr (.inl (false, .inl (8, true))) => (128401 / 125000)
  | .inr (.inl (false, .inl (9, false))) => (128401 / 125000)
  | .inr (.inl (false, .inl (9, true))) => (128401 / 125000)
  | .inr (.inl (false, .inl (10, false))) => (128401 / 125000)
  | .inr (.inl (false, .inl (10, true))) => (128401 / 125000)
  | .inr (.inl (false, .inl (11, false))) => (128401 / 125000)
  | .inr (.inl (false, .inl (11, true))) => (128401 / 125000)
  | .inr (.inl (false, .inl (12, false))) => (128401 / 125000)
  | .inr (.inl (false, .inr (0, false))) => (-842098100469 / 500000000000)
  | .inr (.inl (false, .inr (0, true))) => (1738308065309 / 1000000000000)
  | .inr (.inl (false, .inr (1, false))) => (-842098100469 / 500000000000)
  | .inr (.inl (false, .inr (1, true))) => (1738308065309 / 1000000000000)
  | .inr (.inl (false, .inr (2, false))) => (-842098100469 / 500000000000)
  | .inr (.inl (false, .inr (2, true))) => (1738308065309 / 1000000000000)
  | .inr (.inl (false, .inr (3, false))) => (-842098100469 / 500000000000)
  | .inr (.inl (false, .inr (3, true))) => (1738308065309 / 1000000000000)
  | .inr (.inl (false, .inr (4, false))) => (-842098100469 / 500000000000)
  | .inr (.inl (false, .inr (4, true))) => (1738308065309 / 1000000000000)
  | .inr (.inl (false, .inr (5, false))) => (-842098100469 / 500000000000)
  | .inr (.inl (false, .inr (5, true))) => (1738308065309 / 1000000000000)
  | .inr (.inl (true, .inl (0, false))) => (17297 / 500000)
  | .inr (.inl (true, .inl (0, true))) => (-836834409091 / 1000000000000)
  | .inr (.inl (true, .inl (1, false))) => (-836834409091 / 1000000000000)
  | .inr (.inl (true, .inl (1, true))) => (-850241 / 1000000)
  | .inr (.inl (true, .inl (2, false))) => (-128401 / 125000)
  | .inr (.inl (true, .inl (2, true))) => (-128401 / 125000)
  | .inr (.inl (true, .inl (3, false))) => (-128401 / 125000)
  | .inr (.inl (true, .inl (3, true))) => (-128401 / 125000)
  | .inr (.inl (true, .inl (4, false))) => (-128401 / 125000)
  | .inr (.inl (true, .inl (4, true))) => (-128401 / 125000)
  | .inr (.inl (true, .inl (5, false))) => (-128401 / 125000)
  | .inr (.inl (true, .inl (5, true))) => (-128401 / 125000)
  | .inr (.inl (true, .inl (6, false))) => (-128401 / 125000)
  | .inr (.inl (true, .inl (6, true))) => (-128401 / 125000)
  | .inr (.inl (true, .inl (7, false))) => (-128401 / 125000)
  | .inr (.inl (true, .inl (7, true))) => (-128401 / 125000)
  | .inr (.inl (true, .inl (8, false))) => (-128401 / 125000)
  | .inr (.inl (true, .inl (8, true))) => (-128401 / 125000)
  | .inr (.inl (true, .inl (9, false))) => (-128401 / 125000)
  | .inr (.inl (true, .inl (9, true))) => (-128401 / 125000)
  | .inr (.inl (true, .inl (10, false))) => (-128401 / 125000)
  | .inr (.inl (true, .inl (10, true))) => (-128401 / 125000)
  | .inr (.inl (true, .inl (11, false))) => (-128401 / 125000)
  | .inr (.inl (true, .inl (11, true))) => (-128401 / 125000)
  | .inr (.inl (true, .inl (12, false))) => (-128401 / 125000)
  | .inr (.inl (true, .inr (0, false))) => (-17297 / 500000)
  | .inr (.inl (true, .inr (1, false))) => (-17297 / 500000)
  | .inr (.inl (true, .inr (2, false))) => (-17297 / 500000)
  | .inr (.inl (true, .inr (3, false))) => (-17297 / 500000)
  | .inr (.inl (true, .inr (4, false))) => (-17297 / 500000)
  | .inr (.inl (true, .inr (5, false))) => (-17297 / 500000)
  | _ => 0

def certificate : UpperCertificate Row ℚ where
  multiplier := multipliers
  rowCap i := ((data.linearProblem.rows i).support (multipliers i)).getD 0
  residualBound := (7187 / 6270600000000000)

def bound : ℚ := (1175602997484772467 / 131241567800000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : data.verifyTransportUpper certificate bound = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem payoff_pieces : ∀ h, (payout h).verifyPieces firstGrid.cell lastGrid.cell = true := by
  decide +kernel

theorem witness_gap :
    0 ≤ bound - (DufetelleMath.Examples.ArchivedSPXPrimal.AugustClose.Fixings12Autocall.pairLeft.price DufetelleMath.Examples.ArchivedSPXPrimal.AugustClose.Fixings12Autocall.contract - DufetelleMath.Examples.ArchivedSPXPrimal.AugustClose.Fixings12Autocall.pairRight.price DufetelleMath.Examples.ArchivedSPXPrimal.AugustClose.Fixings12Autocall.contract) ∧ bound - (DufetelleMath.Examples.ArchivedSPXPrimal.AugustClose.Fixings12Autocall.pairLeft.price DufetelleMath.Examples.ArchivedSPXPrimal.AugustClose.Fixings12Autocall.contract - DufetelleMath.Examples.ArchivedSPXPrimal.AugustClose.Fixings12Autocall.pairRight.price DufetelleMath.Examples.ArchivedSPXPrimal.AugustClose.Fixings12Autocall.contract) ≤ (1 / 100000 : ℚ) := by
  rw [DufetelleMath.Examples.ArchivedSPXPrimal.AugustClose.Fixings12Autocall.price_gap]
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
  | .inl ((), .inl false) => (1017331 / 1000000)
  | .inl ((), .inr (.inl (⟨4, _⟩, false))) => (3536555709 / 6250000000)
  | .inl ((), .inr (.inl (⟨5, _⟩, true))) => (3536555709 / 31250000000)
  | .inl ((), .inr (.inl (⟨7, _⟩, true))) => (262960111667 / 1000000000000)
  | .inl ((), .inr (.inr (.inl ⟨3, _⟩))) => (-679018696129 / 1000000000000)
  | .inl ((), .inr (.inr (.inl ⟨4, _⟩))) => (3536555709 / 31250000000)
  | .inl ((), .inr (.inr (.inl ⟨5, _⟩))) => (-1257175765777 / 1000000000000)
  | .inl ((), .inr (.inr (.inl ⟨6, _⟩))) => (262960111667 / 1000000000000)
  | .inl ((), .inr (.inr (.inr ⟨0, _⟩))) => (73157 / 10000)
  | .inl ((), .inr (.inr (.inr ⟨1, _⟩))) => (-2711606289387 / 250000000000)
  | .inl ((), .inr (.inr (.inr ⟨2, _⟩))) => (4834959104481 / 1000000000000)
  | .inl ((), .inr (.inr (.inr ⟨3, _⟩))) => (-1077567488039 / 500000000000)
  | .inl ((), .inr (.inr (.inr ⟨4, _⟩))) => (419154488039 / 1000000000000)
  | .inl ((), .inr (.inr (.inr ⟨6, _⟩))) => (994215654111 / 1000000000000)
  | .inr (.inl ((), .inl (0, false))) => (491332996833 / 1000000000000)
  | .inr (.inl ((), .inl (1, true))) => (45378015409 / 500000000000)
  | .inr (.inl ((), .inl (2, false))) => (45378015409 / 500000000000)
  | .inr (.inl ((), .inl (2, true))) => (151260051363 / 1000000000000)
  | .inr (.inl ((), .inl (3, false))) => (151260051363 / 1000000000000)
  | .inr (.inl ((), .inl (3, true))) => (59579967273 / 1000000000000)
  | .inr (.inl ((), .inl (4, false))) => (59579967273 / 1000000000000)
  | .inr (.inl ((), .inl (4, true))) => (18217827621 / 250000000000)
  | .inr (.inl ((), .inl (5, false))) => (18217827621 / 250000000000)
  | .inr (.inl ((), .inl (5, true))) => (76194146287 / 1000000000000)
  | .inr (.inl ((), .inl (6, false))) => (76194146287 / 1000000000000)
  | .inr (.inl ((), .inl (6, true))) => (11134308409 / 250000000000)
  | .inr (.inl ((), .inl (7, false))) => (11134308409 / 250000000000)
  | .inr (.inl ((), .inl (7, true))) => (11134308409 / 500000000000)
  | .inr (.inl ((), .inl (8, false))) => (11134308409 / 500000000000)
  | .inr (.inl ((), .inr (0, false))) => (-491332996833 / 1000000000000)
  | .inr (.inl ((), .inr (0, true))) => (1560064567551 / 1000000000000)
  | .inr (.inl ((), .inr (1, false))) => (-491332996833 / 1000000000000)
  | .inr (.inl ((), .inr (1, true))) => (1560064567551 / 1000000000000)
  | .inr (.inl ((), .inr (2, false))) => (-491332996833 / 1000000000000)
  | .inr (.inl ((), .inr (2, true))) => (1560064567551 / 1000000000000)
  | .inr (.inl ((), .inr (3, false))) => (-491332996833 / 1000000000000)
  | .inr (.inl ((), .inr (3, true))) => (1560064567551 / 1000000000000)
  | .inr (.inl ((), .inr (4, false))) => (2511733949 / 62500000000)
  | .inr (.inl ((), .inr (4, true))) => (994215654111 / 1000000000000)
  | .inr (.inl ((), .inr (5, false))) => (2511733949 / 62500000000)
  | .inr (.inl ((), .inr (5, true))) => (994215654111 / 1000000000000)
  | .inr (.inl ((), .inr (6, false))) => (2511733949 / 62500000000)
  | .inr (.inl ((), .inr (6, true))) => (994215654111 / 1000000000000)
  | .inr (.inl ((), .inr (7, false))) => (1017331 / 1000000)
  | .inr (.inl ((), .inr (8, false))) => (1017331 / 1000000)
  | .inr (.inl ((), .inr (9, false))) => (1017331 / 1000000)
  | .inr (.inl ((), .inr (10, false))) => (1017331 / 1000000)
  | .inr (.inl ((), .inr (11, false))) => (1017331 / 1000000)
  | .inr (.inl ((), .inr (12, false))) => (1017331 / 1000000)
  | _ => 0

def certificate : UpperCertificate Row ℚ where
  multiplier := multipliers
  rowCap i := ((data.linearProblem.rows i).support (multipliers i)).getD 0
  residualBound := (1 / 1000000000000)

def bound : ℚ := (6978184746082851696137 / 6890182309500000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : data.verifyTransportUpper certificate bound = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem payoff_pieces : ∀ h, (payout h).verifyPieces firstGrid.cell lastGrid.cell = true := by
  decide +kernel

theorem witness_gap :
    0 ≤ bound - (DufetelleMath.Examples.ArchivedSPXPrimal.AugustClose.Fixings12Memory.highLaw.price DufetelleMath.Examples.ArchivedSPXPrimal.AugustClose.Fixings12Memory.contract) ∧ bound - (DufetelleMath.Examples.ArchivedSPXPrimal.AugustClose.Fixings12Memory.highLaw.price DufetelleMath.Examples.ArchivedSPXPrimal.AugustClose.Fixings12Memory.contract) ≤ (1 / 100000 : ℚ) := by
  rw [DufetelleMath.Examples.ArchivedSPXPrimal.AugustClose.Fixings12Memory.high_price]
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
  | .inl ((), .inl false) => (-1017331 / 1000000)
  | .inl ((), .inr (.inl (⟨5, _⟩, true))) => (1318569 / 1000000)
  | .inl ((), .inr (.inl (⟨6, _⟩, false))) => (555010705351 / 500000000000)
  | .inl ((), .inr (.inr (.inl ⟨3, _⟩))) => (-1318569 / 1000000)
  | .inl ((), .inr (.inr (.inl ⟨4, _⟩))) => (1214295205351 / 500000000000)
  | .inl ((), .inr (.inr (.inl ⟨5, _⟩))) => (-555010705351 / 500000000000)
  | .inl ((), .inr (.inr (.inr ⟨1, _⟩))) => (-748196590909 / 250000000000)
  | .inl ((), .inr (.inr (.inr ⟨2, _⟩))) => (1995190909091 / 500000000000)
  | .inl ((), .inr (.inr (.inr ⟨3, _⟩))) => (-658413 / 500000)
  | .inl ((), .inr (.inr (.inr ⟨4, _⟩))) => (658413 / 500000)
  | .inr (.inl ((), .inl (0, false))) => (2025289 / 2000000)
  | .inr (.inl ((), .inl (0, true))) => (141216090909 / 1000000000000)
  | .inr (.inl ((), .inl (1, false))) => (141216090909 / 1000000000000)
  | .inr (.inl ((), .inl (1, true))) => (255619 / 2000000)
  | .inr (.inl ((), .inl (2, false))) => (58989 / 2000000)
  | .inr (.inl ((), .inl (2, true))) => (58989 / 2000000)
  | .inr (.inl ((), .inl (3, false))) => (58989 / 2000000)
  | .inr (.inl ((), .inl (3, true))) => (58989 / 2000000)
  | .inr (.inl ((), .inl (4, false))) => (58989 / 2000000)
  | .inr (.inl ((), .inl (4, true))) => (58989 / 2000000)
  | .inr (.inl ((), .inl (5, true))) => (58989 / 2000000)
  | .inr (.inl ((), .inl (6, false))) => (58989 / 2000000)
  | .inr (.inl ((), .inr (0, false))) => (-2025289 / 2000000)
  | .inr (.inl ((), .inr (1, false))) => (-2025289 / 2000000)
  | .inr (.inl ((), .inr (2, false))) => (-2025289 / 2000000)
  | .inr (.inl ((), .inr (3, false))) => (-2025289 / 2000000)
  | .inr (.inl ((), .inr (4, false))) => (-2025289 / 2000000)
  | .inr (.inl ((), .inr (5, false))) => (-2084551 / 2000000)
  | .inr (.inl ((), .inr (6, false))) => (-2084551 / 2000000)
  | .inr (.inl ((), .inr (7, false))) => (-1017331 / 1000000)
  | .inr (.inl ((), .inr (8, false))) => (-1017331 / 1000000)
  | .inr (.inl ((), .inr (9, false))) => (-1017331 / 1000000)
  | .inr (.inl ((), .inr (10, false))) => (-1017331 / 1000000)
  | .inr (.inl ((), .inr (11, false))) => (-1017331 / 1000000)
  | .inr (.inl ((), .inr (12, false))) => (-1017331 / 1000000)
  | _ => 0

def certificate : UpperCertificate Row ℚ where
  multiplier := multipliers
  rowCap i := ((data.linearProblem.rows i).support (multipliers i)).getD 0
  residualBound := (1 / 11000000000000)

def bound : ℚ := (-1533089121870484612967 / 1546775620500000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : data.verifyTransportUpper certificate bound = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem payoff_pieces : ∀ h, (payout h).verifyPieces firstGrid.cell lastGrid.cell = true := by
  decide +kernel

theorem witness_gap :
    0 ≤ bound - (-DufetelleMath.Examples.ArchivedSPXPrimal.AugustClose.Fixings12Memory.lowLaw.price DufetelleMath.Examples.ArchivedSPXPrimal.AugustClose.Fixings12Memory.contract) ∧ bound - (-DufetelleMath.Examples.ArchivedSPXPrimal.AugustClose.Fixings12Memory.lowLaw.price DufetelleMath.Examples.ArchivedSPXPrimal.AugustClose.Fixings12Memory.contract) ≤ (1 / 100000 : ℚ) := by
  rw [DufetelleMath.Examples.ArchivedSPXPrimal.AugustClose.Fixings12Memory.low_price]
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
  | .inl ((), .inl false) => (-9154785293 / 500000000000)
  | .inl ((), .inl true) => (4170704707 / 250000000000)
  | .inl ((), .inr (.inl (⟨4, _⟩, false))) => (564435370361 / 1000000000000)
  | .inl ((), .inr (.inl (⟨5, _⟩, true))) => (14110884259 / 125000000000)
  | .inl ((), .inr (.inl (⟨12, _⟩, false))) => (4170704707 / 250000000000)
  | .inl ((), .inr (.inr (.inl ⟨3, _⟩))) => (-677322444433 / 1000000000000)
  | .inl ((), .inr (.inr (.inl ⟨4, _⟩))) => (14110884259 / 125000000000)
  | .inl ((), .inr (.inr (.inl ⟨5, _⟩))) => (-220051677429 / 200000000000)
  | .inl ((), .inr (.inr (.inr ⟨0, _⟩))) => (77294810811 / 1000000000000)
  | .inl ((), .inr (.inr (.inr ⟨2, _⟩))) => (503823378379 / 1000000000000)
  | .inl ((), .inr (.inr (.inr ⟨3, _⟩))) => (-717361209621 / 1000000000000)
  | .inl ((), .inr (.inr (.inr ⟨4, _⟩))) => (700678390793 / 1000000000000)
  | .inl ((), .inr (.inr (.inr ⟨5, _⟩))) => (117562752539 / 125000000000)
  | .inl ((), .inr (.inr (.inr ⟨6, _⟩))) => (159756366833 / 1000000000000)
  | .inl ((), .inr (.inr (.inr ⟨10, _⟩))) => (4170704707 / 250000000000)
  | .inr (.inl (false, .inl (0, false))) => (811361813609 / 500000000000)
  | .inr (.inl (false, .inl (0, true))) => (1025421090993 / 1000000000000)
  | .inr (.inl (false, .inl (1, false))) => (1025421090993 / 1000000000000)
  | .inr (.inl (false, .inl (1, true))) => (254317644713 / 250000000000)
  | .inr (.inl (false, .inl (2, false))) => (278636705301 / 250000000000)
  | .inr (.inl (false, .inl (2, true))) => (1099482914073 / 1000000000000)
  | .inr (.inl (false, .inl (3, false))) => (1099482914073 / 1000000000000)
  | .inr (.inl (false, .inl (3, true))) => (1065285671737 / 1000000000000)
  | .inr (.inl (false, .inl (4, false))) => (1065285671737 / 1000000000000)
  | .inr (.inl (false, .inl (4, true))) => (1045570647277 / 1000000000000)
  | .inr (.inl (false, .inl (5, false))) => (545342165991 / 500000000000)
  | .inr (.inl (false, .inl (5, true))) => (67697023651 / 62500000000)
  | .inr (.inl (false, .inl (6, false))) => (67697023651 / 62500000000)
  | .inr (.inl (false, .inl (6, true))) => (1045492610587 / 1000000000000)
  | .inr (.inl (false, .inl (7, false))) => (1045492610587 / 1000000000000)
  | .inr (.inl (false, .inl (7, true))) => (255212207503 / 250000000000)
  | .inr (.inl (false, .inl (8, false))) => (255212207503 / 250000000000)
  | .inr (.inl (false, .inl (8, true))) => (254317644713 / 250000000000)
  | .inr (.inl (false, .inl (9, false))) => (254317644713 / 250000000000)
  | .inr (.inl (false, .inl (9, true))) => (254317644713 / 250000000000)
  | .inr (.inl (false, .inl (10, false))) => (254317644713 / 250000000000)
  | .inr (.inl (false, .inl (10, true))) => (254317644713 / 250000000000)
  | .inr (.inl (false, .inl (11, false))) => (254317644713 / 250000000000)
  | .inr (.inl (false, .inl (11, true))) => (254317644713 / 250000000000)
  | .inr (.inl (false, .inl (12, false))) => (254317644713 / 250000000000)
  | .inr (.inl (false, .inl (12, true))) => (254317644713 / 250000000000)
  | .inr (.inl (false, .inl (13, false))) => (254317644713 / 250000000000)
  | .inr (.inl (false, .inr (0, false))) => (-811361813609 / 500000000000)
  | .inr (.inl (false, .inr (0, true))) => (840688288167 / 500000000000)
  | .inr (.inl (false, .inr (1, false))) => (-811361813609 / 500000000000)
  | .inr (.inl (false, .inr (1, true))) => (840688288167 / 500000000000)
  | .inr (.inl (false, .inr (2, false))) => (-811361813609 / 500000000000)
  | .inr (.inl (false, .inr (2, true))) => (840688288167 / 500000000000)
  | .inr (.inl (false, .inr (3, false))) => (-811361813609 / 500000000000)
  | .inr (.inl (false, .inr (3, true))) => (840688288167 / 500000000000)
  | .inr (.inl (false, .inr (4, false))) => (-531449837659 / 500000000000)
  | .inr (.inl (false, .inr (4, true))) => (220051677429 / 200000000000)
  | .inr (.inl (false, .inr (5, false))) => (-531449837659 / 500000000000)
  | .inr (.inl (false, .inr (5, true))) => (220051677429 / 200000000000)
  | .inr (.inl (false, .inr (6, false))) => (-531449837659 / 500000000000)
  | .inr (.inl (false, .inr (6, true))) => (220051677429 / 200000000000)
  | .inr (.inl (false, .inr (7, false))) => (15105287 / 250000000000)
  | .inr (.inl (false, .inr (8, false))) => (15105287 / 250000000000)
  | .inr (.inl (false, .inr (9, false))) => (15105287 / 250000000000)
  | .inr (.inl (false, .inr (10, false))) => (15105287 / 250000000000)
  | .inr (.inl (false, .inr (11, false))) => (15105287 / 250000000000)
  | .inr (.inl (false, .inr (12, false))) => (15105287 / 250000000000)
  | .inr (.inl (true, .inl (0, false))) => (6841745867 / 500000000000)
  | .inr (.inl (true, .inl (0, true))) => (-857744917357 / 1000000000000)
  | .inr (.inl (true, .inl (1, false))) => (-857744917357 / 1000000000000)
  | .inr (.inl (true, .inl (1, true))) => (-435575754133 / 500000000000)
  | .inr (.inl (true, .inl (2, false))) => (-484213875309 / 500000000000)
  | .inr (.inl (true, .inl (2, true))) => (-12096690569 / 12500000000)
  | .inr (.inl (true, .inl (3, false))) => (-12096690569 / 12500000000)
  | .inr (.inl (true, .inl (3, true))) => (-484733254133 / 500000000000)
  | .inr (.inl (true, .inl (4, false))) => (-484733254133 / 500000000000)
  | .inr (.inl (true, .inl (4, true))) => (-484733254133 / 500000000000)
  | .inr (.inl (true, .inl (5, false))) => (-101458019297 / 100000000000)
  | .inr (.inl (true, .inl (5, true))) => (-1014654925911 / 1000000000000)
  | .inr (.inl (true, .inl (6, false))) => (-3162428111 / 3125000000)
  | .inr (.inl (true, .inl (6, true))) => (-1015028590617 / 1000000000000)
  | .inr (.inl (true, .inl (7, false))) => (-1015028590617 / 1000000000000)
  | .inr (.inl (true, .inl (7, true))) => (-1015402255323 / 1000000000000)
  | .inr (.inl (true, .inl (8, false))) => (-1015402255323 / 1000000000000)
  | .inr (.inl (true, .inl (8, true))) => (-1015775920029 / 1000000000000)
  | .inr (.inl (true, .inl (9, false))) => (-1015775920029 / 1000000000000)
  | .inr (.inl (true, .inl (9, true))) => (-203229916947 / 200000000000)
  | .inr (.inl (true, .inl (10, false))) => (-203229916947 / 200000000000)
  | .inr (.inl (true, .inl (10, true))) => (-1016523249441 / 1000000000000)
  | .inr (.inl (true, .inl (11, false))) => (-1016523249441 / 1000000000000)
  | .inr (.inl (true, .inl (11, true))) => (-1016896914147 / 1000000000000)
  | .inr (.inl (true, .inl (12, false))) => (-1016896914147 / 1000000000000)
  | .inr (.inl (true, .inl (12, true))) => (-254317644713 / 250000000000)
  | .inr (.inl (true, .inl (13, false))) => (-254317644713 / 250000000000)
  | .inr (.inl (true, .inr (0, false))) => (-6841745867 / 500000000000)
  | .inr (.inl (true, .inr (1, false))) => (-6841745867 / 500000000000)
  | .inr (.inl (true, .inr (2, false))) => (-6841745867 / 500000000000)
  | .inr (.inl (true, .inr (3, false))) => (-6841745867 / 500000000000)
  | .inr (.inl (true, .inr (4, false))) => (-21657245867 / 500000000000)
  | .inr (.inl (true, .inr (4, true))) => (4170704707 / 250000000000)
  | .inr (.inl (true, .inr (5, false))) => (-21657245867 / 500000000000)
  | .inr (.inl (true, .inr (5, true))) => (4170704707 / 250000000000)
  | .inr (.inl (true, .inr (6, false))) => (-21657245867 / 500000000000)
  | .inr (.inl (true, .inr (6, true))) => (4170704707 / 250000000000)
  | .inr (.inl (true, .inr (7, false))) => (-9184995867 / 500000000000)
  | .inr (.inl (true, .inr (7, true))) => (4170704707 / 250000000000)
  | .inr (.inl (true, .inr (8, false))) => (-9184995867 / 500000000000)
  | .inr (.inl (true, .inr (8, true))) => (4170704707 / 250000000000)
  | .inr (.inl (true, .inr (9, false))) => (-9184995867 / 500000000000)
  | .inr (.inl (true, .inr (9, true))) => (4170704707 / 250000000000)
  | .inr (.inl (true, .inr (10, false))) => (-9184995867 / 500000000000)
  | .inr (.inl (true, .inr (10, true))) => (4170704707 / 250000000000)
  | .inr (.inl (true, .inr (11, false))) => (-9184995867 / 500000000000)
  | .inr (.inl (true, .inr (11, true))) => (4170704707 / 250000000000)
  | _ => 0

def certificate : UpperCertificate Row ℚ where
  multiplier := multipliers
  rowCap i := ((data.linearProblem.rows i).support (multipliers i)).getD 0
  residualBound := (10923 / 10451000000000000)

def bound : ℚ := (64187370314495745077 / 6890182309500000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : data.verifyTransportUpper certificate bound = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem payoff_pieces : ∀ h, (payout h).verifyPieces firstGrid.cell lastGrid.cell = true := by
  decide +kernel

theorem witness_gap :
    0 ≤ bound - (DufetelleMath.Examples.ArchivedSPXPrimal.AugustClose.Fixings12Memory.pairLeft.price DufetelleMath.Examples.ArchivedSPXPrimal.AugustClose.Fixings12Memory.contract - DufetelleMath.Examples.ArchivedSPXPrimal.AugustClose.Fixings12Memory.pairRight.price DufetelleMath.Examples.ArchivedSPXPrimal.AugustClose.Fixings12Memory.contract) ∧ bound - (DufetelleMath.Examples.ArchivedSPXPrimal.AugustClose.Fixings12Memory.pairLeft.price DufetelleMath.Examples.ArchivedSPXPrimal.AugustClose.Fixings12Memory.contract - DufetelleMath.Examples.ArchivedSPXPrimal.AugustClose.Fixings12Memory.pairRight.price DufetelleMath.Examples.ArchivedSPXPrimal.AugustClose.Fixings12Memory.contract) ≤ (1 / 100000 : ℚ) := by
  rw [DufetelleMath.Examples.ArchivedSPXPrimal.AugustClose.Fixings12Memory.price_gap]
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
  | .inl ((), .inl false) => (128401 / 125000)
  | .inl ((), .inr (.inr (.inl ⟨5, _⟩))) => (-207774509091 / 200000000000)
  | .inl ((), .inr (.inr (.inr ⟨0, _⟩))) => (2569053 / 250000)
  | .inl ((), .inr (.inr (.inr ⟨1, _⟩))) => (-3960279590909 / 250000000000)
  | .inl ((), .inr (.inr (.inr ⟨2, _⟩))) => (2263016909091 / 500000000000)
  | .inl ((), .inr (.inr (.inr ⟨6, _⟩))) => (483057090909 / 1000000000000)
  | .inl ((), .inr (.inr (.inr ⟨7, _⟩))) => (111163090909 / 200000000000)
  | .inr (.inl ((), .inl (2, false))) => (136895726171 / 1000000000000)
  | .inr (.inl ((), .inl (2, true))) => (63834710187 / 500000000000)
  | .inr (.inl ((), .inl (3, false))) => (63834710187 / 500000000000)
  | .inr (.inl ((), .inl (3, true))) => (26150913971 / 250000000000)
  | .inr (.inl ((), .inl (4, false))) => (26150913971 / 250000000000)
  | .inr (.inl ((), .inl (4, true))) => (81537891393 / 1000000000000)
  | .inr (.inl ((), .inl (5, false))) => (81537891393 / 1000000000000)
  | .inr (.inl ((), .inl (5, true))) => (29236063451 / 500000000000)
  | .inr (.inl ((), .inl (6, false))) => (29236063451 / 500000000000)
  | .inr (.inl ((), .inl (6, true))) => (8851590603 / 250000000000)
  | .inr (.inl ((), .inl (7, false))) => (8851590603 / 250000000000)
  | .inr (.inl ((), .inl (7, true))) => (12340597921 / 1000000000000)
  | .inr (.inl ((), .inl (8, false))) => (12340597921 / 1000000000000)
  | .inr (.inl ((), .inr (0, true))) => (207774509091 / 200000000000)
  | .inr (.inl ((), .inr (1, true))) => (207774509091 / 200000000000)
  | .inr (.inl ((), .inr (2, true))) => (207774509091 / 200000000000)
  | .inr (.inl ((), .inr (3, true))) => (207774509091 / 200000000000)
  | .inr (.inl ((), .inr (4, true))) => (207774509091 / 200000000000)
  | .inr (.inl ((), .inr (5, true))) => (207774509091 / 200000000000)
  | .inr (.inl ((), .inr (6, false))) => (128401 / 125000)
  | .inr (.inl ((), .inr (7, false))) => (128401 / 125000)
  | .inr (.inl ((), .inr (8, false))) => (128401 / 125000)
  | .inr (.inl ((), .inr (9, false))) => (128401 / 125000)
  | .inr (.inl ((), .inr (10, false))) => (128401 / 125000)
  | .inr (.inl ((), .inr (11, false))) => (128401 / 125000)
  | _ => 0

def certificate : UpperCertificate Row ℚ where
  multiplier := multipliers
  rowCap i := ((data.linearProblem.rows i).support (multipliers i)).getD 0
  residualBound := (1411 / 3139450000000000)

def bound : ℚ := (266922647471670202897 / 260156039500000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : data.verifyTransportUpper certificate bound = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem payoff_pieces : ∀ h, (payout h).verifyPieces firstGrid.cell lastGrid.cell = true := by
  decide +kernel

theorem witness_gap :
    0 ≤ bound - (DufetelleMath.Examples.ArchivedSPXPrimal.AugustClose.Fixings13Autocall.highLaw.price DufetelleMath.Examples.ArchivedSPXPrimal.AugustClose.Fixings13Autocall.contract) ∧ bound - (DufetelleMath.Examples.ArchivedSPXPrimal.AugustClose.Fixings13Autocall.highLaw.price DufetelleMath.Examples.ArchivedSPXPrimal.AugustClose.Fixings13Autocall.contract) ≤ (1 / 100000 : ℚ) := by
  rw [DufetelleMath.Examples.ArchivedSPXPrimal.AugustClose.Fixings13Autocall.high_price]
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
  | .inl ((), .inl false) => (-128401 / 125000)
  | .inl ((), .inr (.inl (⟨5, _⟩, false))) => (1027585817151 / 1000000000000)
  | .inl ((), .inr (.inr (.inl ⟨4, _⟩))) => (1027585817151 / 1000000000000)
  | .inl ((), .inr (.inr (.inl ⟨5, _⟩))) => (-1027585817151 / 1000000000000)
  | .inl ((), .inr (.inr (.inr ⟨1, _⟩))) => (-3245255909091 / 500000000000)
  | .inl ((), .inr (.inr (.inr ⟨2, _⟩))) => (7485989090909 / 1000000000000)
  | .inr (.inl ((), .inl (0, false))) => (10503 / 10000)
  | .inr (.inl ((), .inl (0, true))) => (47077840909 / 250000000000)
  | .inr (.inl ((), .inl (1, false))) => (47077840909 / 250000000000)
  | .inr (.inl ((), .inl (1, true))) => (3501 / 20000)
  | .inr (.inl ((), .inr (0, false))) => (-10503 / 10000)
  | .inr (.inl ((), .inr (1, false))) => (-10503 / 10000)
  | .inr (.inl ((), .inr (2, false))) => (-10503 / 10000)
  | .inr (.inl ((), .inr (3, false))) => (-10503 / 10000)
  | .inr (.inl ((), .inr (4, false))) => (-10503 / 10000)
  | .inr (.inl ((), .inr (5, false))) => (-10503 / 10000)
  | .inr (.inl ((), .inr (6, false))) => (-128401 / 125000)
  | .inr (.inl ((), .inr (7, false))) => (-128401 / 125000)
  | .inr (.inl ((), .inr (8, false))) => (-128401 / 125000)
  | .inr (.inl ((), .inr (9, false))) => (-128401 / 125000)
  | .inr (.inl ((), .inr (10, false))) => (-128401 / 125000)
  | .inr (.inl ((), .inr (11, false))) => (-128401 / 125000)
  | _ => 0

def certificate : UpperCertificate Row ℚ where
  multiplier := multipliers
  rowCap i := ((data.linearProblem.rows i).support (multipliers i)).getD 0
  residualBound := (1 / 2750000000000)

def bound : ℚ := (-1879234014892456089127 / 1890776929937500000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : data.verifyTransportUpper certificate bound = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem payoff_pieces : ∀ h, (payout h).verifyPieces firstGrid.cell lastGrid.cell = true := by
  decide +kernel

theorem witness_gap :
    0 ≤ bound - (-DufetelleMath.Examples.ArchivedSPXPrimal.AugustClose.Fixings13Autocall.lowLaw.price DufetelleMath.Examples.ArchivedSPXPrimal.AugustClose.Fixings13Autocall.contract) ∧ bound - (-DufetelleMath.Examples.ArchivedSPXPrimal.AugustClose.Fixings13Autocall.lowLaw.price DufetelleMath.Examples.ArchivedSPXPrimal.AugustClose.Fixings13Autocall.contract) ≤ (1 / 100000 : ℚ) := by
  rw [DufetelleMath.Examples.ArchivedSPXPrimal.AugustClose.Fixings13Autocall.low_price]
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
  | .inl ((), .inr (.inl (⟨5, _⟩, false))) => (650997140487 / 1000000000000)
  | .inl ((), .inr (.inr (.inl ⟨4, _⟩))) => (650997140487 / 1000000000000)
  | .inl ((), .inr (.inr (.inl ⟨5, _⟩))) => (-25807185847 / 12500000000)
  | .inl ((), .inr (.inr (.inr ⟨0, _⟩))) => (209050227273 / 500000000000)
  | .inl ((), .inr (.inr (.inr ⟨1, _⟩))) => (-836200909091 / 1000000000000)
  | .inl ((), .inr (.inr (.inr ⟨2, _⟩))) => (209050227273 / 500000000000)
  | .inl ((), .inr (.inr (.inr ⟨6, _⟩))) => (1413577727273 / 1000000000000)
  | .inr (.inl (false, .inl (0, false))) => (1389243227273 / 1000000000000)
  | .inr (.inl (false, .inl (0, true))) => (128401 / 125000)
  | .inr (.inl (false, .inl (1, false))) => (128401 / 125000)
  | .inr (.inl (false, .inl (1, true))) => (128401 / 125000)
  | .inr (.inl (false, .inl (2, false))) => (1196688227273 / 1000000000000)
  | .inr (.inl (false, .inl (2, true))) => (296033534091 / 250000000000)
  | .inr (.inl (false, .inl (3, false))) => (296033534091 / 250000000000)
  | .inr (.inl (false, .inl (3, true))) => (1152748909091 / 1000000000000)
  | .inr (.inl (false, .inl (4, false))) => (1152748909091 / 1000000000000)
  | .inr (.inl (false, .inl (4, true))) => (560681840909 / 500000000000)
  | .inr (.inl (false, .inl (5, false))) => (560681840909 / 500000000000)
  | .inr (.inl (false, .inl (5, true))) => (217995690909 / 200000000000)
  | .inr (.inl (false, .inl (6, false))) => (217995690909 / 200000000000)
  | .inr (.inl (false, .inl (6, true))) => (1058593227273 / 1000000000000)
  | .inr (.inl (false, .inl (7, false))) => (1058593227273 / 1000000000000)
  | .inr (.inl (false, .inl (7, true))) => (128401 / 125000)
  | .inr (.inl (false, .inl (8, false))) => (128401 / 125000)
  | .inr (.inl (false, .inl (8, true))) => (128401 / 125000)
  | .inr (.inl (false, .inl (9, false))) => (128401 / 125000)
  | .inr (.inl (false, .inl (9, true))) => (128401 / 125000)
  | .inr (.inl (false, .inl (10, false))) => (128401 / 125000)
  | .inr (.inl (false, .inl (10, true))) => (128401 / 125000)
  | .inr (.inl (false, .inl (11, false))) => (128401 / 125000)
  | .inr (.inl (false, .inl (11, true))) => (128401 / 125000)
  | .inr (.inl (false, .inl (12, false))) => (128401 / 125000)
  | .inr (.inl (false, .inr (0, false))) => (-1389243227273 / 1000000000000)
  | .inr (.inl (false, .inr (0, true))) => (1413577727273 / 1000000000000)
  | .inr (.inl (false, .inr (1, false))) => (-1389243227273 / 1000000000000)
  | .inr (.inl (false, .inr (1, true))) => (1413577727273 / 1000000000000)
  | .inr (.inl (false, .inr (2, false))) => (-1389243227273 / 1000000000000)
  | .inr (.inl (false, .inr (2, true))) => (1413577727273 / 1000000000000)
  | .inr (.inl (false, .inr (3, false))) => (-1389243227273 / 1000000000000)
  | .inr (.inl (false, .inr (3, true))) => (1413577727273 / 1000000000000)
  | .inr (.inl (false, .inr (4, false))) => (-1389243227273 / 1000000000000)
  | .inr (.inl (false, .inr (4, true))) => (1413577727273 / 1000000000000)
  | .inr (.inl (false, .inr (5, false))) => (-1389243227273 / 1000000000000)
  | .inr (.inl (false, .inr (5, true))) => (1413577727273 / 1000000000000)
  | .inr (.inl (true, .inl (0, false))) => (5773 / 250000)
  | .inr (.inl (true, .inl (0, true))) => (-209724159091 / 250000000000)
  | .inr (.inl (true, .inl (1, false))) => (-209724159091 / 250000000000)
  | .inr (.inl (true, .inl (1, true))) => (-426079 / 500000)
  | .inr (.inl (true, .inl (2, false))) => (-1021638227273 / 1000000000000)
  | .inr (.inl (true, .inl (2, true))) => (-203585009091 / 200000000000)
  | .inr (.inl (true, .inl (3, false))) => (-203585009091 / 200000000000)
  | .inr (.inl (true, .inl (3, true))) => (-128401 / 125000)
  | .inr (.inl (true, .inl (4, false))) => (-128401 / 125000)
  | .inr (.inl (true, .inl (4, true))) => (-128401 / 125000)
  | .inr (.inl (true, .inl (5, false))) => (-128401 / 125000)
  | .inr (.inl (true, .inl (5, true))) => (-128401 / 125000)
  | .inr (.inl (true, .inl (6, false))) => (-128401 / 125000)
  | .inr (.inl (true, .inl (6, true))) => (-128401 / 125000)
  | .inr (.inl (true, .inl (7, false))) => (-128401 / 125000)
  | .inr (.inl (true, .inl (7, true))) => (-128401 / 125000)
  | .inr (.inl (true, .inl (8, false))) => (-128401 / 125000)
  | .inr (.inl (true, .inl (8, true))) => (-128401 / 125000)
  | .inr (.inl (true, .inl (9, false))) => (-128401 / 125000)
  | .inr (.inl (true, .inl (9, true))) => (-128401 / 125000)
  | .inr (.inl (true, .inl (10, false))) => (-128401 / 125000)
  | .inr (.inl (true, .inl (10, true))) => (-128401 / 125000)
  | .inr (.inl (true, .inl (11, false))) => (-128401 / 125000)
  | .inr (.inl (true, .inl (11, true))) => (-128401 / 125000)
  | .inr (.inl (true, .inl (12, false))) => (-128401 / 125000)
  | .inr (.inl (true, .inr (0, false))) => (-5773 / 250000)
  | .inr (.inl (true, .inr (1, false))) => (-5773 / 250000)
  | .inr (.inl (true, .inr (2, false))) => (-5773 / 250000)
  | .inr (.inl (true, .inr (3, false))) => (-5773 / 250000)
  | .inr (.inl (true, .inr (4, false))) => (-5773 / 250000)
  | .inr (.inl (true, .inr (5, false))) => (-5773 / 250000)
  | _ => 0

def certificate : UpperCertificate Row ℚ where
  multiplier := multipliers
  rowCap i := ((data.linearProblem.rows i).support (multipliers i)).getD 0
  residualBound := (40901 / 87602000000000000)

def bound : ℚ := (210586812478180051539 / 9625773461500000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : data.verifyTransportUpper certificate bound = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem payoff_pieces : ∀ h, (payout h).verifyPieces firstGrid.cell lastGrid.cell = true := by
  decide +kernel

theorem witness_gap :
    0 ≤ bound - (DufetelleMath.Examples.ArchivedSPXPrimal.AugustClose.Fixings13Autocall.pairLeft.price DufetelleMath.Examples.ArchivedSPXPrimal.AugustClose.Fixings13Autocall.contract - DufetelleMath.Examples.ArchivedSPXPrimal.AugustClose.Fixings13Autocall.pairRight.price DufetelleMath.Examples.ArchivedSPXPrimal.AugustClose.Fixings13Autocall.contract) ∧ bound - (DufetelleMath.Examples.ArchivedSPXPrimal.AugustClose.Fixings13Autocall.pairLeft.price DufetelleMath.Examples.ArchivedSPXPrimal.AugustClose.Fixings13Autocall.contract - DufetelleMath.Examples.ArchivedSPXPrimal.AugustClose.Fixings13Autocall.pairRight.price DufetelleMath.Examples.ArchivedSPXPrimal.AugustClose.Fixings13Autocall.contract) ≤ (1 / 100000 : ℚ) := by
  rw [DufetelleMath.Examples.ArchivedSPXPrimal.AugustClose.Fixings13Autocall.price_gap]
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
  | .inl ((), .inl false) => (1017331 / 1000000)
  | .inl ((), .inr (.inl (⟨3, _⟩, false))) => (356050073113 / 1000000000000)
  | .inl ((), .inr (.inl (⟨4, _⟩, false))) => (742529484877 / 1000000000000)
  | .inl ((), .inr (.inl (⟨5, _⟩, true))) => (5940235879 / 40000000000)
  | .inl ((), .inr (.inr (.inl ⟨2, _⟩))) => (356050073113 / 1000000000000)
  | .inl ((), .inr (.inr (.inl ⟨3, _⟩))) => (-891035381853 / 1000000000000)
  | .inl ((), .inr (.inr (.inl ⟨4, _⟩))) => (5940235879 / 40000000000)
  | .inl ((), .inr (.inr (.inl ⟨5, _⟩))) => (-327627153747 / 500000000000)
  | .inl ((), .inr (.inr (.inr ⟨0, _⟩))) => (2123620597789 / 500000000000)
  | .inl ((), .inr (.inr (.inr ⟨1, _⟩))) => (-6863493704301 / 1000000000000)
  | .inl ((), .inr (.inr (.inr ⟨2, _⟩))) => (1045813704719 / 250000000000)
  | .inl ((), .inr (.inr (.inr ⟨3, _⟩))) => (-1565241617647 / 500000000000)
  | .inl ((), .inr (.inr (.inr ⟨4, _⟩))) => (908226617647 / 1000000000000)
  | .inl ((), .inr (.inr (.inr ⟨6, _⟩))) => (41406606327 / 125000000000)
  | .inl ((), .inr (.inr (.inr ⟨7, _⟩))) => (162000728439 / 500000000000)
  | .inr (.inl ((), .inl (1, true))) => (1768128323 / 31250000000)
  | .inr (.inl ((), .inl (2, false))) => (1768128323 / 31250000000)
  | .inr (.inl ((), .inl (2, true))) => (94300177227 / 1000000000000)
  | .inr (.inl ((), .inl (3, false))) => (94300177227 / 1000000000000)
  | .inr (.inl ((), .inl (3, true))) => (4526541911 / 125000000000)
  | .inr (.inl ((), .inl (4, false))) => (4526541911 / 125000000000)
  | .inr (.inl ((), .inl (4, true))) => (64045667799 / 1000000000000)
  | .inr (.inl ((), .inl (5, false))) => (64045667799 / 1000000000000)
  | .inr (.inl ((), .inl (5, true))) => (71004000927 / 1000000000000)
  | .inr (.inl ((), .inl (6, false))) => (71004000927 / 1000000000000)
  | .inr (.inl ((), .inl (6, true))) => (18145259753 / 500000000000)
  | .inr (.inl ((), .inl (7, false))) => (18145259753 / 500000000000)
  | .inr (.inl ((), .inl (7, true))) => (4348422323 / 200000000000)
  | .inr (.inl ((), .inl (8, false))) => (4348422323 / 200000000000)
  | .inr (.inl ((), .inl (8, true))) => (1798425931 / 250000000000)
  | .inr (.inl ((), .inl (9, false))) => (1798425931 / 250000000000)
  | .inr (.inl ((), .inr (0, true))) => (1041733719259 / 1000000000000)
  | .inr (.inl ((), .inr (1, true))) => (1041733719259 / 1000000000000)
  | .inr (.inl ((), .inr (2, true))) => (1041733719259 / 1000000000000)
  | .inr (.inl ((), .inr (3, true))) => (1041733719259 / 1000000000000)
  | .inr (.inl ((), .inr (4, false))) => (46179242647 / 125000000000)
  | .inr (.inl ((), .inr (4, true))) => (327627153747 / 500000000000)
  | .inr (.inl ((), .inr (5, false))) => (46179242647 / 125000000000)
  | .inr (.inl ((), .inr (5, true))) => (327627153747 / 500000000000)
  | .inr (.inl ((), .inr (6, false))) => (46179242647 / 125000000000)
  | .inr (.inl ((), .inr (6, true))) => (327627153747 / 500000000000)
  | .inr (.inl ((), .inr (7, false))) => (1017331 / 1000000)
  | .inr (.inl ((), .inr (8, false))) => (1017331 / 1000000)
  | .inr (.inl ((), .inr (9, false))) => (1017331 / 1000000)
  | .inr (.inl ((), .inr (10, false))) => (1017331 / 1000000)
  | .inr (.inl ((), .inr (11, false))) => (1017331 / 1000000)
  | .inr (.inl ((), .inr (12, false))) => (1017331 / 1000000)
  | _ => 0

def certificate : UpperCertificate Row ℚ where
  multiplier := multipliers
  rowCap i := ((data.linearProblem.rows i).support (multipliers i)).getD 0
  residualBound := (45821 / 43801000000000000)

def bound : ℚ := (19444492221060620432461 / 19251546923000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : data.verifyTransportUpper certificate bound = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem payoff_pieces : ∀ h, (payout h).verifyPieces firstGrid.cell lastGrid.cell = true := by
  decide +kernel

theorem witness_gap :
    0 ≤ bound - (DufetelleMath.Examples.ArchivedSPXPrimal.AugustClose.Fixings13Memory.highLaw.price DufetelleMath.Examples.ArchivedSPXPrimal.AugustClose.Fixings13Memory.contract) ∧ bound - (DufetelleMath.Examples.ArchivedSPXPrimal.AugustClose.Fixings13Memory.highLaw.price DufetelleMath.Examples.ArchivedSPXPrimal.AugustClose.Fixings13Memory.contract) ≤ (1 / 100000 : ℚ) := by
  rw [DufetelleMath.Examples.ArchivedSPXPrimal.AugustClose.Fixings13Memory.high_price]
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
  | .inl ((), .inl false) => (-1142329787817 / 1000000000000)
  | .inl ((), .inl true) => (224405851 / 1953125000)
  | .inl ((), .inr (.inl (⟨5, _⟩, true))) => (1318569 / 1000000)
  | .inl ((), .inr (.inl (⟨6, _⟩, false))) => (224405851 / 1953125000)
  | .inl ((), .inr (.inr (.inl ⟨3, _⟩))) => (-1318569 / 1000000)
  | .inl ((), .inr (.inr (.inl ⟨4, _⟩))) => (22397887433 / 15625000000)
  | .inl ((), .inr (.inr (.inr ⟨1, _⟩))) => (-1493215909091 / 500000000000)
  | .inl ((), .inr (.inr (.inr ⟨2, _⟩))) => (3981909090909 / 1000000000000)
  | .inl ((), .inr (.inr (.inr ⟨3, _⟩))) => (-624655225727 / 1000000000000)
  | .inl ((), .inr (.inr (.inr ⟨4, _⟩))) => (101951886003 / 200000000000)
  | .inl ((), .inr (.inr (.inr ⟨10, _⟩))) => (224405851 / 1953125000)
  | .inr (.inl ((), .inl (0, false))) => (40067 / 40000)
  | .inr (.inl ((), .inl (0, true))) => (34921590909 / 250000000000)
  | .inr (.inl ((), .inl (1, false))) => (34921590909 / 250000000000)
  | .inr (.inl ((), .inl (1, true))) => (5057 / 40000)
  | .inr (.inl ((), .inl (2, false))) => (1167 / 40000)
  | .inr (.inl ((), .inl (2, true))) => (1167 / 40000)
  | .inr (.inl ((), .inl (3, false))) => (1167 / 40000)
  | .inr (.inl ((), .inl (3, true))) => (1167 / 40000)
  | .inr (.inl ((), .inl (4, false))) => (1167 / 40000)
  | .inr (.inl ((), .inl (4, true))) => (1167 / 40000)
  | .inr (.inl ((), .inl (5, false))) => (9183584411 / 500000000000)
  | .inr (.inl ((), .inl (5, true))) => (1167 / 40000)
  | .inr (.inl ((), .inl (6, false))) => (1167 / 40000)
  | .inr (.inl ((), .inl (6, true))) => (7652987009 / 500000000000)
  | .inr (.inl ((), .inl (7, false))) => (7652987009 / 500000000000)
  | .inr (.inl ((), .inl (7, true))) => (12754978349 / 1000000000000)
  | .inr (.inl ((), .inl (8, false))) => (12754978349 / 1000000000000)
  | .inr (.inl ((), .inl (8, true))) => (10203982679 / 1000000000000)
  | .inr (.inl ((), .inl (9, false))) => (10203982679 / 1000000000000)
  | .inr (.inl ((), .inl (9, true))) => (7652987009 / 1000000000000)
  | .inr (.inl ((), .inl (10, false))) => (7652987009 / 1000000000000)
  | .inr (.inl ((), .inl (10, true))) => (5101991339 / 1000000000000)
  | .inr (.inl ((), .inl (11, false))) => (5101991339 / 1000000000000)
  | .inr (.inl ((), .inl (11, true))) => (255099567 / 100000000000)
  | .inr (.inl ((), .inl (12, false))) => (255099567 / 100000000000)
  | .inr (.inl ((), .inr (0, false))) => (-40067 / 40000)
  | .inr (.inl ((), .inr (1, false))) => (-40067 / 40000)
  | .inr (.inl ((), .inr (2, false))) => (-40067 / 40000)
  | .inr (.inl ((), .inr (3, false))) => (-40067 / 40000)
  | .inr (.inl ((), .inr (4, false))) => (-40067 / 40000)
  | .inr (.inl ((), .inr (5, false))) => (-515653 / 500000)
  | .inr (.inl ((), .inr (6, false))) => (-515653 / 500000)
  | .inr (.inl ((), .inr (7, false))) => (-1142329787817 / 1000000000000)
  | .inr (.inl ((), .inr (7, true))) => (224405851 / 1953125000)
  | .inr (.inl ((), .inr (8, false))) => (-1142329787817 / 1000000000000)
  | .inr (.inl ((), .inr (8, true))) => (224405851 / 1953125000)
  | .inr (.inl ((), .inr (9, false))) => (-1142329787817 / 1000000000000)
  | .inr (.inl ((), .inr (9, true))) => (224405851 / 1953125000)
  | .inr (.inl ((), .inr (10, false))) => (-1142329787817 / 1000000000000)
  | .inr (.inl ((), .inr (10, true))) => (224405851 / 1953125000)
  | .inr (.inl ((), .inr (11, false))) => (-1142329787817 / 1000000000000)
  | .inr (.inl ((), .inr (11, true))) => (224405851 / 1953125000)
  | .inr (.inl ((), .inr (12, false))) => (-1142329787817 / 1000000000000)
  | .inr (.inl ((), .inr (12, true))) => (224405851 / 1953125000)
  | _ => 0

def certificate : UpperCertificate Row ℚ where
  multiplier := multipliers
  rowCap i := ((data.linearProblem.rows i).support (multipliers i)).getD 0
  residualBound := (13319 / 21900500000000000)

def bound : ℚ := (-102030741057705737013 / 104062415800000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : data.verifyTransportUpper certificate bound = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem payoff_pieces : ∀ h, (payout h).verifyPieces firstGrid.cell lastGrid.cell = true := by
  decide +kernel

theorem witness_gap :
    0 ≤ bound - (-DufetelleMath.Examples.ArchivedSPXPrimal.AugustClose.Fixings13Memory.lowLaw.price DufetelleMath.Examples.ArchivedSPXPrimal.AugustClose.Fixings13Memory.contract) ∧ bound - (-DufetelleMath.Examples.ArchivedSPXPrimal.AugustClose.Fixings13Memory.lowLaw.price DufetelleMath.Examples.ArchivedSPXPrimal.AugustClose.Fixings13Memory.contract) ≤ (1 / 100000 : ℚ) := by
  rw [DufetelleMath.Examples.ArchivedSPXPrimal.AugustClose.Fixings13Memory.low_price]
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
  | .inl ((), .inl false) => (-4612599829 / 250000000000)
  | .inl ((), .inl true) => (8479575473 / 500000000000)
  | .inl ((), .inr (.inl (⟨4, _⟩, false))) => (102284879143 / 500000000000)
  | .inl ((), .inr (.inl (⟨5, _⟩, true))) => (40913951657 / 1000000000000)
  | .inl ((), .inr (.inl (⟨6, _⟩, false))) => (481736947481 / 1000000000000)
  | .inl ((), .inr (.inl (⟨12, _⟩, false))) => (16007431107 / 1000000000000)
  | .inl ((), .inr (.inr (.inl ⟨3, _⟩))) => (-245483709943 / 1000000000000)
  | .inl ((), .inr (.inr (.inl ⟨4, _⟩))) => (522650899139 / 1000000000000)
  | .inl ((), .inr (.inr (.inl ⟨5, _⟩))) => (-1527782432189 / 1000000000000)
  | .inl ((), .inr (.inr (.inr ⟨0, _⟩))) => (68024280303 / 250000000000)
  | .inl ((), .inr (.inr (.inr ⟨1, _⟩))) => (-14534984919 / 125000000000)
  | .inl ((), .inr (.inr (.inr ⟨2, _⟩))) => (16427916843 / 250000000000)
  | .inl ((), .inr (.inr (.inr ⟨3, _⟩))) => (-143092836107 / 500000000000)
  | .inl ((), .inr (.inr (.inr ⟨4, _⟩))) => (9539522407 / 200000000000)
  | .inl ((), .inr (.inr (.inr ⟨6, _⟩))) => (1267574393939 / 1000000000000)
  | .inl ((), .inr (.inr (.inr ⟨10, _⟩))) => (8479575473 / 500000000000)
  | .inr (.inl (false, .inl (0, false))) => (1252941227273 / 1000000000000)
  | .inr (.inl (false, .inl (0, true))) => (1017331 / 1000000)
  | .inr (.inl (false, .inl (1, false))) => (1017331 / 1000000)
  | .inr (.inl (false, .inl (1, true))) => (1017331 / 1000000)
  | .inr (.inl (false, .inl (2, false))) => (1113571124379 / 1000000000000)
  | .inr (.inl (false, .inl (2, true))) => (552140557583 / 500000000000)
  | .inr (.inl (false, .inl (3, false))) => (552140557583 / 500000000000)
  | .inr (.inl (false, .inl (3, true))) => (1081056092133 / 1000000000000)
  | .inr (.inl (false, .inl (4, false))) => (1081056092133 / 1000000000000)
  | .inr (.inl (false, .inl (4, true))) => (531238036853 / 500000000000)
  | .inr (.inl (false, .inl (5, false))) => (1107390393939 / 1000000000000)
  | .inr (.inl (false, .inl (5, true))) => (550880840909 / 500000000000)
  | .inr (.inl (false, .inl (6, false))) => (550880840909 / 500000000000)
  | .inr (.inl (false, .inl (6, true))) => (268404530303 / 250000000000)
  | .inr (.inl (false, .inl (7, false))) => (268404530303 / 250000000000)
  | .inr (.inl (false, .inl (7, true))) => (522737280303 / 500000000000)
  | .inr (.inl (false, .inl (8, false))) => (522737280303 / 500000000000)
  | .inr (.inl (false, .inl (8, true))) => (1017331 / 1000000)
  | .inr (.inl (false, .inl (9, false))) => (1017331 / 1000000)
  | .inr (.inl (false, .inl (9, true))) => (1017331 / 1000000)
  | .inr (.inl (false, .inl (10, false))) => (1017331 / 1000000)
  | .inr (.inl (false, .inl (10, true))) => (1017331 / 1000000)
  | .inr (.inl (false, .inl (11, false))) => (1017331 / 1000000)
  | .inr (.inl (false, .inl (11, true))) => (1017331 / 1000000)
  | .inr (.inl (false, .inl (12, false))) => (1017331 / 1000000)
  | .inr (.inl (false, .inl (12, true))) => (1017331 / 1000000)
  | .inr (.inl (false, .inl (13, false))) => (1017331 / 1000000)
  | .inr (.inl (false, .inr (0, false))) => (-1252941227273 / 1000000000000)
  | .inr (.inl (false, .inr (0, true))) => (1267574393939 / 1000000000000)
  | .inr (.inl (false, .inr (1, false))) => (-1252941227273 / 1000000000000)
  | .inr (.inl (false, .inr (1, true))) => (1267574393939 / 1000000000000)
  | .inr (.inl (false, .inr (2, false))) => (-1252941227273 / 1000000000000)
  | .inr (.inl (false, .inr (2, true))) => (1267574393939 / 1000000000000)
  | .inr (.inl (false, .inr (3, false))) => (-1252941227273 / 1000000000000)
  | .inr (.inl (false, .inr (3, true))) => (1267574393939 / 1000000000000)
  | .inr (.inl (false, .inr (4, false))) => (-206230207299 / 200000000000)
  | .inr (.inl (false, .inr (4, true))) => (1046045484707 / 1000000000000)
  | .inr (.inl (false, .inr (5, false))) => (-206230207299 / 200000000000)
  | .inr (.inl (false, .inr (5, true))) => (1046045484707 / 1000000000000)
  | .inr (.inl (false, .inr (6, false))) => (-206230207299 / 200000000000)
  | .inr (.inl (false, .inr (6, true))) => (1046045484707 / 1000000000000)
  | .inr (.inl (false, .inr (12, false))) => (-41204943 / 50000000000)
  | .inr (.inl (false, .inr (12, true))) => (951719839 / 1000000000000)
  | .inr (.inl (true, .inl (0, false))) => (698599829 / 250000000000)
  | .inr (.inl (true, .inl (0, true))) => (-859194237047 / 1000000000000)
  | .inr (.inl (true, .inl (1, false))) => (-859194237047 / 1000000000000)
  | .inr (.inl (true, .inl (1, true))) => (-218113900171 / 250000000000)
  | .inr (.inl (true, .inl (2, false))) => (-968695725063 / 1000000000000)
  | .inr (.inl (true, .inl (2, true))) => (-968246624941 / 1000000000000)
  | .inr (.inl (true, .inl (3, false))) => (-968246624941 / 1000000000000)
  | .inr (.inl (true, .inl (3, true))) => (-242426400171 / 250000000000)
  | .inr (.inl (true, .inl (4, false))) => (-242426400171 / 250000000000)
  | .inr (.inl (true, .inl (4, true))) => (-242426400171 / 250000000000)
  | .inr (.inl (true, .inl (5, false))) => (-1014619920917 / 1000000000000)
  | .inr (.inl (true, .inl (5, true))) => (-1014695228669 / 1000000000000)
  | .inr (.inl (true, .inl (6, false))) => (-1014695228669 / 1000000000000)
  | .inr (.inl (true, .inl (6, true))) => (-1015071767431 / 1000000000000)
  | .inr (.inl (true, .inl (7, false))) => (-1015071767431 / 1000000000000)
  | .inr (.inl (true, .inl (7, true))) => (-63465519137 / 62500000000)
  | .inr (.inl (true, .inl (8, false))) => (-63465519137 / 62500000000)
  | .inr (.inl (true, .inl (8, true))) => (-507912422477 / 500000000000)
  | .inr (.inl (true, .inl (9, false))) => (-507912422477 / 500000000000)
  | .inr (.inl (true, .inl (9, true))) => (-203240276743 / 200000000000)
  | .inr (.inl (true, .inl (10, false))) => (-203240276743 / 200000000000)
  | .inr (.inl (true, .inl (10, true))) => (-1016577922477 / 1000000000000)
  | .inr (.inl (true, .inl (11, false))) => (-1016577922477 / 1000000000000)
  | .inr (.inl (true, .inl (11, true))) => (-508477230619 / 500000000000)
  | .inr (.inl (true, .inl (12, false))) => (-508477230619 / 500000000000)
  | .inr (.inl (true, .inl (12, true))) => (-1017331 / 1000000)
  | .inr (.inl (true, .inl (13, false))) => (-1017331 / 1000000)
  | .inr (.inl (true, .inr (0, false))) => (-698599829 / 250000000000)
  | .inr (.inl (true, .inr (1, false))) => (-698599829 / 250000000000)
  | .inr (.inl (true, .inr (2, false))) => (-698599829 / 250000000000)
  | .inr (.inl (true, .inr (3, false))) => (-698599829 / 250000000000)
  | .inr (.inl (true, .inr (4, false))) => (-8106349829 / 250000000000)
  | .inr (.inl (true, .inr (4, true))) => (8479575473 / 500000000000)
  | .inr (.inl (true, .inr (5, false))) => (-8106349829 / 250000000000)
  | .inr (.inl (true, .inr (5, true))) => (8479575473 / 500000000000)
  | .inr (.inl (true, .inr (6, false))) => (-8106349829 / 250000000000)
  | .inr (.inl (true, .inr (6, true))) => (8479575473 / 500000000000)
  | .inr (.inl (true, .inr (7, false))) => (-4612599829 / 250000000000)
  | .inr (.inl (true, .inr (7, true))) => (8479575473 / 500000000000)
  | .inr (.inl (true, .inr (8, false))) => (-4612599829 / 250000000000)
  | .inr (.inl (true, .inr (8, true))) => (8479575473 / 500000000000)
  | .inr (.inl (true, .inr (9, false))) => (-4612599829 / 250000000000)
  | .inr (.inl (true, .inr (9, true))) => (8479575473 / 500000000000)
  | .inr (.inl (true, .inr (10, false))) => (-4612599829 / 250000000000)
  | .inr (.inl (true, .inr (10, true))) => (8479575473 / 500000000000)
  | .inr (.inl (true, .inr (11, false))) => (-4612599829 / 250000000000)
  | .inr (.inl (true, .inr (11, true))) => (8479575473 / 500000000000)
  | _ => 0

def certificate : UpperCertificate Row ℚ where
  multiplier := multipliers
  rowCap i := ((data.linearProblem.rows i).support (multipliers i)).getD 0
  residualBound := (28427 / 21900500000000000)

def bound : ℚ := (397556606953215176469 / 19251546923000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : data.verifyTransportUpper certificate bound = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem payoff_pieces : ∀ h, (payout h).verifyPieces firstGrid.cell lastGrid.cell = true := by
  decide +kernel

theorem witness_gap :
    0 ≤ bound - (DufetelleMath.Examples.ArchivedSPXPrimal.AugustClose.Fixings13Memory.pairLeft.price DufetelleMath.Examples.ArchivedSPXPrimal.AugustClose.Fixings13Memory.contract - DufetelleMath.Examples.ArchivedSPXPrimal.AugustClose.Fixings13Memory.pairRight.price DufetelleMath.Examples.ArchivedSPXPrimal.AugustClose.Fixings13Memory.contract) ∧ bound - (DufetelleMath.Examples.ArchivedSPXPrimal.AugustClose.Fixings13Memory.pairLeft.price DufetelleMath.Examples.ArchivedSPXPrimal.AugustClose.Fixings13Memory.contract - DufetelleMath.Examples.ArchivedSPXPrimal.AugustClose.Fixings13Memory.pairRight.price DufetelleMath.Examples.ArchivedSPXPrimal.AugustClose.Fixings13Memory.contract) ≤ (1 / 100000 : ℚ) := by
  rw [DufetelleMath.Examples.ArchivedSPXPrimal.AugustClose.Fixings13Memory.price_gap]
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
  | .inl ((), .inl false) => (255619 / 250000)
  | .inl ((), .inr (.inr (.inl ⟨5, _⟩))) => (-1037499272727 / 1000000000000)
  | .inl ((), .inr (.inr (.inr ⟨0, _⟩))) => (161982 / 15625)
  | .inl ((), .inr (.inr (.inr ⟨1, _⟩))) => (-7983043090909 / 500000000000)
  | .inl ((), .inr (.inr (.inr ⟨2, _⟩))) => (4561738909091 / 1000000000000)
  | .inl ((), .inr (.inr (.inr ⟨6, _⟩))) => (83977309091 / 200000000000)
  | .inl ((), .inr (.inr (.inr ⟨7, _⟩))) => (617612727273 / 1000000000000)
  | .inr (.inl ((), .inl (2, false))) => (69051571973 / 500000000000)
  | .inr (.inl ((), .inl (2, true))) => (128889034289 / 1000000000000)
  | .inr (.inl ((), .inl (3, false))) => (128889034289 / 1000000000000)
  | .inr (.inl ((), .inl (3, true))) => (105853760147 / 1000000000000)
  | .inr (.inl ((), .inl (4, false))) => (105853760147 / 1000000000000)
  | .inr (.inl ((), .inl (4, true))) => (20704621501 / 250000000000)
  | .inr (.inl ((), .inl (5, false))) => (20704621501 / 250000000000)
  | .inr (.inl ((), .inl (5, true))) => (59783211861 / 1000000000000)
  | .inr (.inl ((), .inl (6, false))) => (59783211861 / 1000000000000)
  | .inr (.inl ((), .inl (6, true))) => (18373968859 / 500000000000)
  | .inr (.inl ((), .inl (7, false))) => (18373968859 / 500000000000)
  | .inr (.inl ((), .inl (7, true))) => (1714082947 / 125000000000)
  | .inr (.inl ((), .inl (8, false))) => (1714082947 / 125000000000)
  | .inr (.inl ((), .inr (0, true))) => (1037499272727 / 1000000000000)
  | .inr (.inl ((), .inr (1, true))) => (1037499272727 / 1000000000000)
  | .inr (.inl ((), .inr (2, true))) => (1037499272727 / 1000000000000)
  | .inr (.inl ((), .inr (3, true))) => (1037499272727 / 1000000000000)
  | .inr (.inl ((), .inr (4, true))) => (1037499272727 / 1000000000000)
  | .inr (.inl ((), .inr (5, true))) => (1037499272727 / 1000000000000)
  | .inr (.inl ((), .inr (6, false))) => (255619 / 250000)
  | .inr (.inl ((), .inr (7, false))) => (255619 / 250000)
  | .inr (.inl ((), .inr (8, false))) => (255619 / 250000)
  | .inr (.inl ((), .inr (9, false))) => (255619 / 250000)
  | .inr (.inl ((), .inr (10, false))) => (255619 / 250000)
  | .inr (.inl ((), .inr (11, false))) => (255619 / 250000)
  | _ => 0

def certificate : UpperCertificate Row ℚ where
  multiplier := multipliers
  rowCap i := ((data.linearProblem.rows i).support (multipliers i)).getD 0
  residualBound := (31757 / 43801000000000000)

def bound : ℚ := (5824265893666728959 / 5722053137500000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : data.verifyTransportUpper certificate bound = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem payoff_pieces : ∀ h, (payout h).verifyPieces firstGrid.cell lastGrid.cell = true := by
  decide +kernel

theorem witness_gap :
    0 ≤ bound - (DufetelleMath.Examples.ArchivedSPXPrimal.AugustClose.Fixings23Autocall.highLaw.price DufetelleMath.Examples.ArchivedSPXPrimal.AugustClose.Fixings23Autocall.contract) ∧ bound - (DufetelleMath.Examples.ArchivedSPXPrimal.AugustClose.Fixings23Autocall.highLaw.price DufetelleMath.Examples.ArchivedSPXPrimal.AugustClose.Fixings23Autocall.contract) ≤ (1 / 100000 : ℚ) := by
  rw [DufetelleMath.Examples.ArchivedSPXPrimal.AugustClose.Fixings23Autocall.high_price]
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
  | .inl ((), .inl false) => (-255619 / 250000)
  | .inl ((), .inr (.inl (⟨5, _⟩, false))) => (77640252047 / 62500000000)
  | .inl ((), .inr (.inr (.inl ⟨4, _⟩))) => (77640252047 / 62500000000)
  | .inl ((), .inr (.inr (.inl ⟨5, _⟩))) => (-77640252047 / 62500000000)
  | .inl ((), .inr (.inr (.inr ⟨1, _⟩))) => (-3245255909091 / 500000000000)
  | .inl ((), .inr (.inr (.inr ⟨2, _⟩))) => (7485989090909 / 1000000000000)
  | .inr (.inl ((), .inl (0, false))) => (10503 / 10000)
  | .inr (.inl ((), .inl (0, true))) => (47077840909 / 250000000000)
  | .inr (.inl ((), .inl (1, false))) => (47077840909 / 250000000000)
  | .inr (.inl ((), .inl (1, true))) => (3501 / 20000)
  | .inr (.inl ((), .inr (0, false))) => (-10503 / 10000)
  | .inr (.inl ((), .inr (1, false))) => (-10503 / 10000)
  | .inr (.inl ((), .inr (2, false))) => (-10503 / 10000)
  | .inr (.inl ((), .inr (3, false))) => (-10503 / 10000)
  | .inr (.inl ((), .inr (4, false))) => (-10503 / 10000)
  | .inr (.inl ((), .inr (5, false))) => (-10503 / 10000)
  | .inr (.inl ((), .inr (6, false))) => (-255619 / 250000)
  | .inr (.inl ((), .inr (7, false))) => (-255619 / 250000)
  | .inr (.inl ((), .inr (8, false))) => (-255619 / 250000)
  | .inr (.inl ((), .inr (9, false))) => (-255619 / 250000)
  | .inr (.inl ((), .inr (10, false))) => (-255619 / 250000)
  | .inr (.inl ((), .inr (11, false))) => (-255619 / 250000)
  | _ => 0

def certificate : UpperCertificate Row ℚ where
  multiplier := multipliers
  rowCap i := ((data.linearProblem.rows i).support (multipliers i)).getD 0
  residualBound := (1 / 2750000000000)

def bound : ℚ := (-3740572858985494150021 / 3776555070750000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : data.verifyTransportUpper certificate bound = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem payoff_pieces : ∀ h, (payout h).verifyPieces firstGrid.cell lastGrid.cell = true := by
  decide +kernel

theorem witness_gap :
    0 ≤ bound - (-DufetelleMath.Examples.ArchivedSPXPrimal.AugustClose.Fixings23Autocall.lowLaw.price DufetelleMath.Examples.ArchivedSPXPrimal.AugustClose.Fixings23Autocall.contract) ∧ bound - (-DufetelleMath.Examples.ArchivedSPXPrimal.AugustClose.Fixings23Autocall.lowLaw.price DufetelleMath.Examples.ArchivedSPXPrimal.AugustClose.Fixings23Autocall.contract) ≤ (1 / 100000 : ℚ) := by
  rw [DufetelleMath.Examples.ArchivedSPXPrimal.AugustClose.Fixings23Autocall.low_price]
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
  | .inl ((), .inr (.inl (⟨5, _⟩, false))) => (858395422829 / 1000000000000)
  | .inl ((), .inr (.inl (⟨6, _⟩, false))) => (1 / 1000000000000)
  | .inl ((), .inr (.inr (.inl ⟨0, _⟩))) => (-1 / 1000000000000)
  | .inl ((), .inr (.inr (.inl ⟨1, _⟩))) => (1 / 1000000000000)
  | .inl ((), .inr (.inr (.inl ⟨3, _⟩))) => (-1 / 1000000000000)
  | .inl ((), .inr (.inr (.inl ⟨4, _⟩))) => (214598855707 / 250000000000)
  | .inl ((), .inr (.inr (.inl ⟨5, _⟩))) => (-2271973150099 / 1000000000000)
  | .inl ((), .inr (.inr (.inl ⟨6, _⟩))) => (-1 / 500000000000)
  | .inl ((), .inr (.inr (.inr ⟨0, _⟩))) => (26131278409 / 62500000000)
  | .inl ((), .inr (.inr (.inr ⟨1, _⟩))) => (-26131278409 / 31250000000)
  | .inl ((), .inr (.inr (.inr ⟨2, _⟩))) => (209050227271 / 500000000000)
  | .inl ((), .inr (.inr (.inr ⟨3, _⟩))) => (3 / 1000000000000)
  | .inl ((), .inr (.inr (.inr ⟨5, _⟩))) => (1 / 500000000000)
  | .inl ((), .inr (.inr (.inr ⟨6, _⟩))) => (1413577727269 / 1000000000000)
  | .inl ((), .inr (.inr (.inr ⟨7, _⟩))) => (1 / 500000000000)
  | .inr (.inl (false, .inl (0, false))) => (173063903409 / 125000000000)
  | .inr (.inl (false, .inl (0, true))) => (255619 / 250000)
  | .inr (.inl (false, .inl (1, false))) => (255619 / 250000)
  | .inr (.inl (false, .inl (1, true))) => (255619 / 250000)
  | .inr (.inl (false, .inl (2, false))) => (1191956227273 / 1000000000000)
  | .inr (.inl (false, .inl (2, true))) => (294850534091 / 250000000000)
  | .inr (.inl (false, .inl (3, false))) => (294850534091 / 250000000000)
  | .inr (.inl (false, .inl (3, true))) => (1148016909091 / 1000000000000)
  | .inr (.inl (false, .inl (4, false))) => (1148016909091 / 1000000000000)
  | .inr (.inl (false, .inl (4, true))) => (558315840909 / 500000000000)
  | .inr (.inl (false, .inl (5, false))) => (558315840909 / 500000000000)
  | .inr (.inl (false, .inl (5, true))) => (217049290909 / 200000000000)
  | .inr (.inl (false, .inl (6, false))) => (217049290909 / 200000000000)
  | .inr (.inl (false, .inl (6, true))) => (1053861227273 / 1000000000000)
  | .inr (.inl (false, .inl (7, false))) => (1053861227273 / 1000000000000)
  | .inr (.inl (false, .inl (7, true))) => (255619 / 250000)
  | .inr (.inl (false, .inl (8, false))) => (255619 / 250000)
  | .inr (.inl (false, .inl (8, true))) => (255619 / 250000)
  | .inr (.inl (false, .inl (9, false))) => (255619 / 250000)
  | .inr (.inl (false, .inl (9, true))) => (255619 / 250000)
  | .inr (.inl (false, .inl (10, false))) => (255619 / 250000)
  | .inr (.inl (false, .inl (10, true))) => (255619 / 250000)
  | .inr (.inl (false, .inl (11, false))) => (255619 / 250000)
  | .inr (.inl (false, .inl (11, true))) => (255619 / 250000)
  | .inr (.inl (false, .inl (12, false))) => (255619 / 250000)
  | .inr (.inl (false, .inr (0, false))) => (-173063903409 / 125000000000)
  | .inr (.inl (false, .inr (0, true))) => (176697215909 / 125000000000)
  | .inr (.inl (false, .inr (1, false))) => (-173063903409 / 125000000000)
  | .inr (.inl (false, .inr (1, true))) => (176697215909 / 125000000000)
  | .inr (.inl (false, .inr (2, false))) => (-173063903409 / 125000000000)
  | .inr (.inl (false, .inr (2, true))) => (176697215909 / 125000000000)
  | .inr (.inl (false, .inr (3, false))) => (-1384511227273 / 1000000000000)
  | .inr (.inl (false, .inr (3, true))) => (1413577727273 / 1000000000000)
  | .inr (.inl (false, .inr (4, false))) => (-173063903409 / 125000000000)
  | .inr (.inl (false, .inr (4, true))) => (176697215909 / 125000000000)
  | .inr (.inl (false, .inr (5, false))) => (-1384511227271 / 1000000000000)
  | .inr (.inl (false, .inr (5, true))) => (1413577727271 / 1000000000000)
  | .inr (.inl (true, .inl (0, false))) => (1739 / 62500)
  | .inr (.inl (true, .inl (0, true))) => (-208541159091 / 250000000000)
  | .inr (.inl (true, .inl (1, false))) => (-208541159091 / 250000000000)
  | .inr (.inl (true, .inl (1, true))) => (-423713 / 500000)
  | .inr (.inl (true, .inl (2, false))) => (-1016906227273 / 1000000000000)
  | .inr (.inl (true, .inl (2, true))) => (-506596522727 / 500000000000)
  | .inr (.inl (true, .inl (3, false))) => (-506596522727 / 500000000000)
  | .inr (.inl (true, .inl (3, true))) => (-255619 / 250000)
  | .inr (.inl (true, .inl (4, false))) => (-255619 / 250000)
  | .inr (.inl (true, .inl (4, true))) => (-255619 / 250000)
  | .inr (.inl (true, .inl (5, false))) => (-255619 / 250000)
  | .inr (.inl (true, .inl (5, true))) => (-255619 / 250000)
  | .inr (.inl (true, .inl (6, false))) => (-255619 / 250000)
  | .inr (.inl (true, .inl (6, true))) => (-255619 / 250000)
  | .inr (.inl (true, .inl (7, false))) => (-255619 / 250000)
  | .inr (.inl (true, .inl (7, true))) => (-255619 / 250000)
  | .inr (.inl (true, .inl (8, false))) => (-255619 / 250000)
  | .inr (.inl (true, .inl (8, true))) => (-255619 / 250000)
  | .inr (.inl (true, .inl (9, false))) => (-255619 / 250000)
  | .inr (.inl (true, .inl (9, true))) => (-255619 / 250000)
  | .inr (.inl (true, .inl (10, false))) => (-255619 / 250000)
  | .inr (.inl (true, .inl (10, true))) => (-255619 / 250000)
  | .inr (.inl (true, .inl (11, false))) => (-255619 / 250000)
  | .inr (.inl (true, .inl (11, true))) => (-255619 / 250000)
  | .inr (.inl (true, .inl (12, false))) => (-255619 / 250000)
  | .inr (.inl (true, .inr (0, false))) => (-1739 / 62500)
  | .inr (.inl (true, .inr (1, false))) => (-1739 / 62500)
  | .inr (.inl (true, .inr (2, false))) => (-1739 / 62500)
  | .inr (.inl (true, .inr (3, false))) => (-1739 / 62500)
  | .inr (.inl (true, .inr (4, false))) => (-1739 / 62500)
  | .inr (.inl (true, .inr (5, false))) => (-1739 / 62500)
  | _ => 0

def certificate : UpperCertificate Row ℚ where
  multiplier := multipliers
  rowCap i := ((data.linearProblem.rows i).support (multipliers i)).getD 0
  residualBound := (61273 / 31353000000000000)

def bound : ℚ := (3499919636134057877 / 228882125500000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : data.verifyTransportUpper certificate bound = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem payoff_pieces : ∀ h, (payout h).verifyPieces firstGrid.cell lastGrid.cell = true := by
  decide +kernel

theorem witness_gap :
    0 ≤ bound - (DufetelleMath.Examples.ArchivedSPXPrimal.AugustClose.Fixings23Autocall.pairLeft.price DufetelleMath.Examples.ArchivedSPXPrimal.AugustClose.Fixings23Autocall.contract - DufetelleMath.Examples.ArchivedSPXPrimal.AugustClose.Fixings23Autocall.pairRight.price DufetelleMath.Examples.ArchivedSPXPrimal.AugustClose.Fixings23Autocall.contract) ∧ bound - (DufetelleMath.Examples.ArchivedSPXPrimal.AugustClose.Fixings23Autocall.pairLeft.price DufetelleMath.Examples.ArchivedSPXPrimal.AugustClose.Fixings23Autocall.contract - DufetelleMath.Examples.ArchivedSPXPrimal.AugustClose.Fixings23Autocall.pairRight.price DufetelleMath.Examples.ArchivedSPXPrimal.AugustClose.Fixings23Autocall.contract) ≤ (1 / 100000 : ℚ) := by
  rw [DufetelleMath.Examples.ArchivedSPXPrimal.AugustClose.Fixings23Autocall.price_gap]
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
  | .inl ((), .inl false) => (2025289 / 2000000)
  | .inl ((), .inr (.inl (⟨3, _⟩, false))) => (208122727211 / 500000000000)
  | .inl ((), .inr (.inl (⟨4, _⟩, false))) => (401362433093 / 500000000000)
  | .inl ((), .inr (.inl (⟨5, _⟩, true))) => (160544973237 / 1000000000000)
  | .inl ((), .inr (.inr (.inl ⟨2, _⟩))) => (208122727211 / 500000000000)
  | .inl ((), .inr (.inr (.inl ⟨3, _⟩))) => (-15051091241 / 15625000000)
  | .inl ((), .inr (.inr (.inl ⟨4, _⟩))) => (160544973237 / 1000000000000)
  | .inl ((), .inr (.inr (.inl ⟨5, _⟩))) => (-326399888917 / 500000000000)
  | .inl ((), .inr (.inr (.inr ⟨0, _⟩))) => (4409240153149 / 1000000000000)
  | .inl ((), .inr (.inr (.inr ⟨1, _⟩))) => (-7086855903377 / 1000000000000)
  | .inl ((), .inr (.inr (.inr ⟨2, _⟩))) => (106176814751 / 25000000000)
  | .inl ((), .inr (.inr (.inr ⟨3, _⟩))) => (-1565241617647 / 500000000000)
  | .inl ((), .inr (.inr (.inr ⟨4, _⟩))) => (908226617647 / 1000000000000)
  | .inl ((), .inr (.inr (.inr ⟨6, _⟩))) => (27293060781 / 125000000000)
  | .inl ((), .inr (.inr (.inr ⟨7, _⟩))) => (217227645793 / 500000000000)
  | .inr (.inl ((), .inl (1, true))) => (29369096931 / 500000000000)
  | .inr (.inl ((), .inl (2, false))) => (29369096931 / 500000000000)
  | .inr (.inl ((), .inl (2, true))) => (9789698977 / 100000000000)
  | .inr (.inl ((), .inl (3, false))) => (9789698977 / 100000000000)
  | .inr (.inl ((), .inl (3, true))) => (19223359419 / 500000000000)
  | .inr (.inl ((), .inl (4, false))) => (19223359419 / 500000000000)
  | .inr (.inl ((), .inl (4, true))) => (66323649077 / 1000000000000)
  | .inr (.inl ((), .inl (5, false))) => (66323649077 / 1000000000000)
  | .inr (.inl ((), .inl (5, true))) => (18323220409 / 250000000000)
  | .inr (.inl ((), .inl (6, false))) => (18323220409 / 250000000000)
  | .inr (.inl ((), .inl (6, true))) => (1207309293 / 31250000000)
  | .inr (.inl ((), .inl (7, false))) => (1207309293 / 31250000000)
  | .inr (.inl ((), .inl (7, true))) => (6034996661 / 250000000000)
  | .inr (.inl ((), .inl (8, false))) => (6034996661 / 250000000000)
  | .inr (.inl ((), .inl (8, true))) => (9646075913 / 1000000000000)
  | .inr (.inl ((), .inl (9, false))) => (9646075913 / 1000000000000)
  | .inr (.inl ((), .inr (0, true))) => (1039279189599 / 1000000000000)
  | .inr (.inl ((), .inr (1, true))) => (1039279189599 / 1000000000000)
  | .inr (.inl ((), .inr (2, true))) => (1039279189599 / 1000000000000)
  | .inr (.inl ((), .inr (3, true))) => (1039279189599 / 1000000000000)
  | .inr (.inl ((), .inr (4, false))) => (46162180147 / 125000000000)
  | .inr (.inl ((), .inr (4, true))) => (326399888917 / 500000000000)
  | .inr (.inl ((), .inr (5, false))) => (46162180147 / 125000000000)
  | .inr (.inl ((), .inr (5, true))) => (326399888917 / 500000000000)
  | .inr (.inl ((), .inr (6, false))) => (46162180147 / 125000000000)
  | .inr (.inl ((), .inr (6, true))) => (326399888917 / 500000000000)
  | .inr (.inl ((), .inr (7, false))) => (2025289 / 2000000)
  | .inr (.inl ((), .inr (8, false))) => (2025289 / 2000000)
  | .inr (.inl ((), .inr (9, false))) => (2025289 / 2000000)
  | .inr (.inl ((), .inr (10, false))) => (2025289 / 2000000)
  | .inr (.inl ((), .inr (11, false))) => (2025289 / 2000000)
  | .inr (.inl ((), .inr (12, false))) => (2025289 / 2000000)
  | _ => 0

def certificate : UpperCertificate Row ℚ where
  multiplier := multipliers
  rowCap i := ((data.linearProblem.rows i).support (multipliers i)).getD 0
  residualBound := (40621 / 43801000000000000)

def bound : ℚ := (1605589361667051088799 / 1602174878500000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : data.verifyTransportUpper certificate bound = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem payoff_pieces : ∀ h, (payout h).verifyPieces firstGrid.cell lastGrid.cell = true := by
  decide +kernel

theorem witness_gap :
    0 ≤ bound - (DufetelleMath.Examples.ArchivedSPXPrimal.AugustClose.Fixings23Memory.highLaw.price DufetelleMath.Examples.ArchivedSPXPrimal.AugustClose.Fixings23Memory.contract) ∧ bound - (DufetelleMath.Examples.ArchivedSPXPrimal.AugustClose.Fixings23Memory.highLaw.price DufetelleMath.Examples.ArchivedSPXPrimal.AugustClose.Fixings23Memory.contract) ≤ (1 / 100000 : ℚ) := by
  rw [DufetelleMath.Examples.ArchivedSPXPrimal.AugustClose.Fixings23Memory.high_price]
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
  | .inl ((), .inl false) => (-2025289 / 2000000)
  | .inl ((), .inr (.inl (⟨5, _⟩, true))) => (658413 / 500000)
  | .inl ((), .inr (.inl (⟨6, _⟩, false))) => (165415258099 / 200000000000)
  | .inl ((), .inr (.inr (.inl ⟨3, _⟩))) => (-658413 / 500000)
  | .inl ((), .inr (.inr (.inl ⟨4, _⟩))) => (428780458099 / 200000000000)
  | .inl ((), .inr (.inr (.inl ⟨5, _⟩))) => (-165415258099 / 200000000000)
  | .inl ((), .inr (.inr (.inr ⟨1, _⟩))) => (-1493215909091 / 500000000000)
  | .inl ((), .inr (.inr (.inr ⟨2, _⟩))) => (3981909090909 / 1000000000000)
  | .inl ((), .inr (.inr (.inr ⟨3, _⟩))) => (-131403 / 100000)
  | .inl ((), .inr (.inr (.inr ⟨4, _⟩))) => (131403 / 100000)
  | .inr (.inl ((), .inl (0, false))) => (40067 / 40000)
  | .inr (.inl ((), .inl (0, true))) => (34921590909 / 250000000000)
  | .inr (.inl ((), .inl (1, false))) => (34921590909 / 250000000000)
  | .inr (.inl ((), .inl (1, true))) => (5057 / 40000)
  | .inr (.inl ((), .inl (2, false))) => (1167 / 40000)
  | .inr (.inl ((), .inl (2, true))) => (1167 / 40000)
  | .inr (.inl ((), .inl (3, false))) => (1167 / 40000)
  | .inr (.inl ((), .inl (3, true))) => (1167 / 40000)
  | .inr (.inl ((), .inl (4, false))) => (1167 / 40000)
  | .inr (.inl ((), .inl (4, true))) => (1167 / 40000)
  | .inr (.inl ((), .inl (5, true))) => (1167 / 40000)
  | .inr (.inl ((), .inl (6, false))) => (1167 / 40000)
  | .inr (.inl ((), .inr (0, false))) => (-40067 / 40000)
  | .inr (.inl ((), .inr (1, false))) => (-40067 / 40000)
  | .inr (.inl ((), .inr (2, false))) => (-40067 / 40000)
  | .inr (.inl ((), .inr (3, false))) => (-40067 / 40000)
  | .inr (.inl ((), .inr (4, false))) => (-40067 / 40000)
  | .inr (.inl ((), .inr (5, false))) => (-2062339 / 2000000)
  | .inr (.inl ((), .inr (6, false))) => (-2062339 / 2000000)
  | .inr (.inl ((), .inr (7, false))) => (-2025289 / 2000000)
  | .inr (.inl ((), .inr (8, false))) => (-2025289 / 2000000)
  | .inr (.inl ((), .inr (9, false))) => (-2025289 / 2000000)
  | .inr (.inl ((), .inr (10, false))) => (-2025289 / 2000000)
  | .inr (.inl ((), .inr (11, false))) => (-2025289 / 2000000)
  | .inr (.inl ((), .inr (12, false))) => (-2025289 / 2000000)
  | _ => 0

def certificate : UpperCertificate Row ℚ where
  multiplier := multipliers
  rowCap i := ((data.linearProblem.rows i).support (multipliers i)).getD 0
  residualBound := (1 / 2750000000000)

def bound : ℚ := (-1053912202276715749211 / 1079015734500000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : data.verifyTransportUpper certificate bound = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem payoff_pieces : ∀ h, (payout h).verifyPieces firstGrid.cell lastGrid.cell = true := by
  decide +kernel

theorem witness_gap :
    0 ≤ bound - (-DufetelleMath.Examples.ArchivedSPXPrimal.AugustClose.Fixings23Memory.lowLaw.price DufetelleMath.Examples.ArchivedSPXPrimal.AugustClose.Fixings23Memory.contract) ∧ bound - (-DufetelleMath.Examples.ArchivedSPXPrimal.AugustClose.Fixings23Memory.lowLaw.price DufetelleMath.Examples.ArchivedSPXPrimal.AugustClose.Fixings23Memory.contract) ≤ (1 / 100000 : ℚ) := by
  rw [DufetelleMath.Examples.ArchivedSPXPrimal.AugustClose.Fixings23Memory.low_price]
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
  | .inl ((), .inr (.inl (⟨4, _⟩, false))) => (307273987591 / 1000000000000)
  | .inl ((), .inr (.inl (⟨5, _⟩, true))) => (30727398759 / 500000000000)
  | .inl ((), .inr (.inl (⟨6, _⟩, false))) => (302801415451 / 500000000000)
  | .inl ((), .inr (.inr (.inl ⟨3, _⟩))) => (-36872878511 / 100000000000)
  | .inl ((), .inr (.inr (.inl ⟨4, _⟩))) => (33352881421 / 50000000000)
  | .inl ((), .inr (.inr (.inl ⟨5, _⟩))) => (-801444960471 / 500000000000)
  | .inl ((), .inr (.inr (.inl ⟨9, _⟩))) => (-66682723 / 3906250000)
  | .inl ((), .inr (.inr (.inr ⟨0, _⟩))) => (40769322749 / 125000000000)
  | .inl ((), .inr (.inr (.inr ⟨1, _⟩))) => (-38914182253 / 125000000000)
  | .inl ((), .inr (.inr (.inr ⟨2, _⟩))) => (38687955089 / 125000000000)
  | .inl ((), .inr (.inr (.inr ⟨3, _⟩))) => (-204849325061 / 500000000000)
  | .inl ((), .inr (.inr (.inr ⟨4, _⟩))) => (34141554177 / 500000000000)
  | .inl ((), .inr (.inr (.inr ⟨5, _⟩))) => (8108619117 / 25000000000)
  | .inl ((), .inr (.inr (.inr ⟨6, _⟩))) => (997287090039 / 1000000000000)
  | .inl ((), .inr (.inr (.inr ⟨9, _⟩))) => (9856297689 / 1000000000000)
  | .inl ((), .inr (.inr (.inr ⟨10, _⟩))) => (36072397 / 5000000000)
  | .inr (.inl (false, .inl (0, false))) => (323765836699 / 250000000000)
  | .inr (.inl (false, .inl (0, true))) => (2025289 / 2000000)
  | .inr (.inl (false, .inl (1, false))) => (2025289 / 2000000)
  | .inr (.inl (false, .inl (1, true))) => (2025289 / 2000000)
  | .inr (.inl (false, .inl (2, false))) => (221109918933 / 200000000000)
  | .inr (.inl (false, .inl (2, true))) => (218836355539 / 200000000000)
  | .inr (.inl (false, .inl (3, false))) => (218836355539 / 200000000000)
  | .inr (.inl (false, .inl (3, true))) => (268009830539 / 250000000000)
  | .inr (.inl (false, .inl (4, false))) => (268009830539 / 250000000000)
  | .inr (.inl (false, .inl (4, true))) => (42173014309 / 40000000000)
  | .inr (.inl (false, .inl (5, false))) => (549671637551 / 500000000000)
  | .inr (.inl (false, .inl (5, true))) => (546737259389 / 500000000000)
  | .inr (.inl (false, .inl (6, false))) => (546737259389 / 500000000000)
  | .inr (.inl (false, .inl (6, true))) => (532065368579 / 500000000000)
  | .inr (.inl (false, .inl (7, false))) => (532065368579 / 500000000000)
  | .inr (.inl (false, .inl (7, true))) => (1034786955539 / 1000000000000)
  | .inr (.inl (false, .inl (8, false))) => (1034786955539 / 1000000000000)
  | .inr (.inl (false, .inl (8, true))) => (2025289 / 2000000)
  | .inr (.inl (false, .inl (9, false))) => (2025289 / 2000000)
  | .inr (.inl (false, .inl (9, true))) => (2025289 / 2000000)
  | .inr (.inl (false, .inl (10, false))) => (2025289 / 2000000)
  | .inr (.inl (false, .inl (10, true))) => (2025289 / 2000000)
  | .inr (.inl (false, .inl (11, false))) => (2025289 / 2000000)
  | .inr (.inl (false, .inl (11, true))) => (2025289 / 2000000)
  | .inr (.inl (false, .inl (12, false))) => (2025289 / 2000000)
  | .inr (.inl (false, .inl (12, true))) => (2025289 / 2000000)
  | .inr (.inl (false, .inl (13, false))) => (2025289 / 2000000)
  | .inr (.inl (false, .inr (0, false))) => (-323765836699 / 250000000000)
  | .inr (.inl (false, .inr (0, true))) => (1321631854719 / 1000000000000)
  | .inr (.inl (false, .inr (1, false))) => (-323765836699 / 250000000000)
  | .inr (.inl (false, .inr (1, true))) => (1321631854719 / 1000000000000)
  | .inr (.inl (false, .inr (2, false))) => (-323765836699 / 250000000000)
  | .inr (.inl (false, .inr (2, true))) => (1321631854719 / 1000000000000)
  | .inr (.inl (false, .inr (3, false))) => (-323765836699 / 250000000000)
  | .inr (.inl (false, .inr (3, true))) => (1321631854719 / 1000000000000)
  | .inr (.inl (false, .inr (4, false))) => (-195577099851 / 200000000000)
  | .inr (.inl (false, .inr (4, true))) => (997287090039 / 1000000000000)
  | .inr (.inl (false, .inr (5, false))) => (-195577099851 / 200000000000)
  | .inr (.inl (false, .inr (5, true))) => (997287090039 / 1000000000000)
  | .inr (.inl (false, .inr (6, false))) => (-195577099851 / 200000000000)
  | .inr (.inl (false, .inr (6, true))) => (997287090039 / 1000000000000)
  | .inr (.inl (true, .inl (0, false))) => (1845876157 / 250000000000)
  | .inr (.inl (true, .inl (0, true))) => (-106825641467 / 125000000000)
  | .inr (.inl (true, .inl (1, false))) => (-106825641467 / 125000000000)
  | .inr (.inl (true, .inl (1, true))) => (-216966623843 / 250000000000)
  | .inr (.inl (true, .inl (2, false))) => (-960771590037 / 1000000000000)
  | .inr (.inl (true, .inl (2, true))) => (-479122341079 / 500000000000)
  | .inr (.inl (true, .inl (3, false))) => (-479122341079 / 500000000000)
  | .inr (.inl (true, .inl (3, true))) => (-241279123843 / 250000000000)
  | .inr (.inl (true, .inl (4, false))) => (-241279123843 / 250000000000)
  | .inr (.inl (true, .inl (4, true))) => (-241279123843 / 250000000000)
  | .inr (.inl (true, .inl (5, false))) => (-1010134412749 / 1000000000000)
  | .inr (.inl (true, .inl (5, true))) => (-505105108091 / 500000000000)
  | .inr (.inl (true, .inl (6, false))) => (-505105108091 / 500000000000)
  | .inr (.inl (true, .inl (6, true))) => (-15790456771 / 15625000000)
  | .inr (.inl (true, .inl (7, false))) => (-15790456771 / 15625000000)
  | .inr (.inl (true, .inl (7, true))) => (-505484125253 / 500000000000)
  | .inr (.inl (true, .inl (8, false))) => (-505484125253 / 500000000000)
  | .inr (.inl (true, .inl (8, true))) => (-252836816917 / 250000000000)
  | .inr (.inl (true, .inl (9, false))) => (-252836816917 / 250000000000)
  | .inr (.inl (true, .inl (9, true))) => (-101172628483 / 100000000000)
  | .inr (.inl (true, .inl (10, false))) => (-101172628483 / 100000000000)
  | .inr (.inl (true, .inl (10, true))) => (-126513162749 / 125000000000)
  | .inr (.inl (true, .inl (11, false))) => (-126513162749 / 125000000000)
  | .inr (.inl (true, .inl (11, true))) => (-506242159577 / 500000000000)
  | .inr (.inl (true, .inl (12, false))) => (-506242159577 / 500000000000)
  | .inr (.inl (true, .inl (12, true))) => (-2025289 / 2000000)
  | .inr (.inl (true, .inl (13, false))) => (-2025289 / 2000000)
  | .inr (.inl (true, .inr (0, false))) => (-1845876157 / 250000000000)
  | .inr (.inl (true, .inr (1, false))) => (-1845876157 / 250000000000)
  | .inr (.inl (true, .inr (2, false))) => (-1845876157 / 250000000000)
  | .inr (.inl (true, .inr (3, false))) => (-1845876157 / 250000000000)
  | .inr (.inl (true, .inr (4, false))) => (-9219501157 / 250000000000)
  | .inr (.inl (true, .inr (4, true))) => (66682723 / 3906250000)
  | .inr (.inl (true, .inr (5, false))) => (-9219501157 / 250000000000)
  | .inr (.inl (true, .inr (5, true))) => (66682723 / 3906250000)
  | .inr (.inl (true, .inr (6, false))) => (-9219501157 / 250000000000)
  | .inr (.inl (true, .inr (6, true))) => (66682723 / 3906250000)
  | .inr (.inl (true, .inr (7, false))) => (-4588251157 / 250000000000)
  | .inr (.inl (true, .inr (7, true))) => (66682723 / 3906250000)
  | .inr (.inl (true, .inr (8, false))) => (-4588251157 / 250000000000)
  | .inr (.inl (true, .inr (8, true))) => (66682723 / 3906250000)
  | .inr (.inl (true, .inr (9, false))) => (-4588251157 / 250000000000)
  | .inr (.inl (true, .inr (9, true))) => (66682723 / 3906250000)
  | .inr (.inl (true, .inr (10, false))) => (-4588251157 / 250000000000)
  | .inr (.inl (true, .inr (10, true))) => (66682723 / 3906250000)
  | _ => 0

def certificate : UpperCertificate Row ℚ where
  multiplier := multipliers
  rowCap i := ((data.linearProblem.rows i).support (multipliers i)).getD 0
  residualBound := (84511 / 87602000000000000)

def bound : ℚ := (709914811806991277 / 48065246355000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : data.verifyTransportUpper certificate bound = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem payoff_pieces : ∀ h, (payout h).verifyPieces firstGrid.cell lastGrid.cell = true := by
  decide +kernel

theorem witness_gap :
    0 ≤ bound - (DufetelleMath.Examples.ArchivedSPXPrimal.AugustClose.Fixings23Memory.pairLeft.price DufetelleMath.Examples.ArchivedSPXPrimal.AugustClose.Fixings23Memory.contract - DufetelleMath.Examples.ArchivedSPXPrimal.AugustClose.Fixings23Memory.pairRight.price DufetelleMath.Examples.ArchivedSPXPrimal.AugustClose.Fixings23Memory.contract) ∧ bound - (DufetelleMath.Examples.ArchivedSPXPrimal.AugustClose.Fixings23Memory.pairLeft.price DufetelleMath.Examples.ArchivedSPXPrimal.AugustClose.Fixings23Memory.contract - DufetelleMath.Examples.ArchivedSPXPrimal.AugustClose.Fixings23Memory.pairRight.price DufetelleMath.Examples.ArchivedSPXPrimal.AugustClose.Fixings23Memory.contract) ≤ (1 / 100000 : ℚ) := by
  rw [DufetelleMath.Examples.ArchivedSPXPrimal.AugustClose.Fixings23Memory.price_gap]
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

end DufetelleMath.Examples.ArchivedSPXDual.AugustClose
