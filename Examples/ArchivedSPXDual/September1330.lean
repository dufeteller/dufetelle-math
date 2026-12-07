import Examples.ArchivedSPXDual.Common
import Examples.ArchivedSPXPrimal.September1330

/-! SPX continuous upper certificates. Regenerate with `scripts/import_v13_spx_duals.py`. -/

namespace DufetelleMath.Examples.ArchivedSPXDual.September1330

open DufetelleMath.MeasureTheory DufetelleMath.MathematicalFinance DufetelleMath.Optimization

open DufetelleMath.Examples.ArchivedSPXPrimal

open DufetelleMath.Examples.ArchivedSPXPrimal.September1330

namespace Fixings01Autocall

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
  | .inl ((), .inl false) => (129363 / 125000)
  | .inl ((), .inr (.inl (⟨6, _⟩, true))) => (799743 / 1250000)
  | .inl ((), .inr (.inr (.inl ⟨5, _⟩))) => (-42099 / 25000)
  | .inl ((), .inr (.inr (.inl ⟨6, _⟩))) => (799743 / 1250000)
  | .inl ((), .inr (.inr (.inr ⟨0, _⟩))) => (11746863 / 1250000)
  | .inl ((), .inr (.inr (.inr ⟨1, _⟩))) => (-9136449 / 625000)
  | .inl ((), .inr (.inr (.inr ⟨2, _⟩))) => (1305207 / 312500)
  | .inl ((), .inr (.inr (.inr ⟨6, _⟩))) => (1305207 / 1250000)
  | .inr (.inl ((), .inl (2, false))) => (1605177 / 12500000)
  | .inr (.inl ((), .inl (2, true))) => (59451 / 500000)
  | .inr (.inl ((), .inl (3, false))) => (59451 / 500000)
  | .inr (.inl ((), .inl (3, true))) => (59451 / 625000)
  | .inr (.inl ((), .inl (4, false))) => (59451 / 625000)
  | .inr (.inl ((), .inl (4, true))) => (178353 / 2500000)
  | .inr (.inl ((), .inl (5, false))) => (178353 / 2500000)
  | .inr (.inl ((), .inl (5, true))) => (59451 / 1250000)
  | .inr (.inl ((), .inl (6, false))) => (59451 / 1250000)
  | .inr (.inl ((), .inl (6, true))) => (59451 / 2500000)
  | .inr (.inl ((), .inl (7, false))) => (59451 / 2500000)
  | .inr (.inl ((), .inr (0, true))) => (1305207 / 1250000)
  | .inr (.inl ((), .inr (1, true))) => (1305207 / 1250000)
  | .inr (.inl ((), .inr (2, true))) => (1305207 / 1250000)
  | .inr (.inl ((), .inr (3, true))) => (1305207 / 1250000)
  | .inr (.inl ((), .inr (4, true))) => (1305207 / 1250000)
  | .inr (.inl ((), .inr (5, true))) => (1305207 / 1250000)
  | .inr (.inl ((), .inr (6, false))) => (129363 / 125000)
  | .inr (.inl ((), .inr (7, false))) => (129363 / 125000)
  | .inr (.inl ((), .inr (8, false))) => (129363 / 125000)
  | .inr (.inl ((), .inr (9, false))) => (129363 / 125000)
  | .inr (.inl ((), .inr (10, false))) => (129363 / 125000)
  | .inr (.inl ((), .inr (11, false))) => (129363 / 125000)
  | _ => 0

def certificate : UpperCertificate Row ℚ where
  multiplier := multipliers
  rowCap i := ((data.linearProblem.rows i).support (multipliers i)).getD 0
  residualBound := 0

def bound : ℚ := (191456347 / 181504375)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : data.verifyTransportUpper certificate bound = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem payoff_pieces : ∀ h, (payout h).verifyPieces firstGrid.cell lastGrid.cell = true := by
  decide +kernel

theorem witness_gap :
    0 ≤ bound - (DufetelleMath.Examples.ArchivedSPXPrimal.September1330.Fixings01Autocall.highLaw.price DufetelleMath.Examples.ArchivedSPXPrimal.September1330.Fixings01Autocall.contract) ∧ bound - (DufetelleMath.Examples.ArchivedSPXPrimal.September1330.Fixings01Autocall.highLaw.price DufetelleMath.Examples.ArchivedSPXPrimal.September1330.Fixings01Autocall.contract) ≤ (1 / 100000 : ℚ) := by
  rw [DufetelleMath.Examples.ArchivedSPXPrimal.September1330.Fixings01Autocall.high_price]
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
  | .inl ((), .inl false) => (-129363 / 125000)
  | .inl ((), .inr (.inl (⟨5, _⟩, false))) => (1541512224601 / 1000000000000)
  | .inl ((), .inr (.inr (.inl ⟨4, _⟩))) => (1541512224601 / 1000000000000)
  | .inl ((), .inr (.inr (.inl ⟨5, _⟩))) => (-1541512224601 / 1000000000000)
  | .inl ((), .inr (.inr (.inr ⟨1, _⟩))) => (-3223465772727 / 500000000000)
  | .inl ((), .inr (.inr (.inr ⟨2, _⟩))) => (7435724727273 / 1000000000000)
  | .inr (.inl ((), .inl (0, false))) => (535059 / 500000)
  | .inr (.inl ((), .inl (0, true))) => (191864590909 / 1000000000000)
  | .inr (.inl ((), .inl (1, false))) => (191864590909 / 1000000000000)
  | .inr (.inl ((), .inl (1, true))) => (178353 / 1000000)
  | .inr (.inl ((), .inr (0, false))) => (-535059 / 500000)
  | .inr (.inl ((), .inr (1, false))) => (-535059 / 500000)
  | .inr (.inl ((), .inr (2, false))) => (-535059 / 500000)
  | .inr (.inl ((), .inr (3, false))) => (-535059 / 500000)
  | .inr (.inl ((), .inr (4, false))) => (-535059 / 500000)
  | .inr (.inl ((), .inr (5, false))) => (-535059 / 500000)
  | .inr (.inl ((), .inr (6, false))) => (-129363 / 125000)
  | .inr (.inl ((), .inr (7, false))) => (-129363 / 125000)
  | .inr (.inl ((), .inr (8, false))) => (-129363 / 125000)
  | .inr (.inl ((), .inr (9, false))) => (-129363 / 125000)
  | .inr (.inl ((), .inr (10, false))) => (-129363 / 125000)
  | .inr (.inl ((), .inr (11, false))) => (-129363 / 125000)
  | _ => 0

def certificate : UpperCertificate Row ℚ where
  multiplier := multipliers
  rowCap i := ((data.linearProblem.rows i).support (multipliers i)).getD 0
  residualBound := (1 / 11000000000000)

def bound : ℚ := (-571832154738458558687 / 556818074484375000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : data.verifyTransportUpper certificate bound = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem payoff_pieces : ∀ h, (payout h).verifyPieces firstGrid.cell lastGrid.cell = true := by
  decide +kernel

theorem witness_gap :
    0 ≤ bound - (-DufetelleMath.Examples.ArchivedSPXPrimal.September1330.Fixings01Autocall.lowLaw.price DufetelleMath.Examples.ArchivedSPXPrimal.September1330.Fixings01Autocall.contract) ∧ bound - (-DufetelleMath.Examples.ArchivedSPXPrimal.September1330.Fixings01Autocall.lowLaw.price DufetelleMath.Examples.ArchivedSPXPrimal.September1330.Fixings01Autocall.contract) ≤ (1 / 100000 : ℚ) := by
  rw [DufetelleMath.Examples.ArchivedSPXPrimal.September1330.Fixings01Autocall.low_price]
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
  | .inl ((), .inr (.inr (.inl ⟨5, _⟩))) => (-1727303339201 / 1000000000000)
  | .inl ((), .inr (.inr (.inr ⟨5, _⟩))) => (187024503961 / 125000000000)
  | .inl ((), .inr (.inr (.inr ⟨6, _⟩))) => (115553653757 / 500000000000)
  | .inr (.inl (false, .inl (0, false))) => (340189143789 / 200000000000)
  | .inr (.inl (false, .inl (0, true))) => (261248885299 / 250000000000)
  | .inr (.inl (false, .inl (1, false))) => (261248885299 / 250000000000)
  | .inr (.inl (false, .inl (1, true))) => (129363 / 125000)
  | .inr (.inl (false, .inl (2, false))) => (1213257 / 1000000)
  | .inr (.inl (false, .inl (2, true))) => (1197521578597 / 1000000000000)
  | .inr (.inl (false, .inl (3, false))) => (1197521578597 / 1000000000000)
  | .inr (.inl (false, .inl (3, true))) => (18096609767 / 15625000000)
  | .inr (.inl (false, .inl (4, false))) => (18096609767 / 15625000000)
  | .inr (.inl (false, .inl (4, true))) => (1118844471579 / 1000000000000)
  | .inr (.inl (false, .inl (5, false))) => (1118844471579 / 1000000000000)
  | .inr (.inl (false, .inl (5, true))) => (107950591807 / 100000000000)
  | .inr (.inl (false, .inl (6, false))) => (107950591807 / 100000000000)
  | .inr (.inl (false, .inl (6, true))) => (520083682281 / 500000000000)
  | .inr (.inl (false, .inl (7, false))) => (520083682281 / 500000000000)
  | .inr (.inl (false, .inl (7, true))) => (129363 / 125000)
  | .inr (.inl (false, .inl (8, false))) => (129363 / 125000)
  | .inr (.inl (false, .inl (8, true))) => (129363 / 125000)
  | .inr (.inl (false, .inl (9, false))) => (129363 / 125000)
  | .inr (.inl (false, .inl (9, true))) => (129363 / 125000)
  | .inr (.inl (false, .inl (10, false))) => (129363 / 125000)
  | .inr (.inl (false, .inl (10, true))) => (129363 / 125000)
  | .inr (.inl (false, .inl (11, false))) => (129363 / 125000)
  | .inr (.inl (false, .inl (11, true))) => (129363 / 125000)
  | .inr (.inl (false, .inl (12, false))) => (129363 / 125000)
  | .inr (.inl (false, .inr (0, false))) => (-340189143789 / 200000000000)
  | .inr (.inl (false, .inr (0, true))) => (1727303339201 / 1000000000000)
  | .inr (.inl (false, .inr (1, false))) => (-340189143789 / 200000000000)
  | .inr (.inl (false, .inr (1, true))) => (1727303339201 / 1000000000000)
  | .inr (.inl (false, .inr (2, false))) => (-340189143789 / 200000000000)
  | .inr (.inl (false, .inr (2, true))) => (1727303339201 / 1000000000000)
  | .inr (.inl (false, .inr (3, false))) => (-340189143789 / 200000000000)
  | .inr (.inl (false, .inr (3, true))) => (1727303339201 / 1000000000000)
  | .inr (.inl (false, .inr (4, false))) => (-340189143789 / 200000000000)
  | .inr (.inl (false, .inr (4, true))) => (1727303339201 / 1000000000000)
  | .inr (.inl (false, .inr (5, false))) => (-340189143789 / 200000000000)
  | .inr (.inl (false, .inr (5, true))) => (1727303339201 / 1000000000000)
  | .inr (.inl (true, .inl (0, false))) => (17607 / 500000)
  | .inr (.inl (true, .inl (0, true))) => (-843039409091 / 1000000000000)
  | .inr (.inl (true, .inl (1, false))) => (-843039409091 / 1000000000000)
  | .inr (.inl (true, .inl (1, true))) => (-856551 / 1000000)
  | .inr (.inl (true, .inl (2, false))) => (-129363 / 125000)
  | .inr (.inl (true, .inl (2, true))) => (-129363 / 125000)
  | .inr (.inl (true, .inl (3, false))) => (-129363 / 125000)
  | .inr (.inl (true, .inl (3, true))) => (-129363 / 125000)
  | .inr (.inl (true, .inl (4, false))) => (-129363 / 125000)
  | .inr (.inl (true, .inl (4, true))) => (-129363 / 125000)
  | .inr (.inl (true, .inl (5, false))) => (-129363 / 125000)
  | .inr (.inl (true, .inl (5, true))) => (-129363 / 125000)
  | .inr (.inl (true, .inl (6, false))) => (-129363 / 125000)
  | .inr (.inl (true, .inl (6, true))) => (-129363 / 125000)
  | .inr (.inl (true, .inl (7, false))) => (-129363 / 125000)
  | .inr (.inl (true, .inl (7, true))) => (-129363 / 125000)
  | .inr (.inl (true, .inl (8, false))) => (-129363 / 125000)
  | .inr (.inl (true, .inl (8, true))) => (-129363 / 125000)
  | .inr (.inl (true, .inl (9, false))) => (-129363 / 125000)
  | .inr (.inl (true, .inl (9, true))) => (-129363 / 125000)
  | .inr (.inl (true, .inl (10, false))) => (-129363 / 125000)
  | .inr (.inl (true, .inl (10, true))) => (-129363 / 125000)
  | .inr (.inl (true, .inl (11, false))) => (-129363 / 125000)
  | .inr (.inl (true, .inl (11, true))) => (-129363 / 125000)
  | .inr (.inl (true, .inl (12, false))) => (-129363 / 125000)
  | .inr (.inl (true, .inr (0, false))) => (-17607 / 500000)
  | .inr (.inl (true, .inr (1, false))) => (-17607 / 500000)
  | .inr (.inl (true, .inr (2, false))) => (-17607 / 500000)
  | .inr (.inl (true, .inr (3, false))) => (-17607 / 500000)
  | .inr (.inl (true, .inr (4, false))) => (-17607 / 500000)
  | .inr (.inl (true, .inr (5, false))) => (-17607 / 500000)
  | _ => 0

def certificate : UpperCertificate Row ℚ where
  multiplier := multipliers
  rowCap i := ((data.linearProblem.rows i).support (multipliers i)).getD 0
  residualBound := (1083419 / 870138000000000000)

def bound : ℚ := (371524123100659792573 / 31586770770750000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : data.verifyTransportUpper certificate bound = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem payoff_pieces : ∀ h, (payout h).verifyPieces firstGrid.cell lastGrid.cell = true := by
  decide +kernel

theorem witness_gap :
    0 ≤ bound - (DufetelleMath.Examples.ArchivedSPXPrimal.September1330.Fixings01Autocall.pairLeft.price DufetelleMath.Examples.ArchivedSPXPrimal.September1330.Fixings01Autocall.contract - DufetelleMath.Examples.ArchivedSPXPrimal.September1330.Fixings01Autocall.pairRight.price DufetelleMath.Examples.ArchivedSPXPrimal.September1330.Fixings01Autocall.contract) ∧ bound - (DufetelleMath.Examples.ArchivedSPXPrimal.September1330.Fixings01Autocall.pairLeft.price DufetelleMath.Examples.ArchivedSPXPrimal.September1330.Fixings01Autocall.contract - DufetelleMath.Examples.ArchivedSPXPrimal.September1330.Fixings01Autocall.pairRight.price DufetelleMath.Examples.ArchivedSPXPrimal.September1330.Fixings01Autocall.contract) ≤ (1 / 100000 : ℚ) := by
  rw [DufetelleMath.Examples.ArchivedSPXPrimal.September1330.Fixings01Autocall.price_gap]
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
  | .inl ((), .inl false) => (1024953 / 1000000)
  | .inl ((), .inr (.inl (⟨4, _⟩, false))) => (563276843843 / 1000000000000)
  | .inl ((), .inr (.inl (⟨5, _⟩, true))) => (112655368769 / 1000000000000)
  | .inl ((), .inr (.inl (⟨7, _⟩, true))) => (170823394759 / 250000000000)
  | .inl ((), .inr (.inr (.inl ⟨3, _⟩))) => (-675932212611 / 1000000000000)
  | .inl ((), .inr (.inr (.inl ⟨4, _⟩))) => (112655368769 / 1000000000000)
  | .inl ((), .inr (.inr (.inl ⟨5, _⟩))) => (-591717278227 / 500000000000)
  | .inl ((), .inr (.inr (.inl ⟨6, _⟩))) => (170823394759 / 250000000000)
  | .inl ((), .inr (.inr (.inr ⟨0, _⟩))) => (1162961898383 / 500000000000)
  | .inl ((), .inr (.inr (.inr ⟨1, _⟩))) => (-1978245341929 / 500000000000)
  | .inl ((), .inr (.inr (.inr ⟨2, _⟩))) => (1422216044553 / 500000000000)
  | .inl ((), .inr (.inr (.inr ⟨3, _⟩))) => (-424561071773 / 200000000000)
  | .inl ((), .inr (.inr (.inr ⟨4, _⟩))) => (51099897429 / 125000000000)
  | .inl ((), .inr (.inr (.inr ⟨6, _⟩))) => (250070488709 / 500000000000)
  | .inr (.inl ((), .inl (2, false))) => (31783118457 / 1000000000000)
  | .inr (.inl ((), .inl (2, true))) => (1655370753 / 31250000000)
  | .inr (.inl ((), .inl (3, false))) => (13613462249 / 500000000000)
  | .inr (.inl ((), .inl (3, true))) => (7918219799 / 500000000000)
  | .inr (.inl ((), .inl (4, false))) => (7918219799 / 500000000000)
  | .inr (.inl ((), .inl (4, true))) => (18976312519 / 500000000000)
  | .inr (.inl ((), .inl (5, false))) => (18976312519 / 500000000000)
  | .inr (.inl ((), .inl (5, true))) => (21740835699 / 500000000000)
  | .inr (.inl ((), .inl (6, false))) => (21740835699 / 500000000000)
  | .inr (.inl ((), .inl (6, true))) => (22780969799 / 1000000000000)
  | .inr (.inl ((), .inl (7, false))) => (22780969799 / 1000000000000)
  | .inr (.inl ((), .inl (7, true))) => (113904849 / 10000000000)
  | .inr (.inl ((), .inl (8, false))) => (113904849 / 10000000000)
  | .inr (.inl ((), .inr (0, true))) => (1063417821261 / 1000000000000)
  | .inr (.inl ((), .inr (1, true))) => (1063417821261 / 1000000000000)
  | .inr (.inl ((), .inr (2, true))) => (1063417821261 / 1000000000000)
  | .inr (.inl ((), .inr (3, true))) => (1063417821261 / 1000000000000)
  | .inr (.inl ((), .inr (4, false))) => (537856679521 / 1000000000000)
  | .inr (.inl ((), .inr (4, true))) => (250070488709 / 500000000000)
  | .inr (.inl ((), .inr (5, false))) => (537856679521 / 1000000000000)
  | .inr (.inl ((), .inr (5, true))) => (250070488709 / 500000000000)
  | .inr (.inl ((), .inr (6, false))) => (537856679521 / 1000000000000)
  | .inr (.inl ((), .inr (6, true))) => (250070488709 / 500000000000)
  | .inr (.inl ((), .inr (7, false))) => (1024953 / 1000000)
  | .inr (.inl ((), .inr (8, false))) => (1024953 / 1000000)
  | .inr (.inl ((), .inr (9, false))) => (1024953 / 1000000)
  | .inr (.inl ((), .inr (10, false))) => (1024953 / 1000000)
  | .inr (.inl ((), .inr (11, false))) => (1024953 / 1000000)
  | .inr (.inl ((), .inr (12, false))) => (1024953 / 1000000)
  | _ => 0

def certificate : UpperCertificate Row ℚ where
  multiplier := multipliers
  rowCap i := ((data.linearProblem.rows i).support (multipliers i)).getD 0
  residualBound := (38743 / 30213125000000000)

def bound : ℚ := (8383981588242875031319 / 8099171992500000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : data.verifyTransportUpper certificate bound = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem payoff_pieces : ∀ h, (payout h).verifyPieces firstGrid.cell lastGrid.cell = true := by
  decide +kernel

theorem witness_gap :
    0 ≤ bound - (DufetelleMath.Examples.ArchivedSPXPrimal.September1330.Fixings01Memory.highLaw.price DufetelleMath.Examples.ArchivedSPXPrimal.September1330.Fixings01Memory.contract) ∧ bound - (DufetelleMath.Examples.ArchivedSPXPrimal.September1330.Fixings01Memory.highLaw.price DufetelleMath.Examples.ArchivedSPXPrimal.September1330.Fixings01Memory.contract) ≤ (1 / 100000 : ℚ) := by
  rw [DufetelleMath.Examples.ArchivedSPXPrimal.September1330.Fixings01Memory.high_price]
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
  | .inl ((), .inl false) => (-1194813 / 1000000)
  | .inl ((), .inl true) => (77690892857 / 500000000000)
  | .inl ((), .inr (.inl (⟨5, _⟩, true))) => (114407667367 / 125000000000)
  | .inl ((), .inr (.inl (⟨6, _⟩, false))) => (1115204029017 / 1000000000000)
  | .inl ((), .inr (.inr (.inl ⟨0, _⟩))) => (-157293970229 / 1000000000000)
  | .inl ((), .inr (.inr (.inl ⟨3, _⟩))) => (-379939776611 / 500000000000)
  | .inl ((), .inr (.inr (.inl ⟨4, _⟩))) => (2030465367953 / 1000000000000)
  | .inl ((), .inr (.inr (.inl ⟨5, _⟩))) => (-1115204029017 / 1000000000000)
  | .inl ((), .inr (.inr (.inr ⟨1, _⟩))) => (-549769009091 / 200000000000)
  | .inl ((), .inr (.inr (.inr ⟨2, _⟩))) => (3893020012987 / 1000000000000)
  | .inl ((), .inr (.inr (.inr ⟨3, _⟩))) => (-1833505071429 / 1000000000000)
  | .inl ((), .inr (.inr (.inr ⟨4, _⟩))) => (839061642857 / 500000000000)
  | .inl ((), .inr (.inr (.inr ⟨9, _⟩))) => (77690892857 / 500000000000)
  | .inr (.inl ((), .inl (0, false))) => (2380871 / 2000000)
  | .inr (.inl ((), .inl (0, true))) => (174170840909 / 1000000000000)
  | .inr (.inl ((), .inl (1, false))) => (174170840909 / 1000000000000)
  | .inr (.inl ((), .inl (1, true))) => (19817 / 125000)
  | .inr (.inl ((), .inl (2, false))) => (59451 / 1000000)
  | .inr (.inl ((), .inl (2, true))) => (59451 / 1000000)
  | .inr (.inl ((), .inl (3, false))) => (59451 / 1000000)
  | .inr (.inl ((), .inl (3, true))) => (59451 / 1000000)
  | .inr (.inl ((), .inl (4, false))) => (59451 / 1000000)
  | .inr (.inl ((), .inl (4, true))) => (59451 / 1000000)
  | .inr (.inl ((), .inl (5, false))) => (59451 / 1000000)
  | .inr (.inl ((), .inl (5, true))) => (8493 / 400000)
  | .inr (.inl ((), .inl (6, false))) => (8493 / 400000)
  | .inr (.inl ((), .inl (6, true))) => (2831 / 160000)
  | .inr (.inl ((), .inl (7, false))) => (2831 / 160000)
  | .inr (.inl ((), .inl (7, true))) => (2831 / 200000)
  | .inr (.inl ((), .inl (8, false))) => (2831 / 200000)
  | .inr (.inl ((), .inl (8, true))) => (8493 / 800000)
  | .inr (.inl ((), .inl (9, false))) => (8493 / 800000)
  | .inr (.inl ((), .inl (9, true))) => (2831 / 400000)
  | .inr (.inl ((), .inl (10, false))) => (2831 / 400000)
  | .inr (.inl ((), .inl (10, true))) => (2831 / 800000)
  | .inr (.inl ((), .inl (11, false))) => (2831 / 800000)
  | .inr (.inl ((), .inr (0, false))) => (-2380871 / 2000000)
  | .inr (.inl ((), .inr (0, true))) => (77690892857 / 500000000000)
  | .inr (.inl ((), .inr (1, false))) => (-1050301 / 1000000)
  | .inr (.inl ((), .inr (2, false))) => (-1050301 / 1000000)
  | .inr (.inl ((), .inr (3, false))) => (-1050301 / 1000000)
  | .inr (.inl ((), .inr (4, false))) => (-1050301 / 1000000)
  | .inr (.inl ((), .inr (5, false))) => (-2440577 / 2000000)
  | .inr (.inl ((), .inr (5, true))) => (77690892857 / 500000000000)
  | .inr (.inl ((), .inr (6, false))) => (-2440577 / 2000000)
  | .inr (.inl ((), .inr (6, true))) => (77690892857 / 500000000000)
  | .inr (.inl ((), .inr (7, false))) => (-1194813 / 1000000)
  | .inr (.inl ((), .inr (7, true))) => (77690892857 / 500000000000)
  | .inr (.inl ((), .inr (8, false))) => (-1194813 / 1000000)
  | .inr (.inl ((), .inr (8, true))) => (77690892857 / 500000000000)
  | .inr (.inl ((), .inr (9, false))) => (-1194813 / 1000000)
  | .inr (.inl ((), .inr (9, true))) => (77690892857 / 500000000000)
  | .inr (.inl ((), .inr (10, false))) => (-1194813 / 1000000)
  | .inr (.inl ((), .inr (10, true))) => (77690892857 / 500000000000)
  | .inr (.inl ((), .inr (11, false))) => (-1194813 / 1000000)
  | .inr (.inl ((), .inr (11, true))) => (77690892857 / 500000000000)
  | .inr (.inl ((), .inr (12, false))) => (-1194813 / 1000000)
  | .inr (.inl ((), .inr (12, true))) => (77690892857 / 500000000000)
  | _ => 0

def certificate : UpperCertificate Row ℚ where
  multiplier := multipliers
  rowCap i := ((data.linearProblem.rows i).support (multipliers i)).getD 0
  residualBound := (1242809 / 870138000000000000)

def bound : ℚ := (-127400172315859077156019 / 126347083083000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : data.verifyTransportUpper certificate bound = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem payoff_pieces : ∀ h, (payout h).verifyPieces firstGrid.cell lastGrid.cell = true := by
  decide +kernel

theorem witness_gap :
    0 ≤ bound - (-DufetelleMath.Examples.ArchivedSPXPrimal.September1330.Fixings01Memory.lowLaw.price DufetelleMath.Examples.ArchivedSPXPrimal.September1330.Fixings01Memory.contract) ∧ bound - (-DufetelleMath.Examples.ArchivedSPXPrimal.September1330.Fixings01Memory.lowLaw.price DufetelleMath.Examples.ArchivedSPXPrimal.September1330.Fixings01Memory.contract) ≤ (1 / 100000 : ℚ) := by
  rw [DufetelleMath.Examples.ArchivedSPXPrimal.September1330.Fixings01Memory.low_price]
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
  | .inl ((), .inl false) => (-109820273809 / 1000000000000)
  | .inl ((), .inl true) => (25114903821 / 250000000000)
  | .inl ((), .inr (.inl (⟨4, _⟩, false))) => (468171539083 / 1000000000000)
  | .inl ((), .inr (.inl (⟨5, _⟩, true))) => (93634307817 / 1000000000000)
  | .inl ((), .inr (.inl (⟨11, _⟩, false))) => (98743824681 / 1000000000000)
  | .inl ((), .inr (.inl (⟨12, _⟩, false))) => (25114903821 / 250000000000)
  | .inl ((), .inr (.inr (.inl ⟨0, _⟩))) => (-17980475853 / 200000000000)
  | .inl ((), .inr (.inr (.inl ⟨3, _⟩))) => (-5618058469 / 10000000000)
  | .inl ((), .inr (.inr (.inl ⟨4, _⟩))) => (93634307817 / 1000000000000)
  | .inl ((), .inr (.inr (.inl ⟨5, _⟩))) => (-137023996959 / 125000000000)
  | .inl ((), .inr (.inr (.inr ⟨0, _⟩))) => (84271926873 / 500000000000)
  | .inl ((), .inr (.inr (.inr ⟨2, _⟩))) => (97997935977 / 200000000000)
  | .inl ((), .inr (.inr (.inr ⟨3, _⟩))) => (-802908923581 / 1000000000000)
  | .inl ((), .inr (.inr (.inr ⟨4, _⟩))) => (702449308297 / 1000000000000)
  | .inl ((), .inr (.inr (.inr ⟨5, _⟩))) => (949525220467 / 1000000000000)
  | .inl ((), .inr (.inr (.inr ⟨6, _⟩))) => (29333351041 / 200000000000)
  | .inl ((), .inr (.inr (.inr ⟨9, _⟩))) => (25114903821 / 250000000000)
  | .inr (.inl (false, .inl (0, false))) => (407674826277 / 250000000000)
  | .inr (.inl (false, .inl (0, true))) => (1030244510729 / 1000000000000)
  | .inr (.inl (false, .inl (1, false))) => (1030244510729 / 1000000000000)
  | .inr (.inl (false, .inl (1, true))) => (255581043867 / 250000000000)
  | .inr (.inl (false, .inl (2, false))) => (560045872331 / 500000000000)
  | .inr (.inl (false, .inl (2, true))) => (552462753339 / 500000000000)
  | .inr (.inl (false, .inl (3, false))) => (552462753339 / 500000000000)
  | .inr (.inl (false, .inl (3, true))) => (1070834776217 / 1000000000000)
  | .inr (.inl (false, .inl (4, false))) => (1070834776217 / 1000000000000)
  | .inr (.inl (false, .inl (4, true))) => (1050862554449 / 1000000000000)
  | .inr (.inl (false, .inl (5, false))) => (274032108937 / 250000000000)
  | .inr (.inl (false, .inl (5, true))) => (272136329189 / 250000000000)
  | .inr (.inl (false, .inl (6, false))) => (272136329189 / 250000000000)
  | .inr (.inl (false, .inl (6, true))) => (210125944359 / 200000000000)
  | .inr (.inl (false, .inl (7, false))) => (210125944359 / 200000000000)
  | .inr (.inl (false, .inl (7, true))) => (128208055573 / 125000000000)
  | .inr (.inl (false, .inl (8, false))) => (128208055573 / 125000000000)
  | .inr (.inl (false, .inl (8, true))) => (255581043867 / 250000000000)
  | .inr (.inl (false, .inl (9, false))) => (255581043867 / 250000000000)
  | .inr (.inl (false, .inl (9, true))) => (255581043867 / 250000000000)
  | .inr (.inl (false, .inl (10, false))) => (255581043867 / 250000000000)
  | .inr (.inl (false, .inl (10, true))) => (255581043867 / 250000000000)
  | .inr (.inl (false, .inl (11, false))) => (255581043867 / 250000000000)
  | .inr (.inl (false, .inl (11, true))) => (255581043867 / 250000000000)
  | .inr (.inl (false, .inl (12, false))) => (255581043867 / 250000000000)
  | .inr (.inl (false, .inl (12, true))) => (255581043867 / 250000000000)
  | .inr (.inl (false, .inl (13, false))) => (255581043867 / 250000000000)
  | .inr (.inl (false, .inr (0, false))) => (-407674826277 / 250000000000)
  | .inr (.inl (false, .inr (0, true))) => (1664823130039 / 1000000000000)
  | .inr (.inl (false, .inr (1, false))) => (-407674826277 / 250000000000)
  | .inr (.inl (false, .inr (1, true))) => (1664823130039 / 1000000000000)
  | .inr (.inl (false, .inr (2, false))) => (-407674826277 / 250000000000)
  | .inr (.inl (false, .inr (2, true))) => (1664823130039 / 1000000000000)
  | .inr (.inl (false, .inr (3, false))) => (-407674826277 / 250000000000)
  | .inr (.inl (false, .inr (3, true))) => (1664823130039 / 1000000000000)
  | .inr (.inl (false, .inr (4, false))) => (-1073708141871 / 1000000000000)
  | .inr (.inl (false, .inr (4, true))) => (137023996959 / 125000000000)
  | .inr (.inl (false, .inr (5, false))) => (-1073708141871 / 1000000000000)
  | .inr (.inl (false, .inr (5, true))) => (137023996959 / 125000000000)
  | .inr (.inl (false, .inr (6, false))) => (-1073708141871 / 1000000000000)
  | .inr (.inl (false, .inr (6, true))) => (137023996959 / 125000000000)
  | .inr (.inl (false, .inr (7, false))) => (657206133 / 250000000000)
  | .inr (.inl (false, .inr (8, false))) => (657206133 / 250000000000)
  | .inr (.inl (false, .inr (9, false))) => (657206133 / 250000000000)
  | .inr (.inl (false, .inr (10, false))) => (657206133 / 250000000000)
  | .inr (.inl (false, .inr (11, false))) => (270350207 / 250000000000)
  | .inr (.inl (false, .inr (11, true))) => (1715790603 / 1000000000000)
  | .inr (.inl (false, .inr (12, false))) => (657206133 / 250000000000)
  | .inr (.inl (true, .inl (0, false))) => (108071598341 / 1000000000000)
  | .inr (.inl (true, .inl (0, true))) => (-850033768193 / 1000000000000)
  | .inr (.inl (true, .inl (1, false))) => (-850033768193 / 1000000000000)
  | .inr (.inl (true, .inl (1, true))) => (-215947043867 / 250000000000)
  | .inr (.inl (true, .inl (2, false))) => (-480777872331 / 500000000000)
  | .inr (.inl (true, .inl (2, true))) => (-192167867007 / 200000000000)
  | .inr (.inl (true, .inl (3, false))) => (-192167867007 / 200000000000)
  | .inr (.inl (true, .inl (3, true))) => (-240718293867 / 250000000000)
  | .inr (.inl (true, .inl (4, false))) => (-240718293867 / 250000000000)
  | .inr (.inl (true, .inl (4, true))) => (-240718293867 / 250000000000)
  | .inr (.inl (true, .inl (5, false))) => (-7876086381 / 7812500000)
  | .inr (.inl (true, .inl (5, true))) => (-502774496609 / 500000000000)
  | .inr (.inl (true, .inl (6, false))) => (-504298320621 / 500000000000)
  | .inr (.inl (true, .inl (6, true))) => (-1010884563613 / 1000000000000)
  | .inr (.inl (true, .inl (7, false))) => (-1010884563613 / 1000000000000)
  | .inr (.inl (true, .inl (7, true))) => (-31661640187 / 31250000000)
  | .inr (.inl (true, .inl (8, false))) => (-31661640187 / 31250000000)
  | .inr (.inl (true, .inl (8, true))) => (-203092081671 / 200000000000)
  | .inr (.inl (true, .inl (9, false))) => (-203092081671 / 200000000000)
  | .inr (.inl (true, .inl (9, true))) => (-508874165363 / 500000000000)
  | .inr (.inl (true, .inl (10, false))) => (-508874165363 / 500000000000)
  | .inr (.inl (true, .inl (10, true))) => (-1020036253097 / 1000000000000)
  | .inr (.inl (true, .inl (11, false))) => (-1020036253097 / 1000000000000)
  | .inr (.inl (true, .inl (11, true))) => (-255581043867 / 250000000000)
  | .inr (.inl (true, .inl (12, false))) => (-255581043867 / 250000000000)
  | .inr (.inl (true, .inl (12, true))) => (-255581043867 / 250000000000)
  | .inr (.inl (true, .inl (13, false))) => (-255581043867 / 250000000000)
  | .inr (.inl (true, .inr (0, false))) => (-108071598341 / 1000000000000)
  | .inr (.inl (true, .inr (0, true))) => (17980475853 / 200000000000)
  | .inr (.inl (true, .inr (1, false))) => (-6994206133 / 250000000000)
  | .inr (.inl (true, .inr (2, false))) => (-6994206133 / 250000000000)
  | .inr (.inl (true, .inr (3, false))) => (-6994206133 / 250000000000)
  | .inr (.inl (true, .inr (4, false))) => (-137924598341 / 1000000000000)
  | .inr (.inl (true, .inr (4, true))) => (25114903821 / 250000000000)
  | .inr (.inl (true, .inr (5, false))) => (-137924598341 / 1000000000000)
  | .inr (.inl (true, .inr (5, true))) => (25114903821 / 250000000000)
  | .inr (.inl (true, .inr (6, false))) => (-137924598341 / 1000000000000)
  | .inr (.inl (true, .inr (6, true))) => (25114903821 / 250000000000)
  | .inr (.inl (true, .inr (7, false))) => (-112449098341 / 1000000000000)
  | .inr (.inl (true, .inr (7, true))) => (25114903821 / 250000000000)
  | .inr (.inl (true, .inr (8, false))) => (-112449098341 / 1000000000000)
  | .inr (.inl (true, .inr (8, true))) => (25114903821 / 250000000000)
  | .inr (.inl (true, .inr (9, false))) => (-112449098341 / 1000000000000)
  | .inr (.inl (true, .inr (9, true))) => (25114903821 / 250000000000)
  | .inr (.inl (true, .inr (10, false))) => (-112449098341 / 1000000000000)
  | .inr (.inl (true, .inr (10, true))) => (25114903821 / 250000000000)
  | .inr (.inl (true, .inr (11, false))) => (-657206133 / 250000000000)
  | _ => 0

def certificate : UpperCertificate Row ℚ where
  multiplier := multipliers
  rowCap i := ((data.linearProblem.rows i).support (multipliers i)).getD 0
  residualBound := (199159 / 241705000000000000)

def bound : ℚ := (2520437916714512358737 / 210578471805000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : data.verifyTransportUpper certificate bound = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem payoff_pieces : ∀ h, (payout h).verifyPieces firstGrid.cell lastGrid.cell = true := by
  decide +kernel

theorem witness_gap :
    0 ≤ bound - (DufetelleMath.Examples.ArchivedSPXPrimal.September1330.Fixings01Memory.pairLeft.price DufetelleMath.Examples.ArchivedSPXPrimal.September1330.Fixings01Memory.contract - DufetelleMath.Examples.ArchivedSPXPrimal.September1330.Fixings01Memory.pairRight.price DufetelleMath.Examples.ArchivedSPXPrimal.September1330.Fixings01Memory.contract) ∧ bound - (DufetelleMath.Examples.ArchivedSPXPrimal.September1330.Fixings01Memory.pairLeft.price DufetelleMath.Examples.ArchivedSPXPrimal.September1330.Fixings01Memory.contract - DufetelleMath.Examples.ArchivedSPXPrimal.September1330.Fixings01Memory.pairRight.price DufetelleMath.Examples.ArchivedSPXPrimal.September1330.Fixings01Memory.contract) ≤ (1 / 100000 : ℚ) := by
  rw [DufetelleMath.Examples.ArchivedSPXPrimal.September1330.Fixings01Memory.price_gap]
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
  | .inl ((), .inl false) => (129363 / 125000)
  | .inl ((), .inr (.inr (.inl ⟨5, _⟩))) => (-514812409091 / 500000000000)
  | .inl ((), .inr (.inr (.inr ⟨0, _⟩))) => (5155911 / 500000)
  | .inl ((), .inr (.inr (.inr ⟨1, _⟩))) => (-3175605109091 / 200000000000)
  | .inl ((), .inr (.inr (.inr ⟨2, _⟩))) => (4536578727273 / 1000000000000)
  | .inl ((), .inr (.inr (.inr ⟨6, _⟩))) => (100626409091 / 250000000000)
  | .inl ((), .inr (.inr (.inr ⟨7, _⟩))) => (313559590909 / 500000000000)
  | .inr (.inl ((), .inl (2, false))) => (140463437547 / 1000000000000)
  | .inr (.inl ((), .inl (2, true))) => (131113351057 / 1000000000000)
  | .inr (.inl ((), .inl (3, false))) => (131113351057 / 1000000000000)
  | .inr (.inl ((), .inl (3, true))) => (53869067417 / 500000000000)
  | .inr (.inl ((), .inl (4, false))) => (53869067417 / 500000000000)
  | .inr (.inl ((), .inl (4, true))) => (8436291861 / 100000000000)
  | .inr (.inl ((), .inl (5, false))) => (8436291861 / 100000000000)
  | .inr (.inl ((), .inl (5, true))) => (60987702387 / 1000000000000)
  | .inr (.inl ((), .inl (6, false))) => (60987702387 / 1000000000000)
  | .inr (.inl ((), .inl (6, true))) => (37612486163 / 1000000000000)
  | .inr (.inl ((), .inl (7, false))) => (37612486163 / 1000000000000)
  | .inr (.inl ((), .inl (7, true))) => (711863497 / 50000000000)
  | .inr (.inl ((), .inl (8, false))) => (711863497 / 50000000000)
  | .inr (.inl ((), .inr (0, true))) => (514812409091 / 500000000000)
  | .inr (.inl ((), .inr (1, true))) => (514812409091 / 500000000000)
  | .inr (.inl ((), .inr (2, true))) => (514812409091 / 500000000000)
  | .inr (.inl ((), .inr (3, true))) => (514812409091 / 500000000000)
  | .inr (.inl ((), .inr (4, true))) => (514812409091 / 500000000000)
  | .inr (.inl ((), .inr (5, true))) => (514812409091 / 500000000000)
  | .inr (.inl ((), .inr (6, false))) => (129363 / 125000)
  | .inr (.inl ((), .inr (7, false))) => (129363 / 125000)
  | .inr (.inl ((), .inr (8, false))) => (129363 / 125000)
  | .inr (.inl ((), .inr (9, false))) => (129363 / 125000)
  | .inr (.inl ((), .inr (10, false))) => (129363 / 125000)
  | .inr (.inl ((), .inr (11, false))) => (129363 / 125000)
  | _ => 0

def certificate : UpperCertificate Row ℚ where
  multiplier := multipliers
  rowCap i := ((data.linearProblem.rows i).support (multipliers i)).getD 0
  residualBound := (61531 / 144939000000000000)

def bound : ℚ := (33191775310060625342399 / 31568475129750000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : data.verifyTransportUpper certificate bound = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem payoff_pieces : ∀ h, (payout h).verifyPieces firstGrid.cell lastGrid.cell = true := by
  decide +kernel

theorem witness_gap :
    0 ≤ bound - (DufetelleMath.Examples.ArchivedSPXPrimal.September1330.Fixings02Autocall.highLaw.price DufetelleMath.Examples.ArchivedSPXPrimal.September1330.Fixings02Autocall.contract) ∧ bound - (DufetelleMath.Examples.ArchivedSPXPrimal.September1330.Fixings02Autocall.highLaw.price DufetelleMath.Examples.ArchivedSPXPrimal.September1330.Fixings02Autocall.contract) ≤ (1 / 100000 : ℚ) := by
  rw [DufetelleMath.Examples.ArchivedSPXPrimal.September1330.Fixings02Autocall.high_price]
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
  | .inl ((), .inl false) => (-129363 / 125000)
  | .inl ((), .inr (.inl (⟨5, _⟩, false))) => (1366585126017 / 1000000000000)
  | .inl ((), .inr (.inr (.inl ⟨4, _⟩))) => (1366585126017 / 1000000000000)
  | .inl ((), .inr (.inr (.inl ⟨5, _⟩))) => (-1366585126017 / 1000000000000)
  | .inl ((), .inr (.inr (.inr ⟨1, _⟩))) => (-1610799340909 / 250000000000)
  | .inl ((), .inr (.inr (.inr ⟨2, _⟩))) => (3715708909091 / 500000000000)
  | .inr (.inl ((), .inl (0, false))) => (533061 / 500000)
  | .inr (.inl ((), .inl (0, true))) => (47787034091 / 250000000000)
  | .inr (.inl ((), .inl (1, false))) => (47787034091 / 250000000000)
  | .inr (.inl ((), .inl (1, true))) => (177687 / 1000000)
  | .inr (.inl ((), .inr (0, false))) => (-533061 / 500000)
  | .inr (.inl ((), .inr (1, false))) => (-533061 / 500000)
  | .inr (.inl ((), .inr (2, false))) => (-533061 / 500000)
  | .inr (.inl ((), .inr (3, false))) => (-533061 / 500000)
  | .inr (.inl ((), .inr (4, false))) => (-533061 / 500000)
  | .inr (.inl ((), .inr (5, false))) => (-533061 / 500000)
  | .inr (.inl ((), .inr (6, false))) => (-129363 / 125000)
  | .inr (.inl ((), .inr (7, false))) => (-129363 / 125000)
  | .inr (.inl ((), .inr (8, false))) => (-129363 / 125000)
  | .inr (.inl ((), .inr (9, false))) => (-129363 / 125000)
  | .inr (.inl ((), .inr (10, false))) => (-129363 / 125000)
  | .inr (.inl ((), .inr (11, false))) => (-129363 / 125000)
  | _ => 0

def certificate : UpperCertificate Row ℚ where
  multiplier := multipliers
  rowCap i := ((data.linearProblem.rows i).support (multipliers i)).getD 0
  residualBound := (6289 / 18117375000000000)

def bound : ℚ := (-2473290732841075840309 / 2428344240750000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : data.verifyTransportUpper certificate bound = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem payoff_pieces : ∀ h, (payout h).verifyPieces firstGrid.cell lastGrid.cell = true := by
  decide +kernel

theorem witness_gap :
    0 ≤ bound - (-DufetelleMath.Examples.ArchivedSPXPrimal.September1330.Fixings02Autocall.lowLaw.price DufetelleMath.Examples.ArchivedSPXPrimal.September1330.Fixings02Autocall.contract) ∧ bound - (-DufetelleMath.Examples.ArchivedSPXPrimal.September1330.Fixings02Autocall.lowLaw.price DufetelleMath.Examples.ArchivedSPXPrimal.September1330.Fixings02Autocall.contract) ≤ (1 / 100000 : ℚ) := by
  rw [DufetelleMath.Examples.ArchivedSPXPrimal.September1330.Fixings02Autocall.low_price]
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
  | .inl ((), .inr (.inr (.inl ⟨5, _⟩))) => (-99786018213 / 62500000000)
  | .inl ((), .inr (.inr (.inr ⟨0, _⟩))) => (304177918431 / 500000000000)
  | .inl ((), .inr (.inr (.inr ⟨1, _⟩))) => (-48668466949 / 40000000000)
  | .inl ((), .inr (.inr (.inr ⟨2, _⟩))) => (304177918431 / 500000000000)
  | .inl ((), .inr (.inr (.inr ⟨5, _⟩))) => (28995486893 / 25000000000)
  | .inl ((), .inr (.inr (.inr ⟨6, _⟩))) => (54594601961 / 125000000000)
  | .inr (.inl (false, .inl (0, false))) => (62941775843 / 40000000000)
  | .inr (.inl (false, .inl (0, true))) => (129363 / 125000)
  | .inr (.inl (false, .inl (1, false))) => (129363 / 125000)
  | .inr (.inl (false, .inl (1, true))) => (129363 / 125000)
  | .inr (.inl (false, .inl (2, false))) => (301076056169 / 250000000000)
  | .inr (.inl (false, .inl (2, true))) => (297451404221 / 250000000000)
  | .inr (.inl (false, .inl (3, false))) => (297451404221 / 250000000000)
  | .inr (.inl (false, .inl (3, true))) => (288389774351 / 250000000000)
  | .inr (.inl (false, .inl (4, false))) => (288389774351 / 250000000000)
  | .inr (.inl (false, .inl (4, true))) => (279328144481 / 250000000000)
  | .inr (.inl (false, .inl (5, false))) => (279328144481 / 250000000000)
  | .inr (.inl (false, .inl (5, true))) => (216213211689 / 200000000000)
  | .inr (.inl (false, .inl (6, false))) => (216213211689 / 200000000000)
  | .inr (.inl (false, .inl (6, true))) => (208963907793 / 200000000000)
  | .inr (.inl (false, .inl (7, false))) => (208963907793 / 200000000000)
  | .inr (.inl (false, .inl (7, true))) => (129363 / 125000)
  | .inr (.inl (false, .inl (8, false))) => (129363 / 125000)
  | .inr (.inl (false, .inl (8, true))) => (129363 / 125000)
  | .inr (.inl (false, .inl (9, false))) => (129363 / 125000)
  | .inr (.inl (false, .inl (9, true))) => (129363 / 125000)
  | .inr (.inl (false, .inl (10, false))) => (129363 / 125000)
  | .inr (.inl (false, .inl (10, true))) => (129363 / 125000)
  | .inr (.inl (false, .inl (11, false))) => (129363 / 125000)
  | .inr (.inl (false, .inl (11, true))) => (129363 / 125000)
  | .inr (.inl (false, .inl (12, false))) => (129363 / 125000)
  | .inr (.inl (false, .inr (0, false))) => (-62941775843 / 40000000000)
  | .inr (.inl (false, .inr (0, true))) => (99786018213 / 62500000000)
  | .inr (.inl (false, .inr (1, false))) => (-62941775843 / 40000000000)
  | .inr (.inl (false, .inr (1, true))) => (99786018213 / 62500000000)
  | .inr (.inl (false, .inr (2, false))) => (-62941775843 / 40000000000)
  | .inr (.inl (false, .inr (2, true))) => (99786018213 / 62500000000)
  | .inr (.inl (false, .inr (3, false))) => (-62941775843 / 40000000000)
  | .inr (.inl (false, .inr (3, true))) => (99786018213 / 62500000000)
  | .inr (.inl (false, .inr (4, false))) => (-62941775843 / 40000000000)
  | .inr (.inl (false, .inr (4, true))) => (99786018213 / 62500000000)
  | .inr (.inl (false, .inr (5, false))) => (-62941775843 / 40000000000)
  | .inr (.inl (false, .inr (5, true))) => (99786018213 / 62500000000)
  | .inr (.inl (true, .inl (0, false))) => (15609 / 500000)
  | .inr (.inl (true, .inl (0, true))) => (-210938965909 / 250000000000)
  | .inr (.inl (true, .inl (1, false))) => (-210938965909 / 250000000000)
  | .inr (.inl (true, .inl (1, true))) => (-857217 / 1000000)
  | .inr (.inl (true, .inl (2, false))) => (-256654306169 / 250000000000)
  | .inr (.inl (true, .inl (2, true))) => (-1021092707793 / 1000000000000)
  | .inr (.inl (true, .inl (3, false))) => (-1021092707793 / 1000000000000)
  | .inr (.inl (true, .inl (3, true))) => (-129363 / 125000)
  | .inr (.inl (true, .inl (4, false))) => (-129363 / 125000)
  | .inr (.inl (true, .inl (4, true))) => (-129363 / 125000)
  | .inr (.inl (true, .inl (5, false))) => (-129363 / 125000)
  | .inr (.inl (true, .inl (5, true))) => (-129363 / 125000)
  | .inr (.inl (true, .inl (6, false))) => (-129363 / 125000)
  | .inr (.inl (true, .inl (6, true))) => (-129363 / 125000)
  | .inr (.inl (true, .inl (7, false))) => (-129363 / 125000)
  | .inr (.inl (true, .inl (7, true))) => (-129363 / 125000)
  | .inr (.inl (true, .inl (8, false))) => (-129363 / 125000)
  | .inr (.inl (true, .inl (8, true))) => (-129363 / 125000)
  | .inr (.inl (true, .inl (9, false))) => (-129363 / 125000)
  | .inr (.inl (true, .inl (9, true))) => (-129363 / 125000)
  | .inr (.inl (true, .inl (10, false))) => (-129363 / 125000)
  | .inr (.inl (true, .inl (10, true))) => (-129363 / 125000)
  | .inr (.inl (true, .inl (11, false))) => (-129363 / 125000)
  | .inr (.inl (true, .inl (11, true))) => (-129363 / 125000)
  | .inr (.inl (true, .inl (12, false))) => (-129363 / 125000)
  | .inr (.inl (true, .inr (0, false))) => (-15609 / 500000)
  | .inr (.inl (true, .inr (1, false))) => (-15609 / 500000)
  | .inr (.inl (true, .inr (2, false))) => (-15609 / 500000)
  | .inr (.inl (true, .inr (3, false))) => (-15609 / 500000)
  | .inr (.inl (true, .inr (4, false))) => (-15609 / 500000)
  | .inr (.inl (true, .inr (5, false))) => (-15609 / 500000)
  | _ => 0

def certificate : UpperCertificate Row ℚ where
  multiplier := multipliers
  rowCap i := ((data.linearProblem.rows i).support (multipliers i)).getD 0
  residualBound := (511 / 386504000000000)

def bound : ℚ := (248176154676217855193 / 12627390051900000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : data.verifyTransportUpper certificate bound = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem payoff_pieces : ∀ h, (payout h).verifyPieces firstGrid.cell lastGrid.cell = true := by
  decide +kernel

theorem witness_gap :
    0 ≤ bound - (DufetelleMath.Examples.ArchivedSPXPrimal.September1330.Fixings02Autocall.pairLeft.price DufetelleMath.Examples.ArchivedSPXPrimal.September1330.Fixings02Autocall.contract - DufetelleMath.Examples.ArchivedSPXPrimal.September1330.Fixings02Autocall.pairRight.price DufetelleMath.Examples.ArchivedSPXPrimal.September1330.Fixings02Autocall.contract) ∧ bound - (DufetelleMath.Examples.ArchivedSPXPrimal.September1330.Fixings02Autocall.pairLeft.price DufetelleMath.Examples.ArchivedSPXPrimal.September1330.Fixings02Autocall.contract - DufetelleMath.Examples.ArchivedSPXPrimal.September1330.Fixings02Autocall.pairRight.price DufetelleMath.Examples.ArchivedSPXPrimal.September1330.Fixings02Autocall.contract) ≤ (1 / 100000 : ℚ) := by
  rw [DufetelleMath.Examples.ArchivedSPXPrimal.September1330.Fixings02Autocall.price_gap]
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
  | .inl ((), .inl false) => (1024953 / 1000000)
  | .inl ((), .inr (.inl (⟨4, _⟩, false))) => (133640272669 / 250000000000)
  | .inl ((), .inr (.inl (⟨5, _⟩, true))) => (21382443627 / 200000000000)
  | .inl ((), .inr (.inl (⟨7, _⟩, true))) => (8431836299 / 125000000000)
  | .inl ((), .inr (.inr (.inl ⟨3, _⟩))) => (-160368327203 / 250000000000)
  | .inl ((), .inr (.inr (.inl ⟨4, _⟩))) => (21382443627 / 200000000000)
  | .inl ((), .inr (.inr (.inl ⟨5, _⟩))) => (-29043964747 / 50000000000)
  | .inl ((), .inr (.inr (.inl ⟨6, _⟩))) => (8431836299 / 125000000000)
  | .inl ((), .inr (.inr (.inr ⟨0, _⟩))) => (3302444115181 / 1000000000000)
  | .inl ((), .inr (.inr (.inr ⟨1, _⟩))) => (-5342216207621 / 1000000000000)
  | .inl ((), .inr (.inr (.inr ⟨2, _⟩))) => (829357997133 / 250000000000)
  | .inl ((), .inr (.inr (.inr ⟨3, _⟩))) => (-3558934377 / 1562500000)
  | .inl ((), .inr (.inr (.inr ⟨4, _⟩))) => (3041459379 / 6250000000)
  | .inl ((), .inr (.inr (.inr ⟨7, _⟩))) => (128356151137 / 250000000000)
  | .inr (.inl ((), .inl (1, true))) => (44984548097 / 1000000000000)
  | .inr (.inl ((), .inl (2, false))) => (44984548097 / 1000000000000)
  | .inr (.inl ((), .inl (2, true))) => (18743561707 / 250000000000)
  | .inr (.inl ((), .inl (3, false))) => (18743561707 / 250000000000)
  | .inr (.inl ((), .inl (3, true))) => (14333003163 / 500000000000)
  | .inr (.inl ((), .inl (4, false))) => (14333003163 / 500000000000)
  | .inr (.inl ((), .inl (4, true))) => (51871022991 / 1000000000000)
  | .inr (.inl ((), .inl (5, false))) => (51871022991 / 1000000000000)
  | .inr (.inl ((), .inl (5, true))) => (57672277157 / 1000000000000)
  | .inr (.inl ((), .inl (6, false))) => (57672277157 / 1000000000000)
  | .inr (.inl ((), .inl (6, true))) => (6993660759 / 200000000000)
  | .inr (.inl ((), .inl (7, false))) => (6993660759 / 200000000000)
  | .inr (.inl ((), .inl (7, true))) => (2331220253 / 100000000000)
  | .inr (.inl ((), .inl (8, false))) => (2331220253 / 100000000000)
  | .inr (.inl ((), .inl (8, true))) => (2331220253 / 200000000000)
  | .inr (.inl ((), .inl (9, false))) => (2331220253 / 200000000000)
  | .inr (.inl ((), .inr (0, true))) => (41919427809 / 40000000000)
  | .inr (.inl ((), .inr (1, true))) => (41919427809 / 40000000000)
  | .inr (.inl ((), .inr (2, true))) => (41919427809 / 40000000000)
  | .inr (.inl ((), .inr (3, true))) => (41919427809 / 40000000000)
  | .inr (.inl ((), .inr (4, false))) => (127609210451 / 250000000000)
  | .inr (.inl ((), .inr (4, true))) => (128356151137 / 250000000000)
  | .inr (.inl ((), .inr (5, false))) => (127609210451 / 250000000000)
  | .inr (.inl ((), .inr (5, true))) => (128356151137 / 250000000000)
  | .inr (.inl ((), .inr (6, false))) => (127609210451 / 250000000000)
  | .inr (.inl ((), .inr (6, true))) => (128356151137 / 250000000000)
  | .inr (.inl ((), .inr (7, false))) => (1024953 / 1000000)
  | .inr (.inl ((), .inr (8, false))) => (1024953 / 1000000)
  | .inr (.inl ((), .inr (9, false))) => (1024953 / 1000000)
  | .inr (.inl ((), .inr (10, false))) => (1024953 / 1000000)
  | .inr (.inl ((), .inr (11, false))) => (1024953 / 1000000)
  | .inr (.inl ((), .inr (12, false))) => (1024953 / 1000000)
  | _ => 0

def certificate : UpperCertificate Row ℚ where
  multiplier := multipliers
  rowCap i := ((data.linearProblem.rows i).support (multipliers i)).getD 0
  residualBound := (123197 / 144939000000000000)

def bound : ℚ := (7241658726334254224889 / 7015216695500000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : data.verifyTransportUpper certificate bound = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem payoff_pieces : ∀ h, (payout h).verifyPieces firstGrid.cell lastGrid.cell = true := by
  decide +kernel

theorem witness_gap :
    0 ≤ bound - (DufetelleMath.Examples.ArchivedSPXPrimal.September1330.Fixings02Memory.highLaw.price DufetelleMath.Examples.ArchivedSPXPrimal.September1330.Fixings02Memory.contract) ∧ bound - (DufetelleMath.Examples.ArchivedSPXPrimal.September1330.Fixings02Memory.highLaw.price DufetelleMath.Examples.ArchivedSPXPrimal.September1330.Fixings02Memory.contract) ≤ (1 / 100000 : ℚ) := by
  rw [DufetelleMath.Examples.ArchivedSPXPrimal.September1330.Fixings02Memory.high_price]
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
  | .inl ((), .inl false) => (-1179326457447 / 1000000000000)
  | .inl ((), .inl true) => (138771382979 / 1000000000000)
  | .inl ((), .inr (.inl (⟨5, _⟩, true))) => (469912709501 / 500000000000)
  | .inl ((), .inr (.inl (⟨6, _⟩, false))) => (47418770361 / 50000000000)
  | .inl ((), .inr (.inr (.inl ⟨0, _⟩))) => (-140035692413 / 1000000000000)
  | .inl ((), .inr (.inr (.inl ⟨3, _⟩))) => (-801054036023 / 1000000000000)
  | .inl ((), .inr (.inr (.inl ⟨4, _⟩))) => (944100413111 / 500000000000)
  | .inl ((), .inr (.inr (.inl ⟨5, _⟩))) => (-47418770361 / 50000000000)
  | .inl ((), .inr (.inr (.inr ⟨1, _⟩))) => (-1385190713733 / 500000000000)
  | .inl ((), .inr (.inr (.inr ⟨2, _⟩))) => (389737326499 / 100000000000)
  | .inl ((), .inr (.inr (.inr ⟨3, _⟩))) => (-111017106383 / 62500000000)
  | .inl ((), .inr (.inr (.inr ⟨4, _⟩))) => (1637502319149 / 1000000000000)
  | .inl ((), .inr (.inr (.inr ⟨10, _⟩))) => (138771382979 / 1000000000000)
  | .inr (.inl ((), .inl (0, false))) => (1171137957447 / 1000000000000)
  | .inr (.inl ((), .inl (0, true))) => (86647711799 / 500000000000)
  | .inr (.inl ((), .inl (1, false))) => (86647711799 / 500000000000)
  | .inr (.inl ((), .inl (1, true))) => (19743 / 125000)
  | .inr (.inl ((), .inl (2, false))) => (59229 / 1000000)
  | .inr (.inl ((), .inl (2, true))) => (59229 / 1000000)
  | .inr (.inl ((), .inl (3, false))) => (59229 / 1000000)
  | .inr (.inl ((), .inl (3, true))) => (59229 / 1000000)
  | .inr (.inl ((), .inl (4, false))) => (59229 / 1000000)
  | .inr (.inl ((), .inl (4, true))) => (59229 / 1000000)
  | .inr (.inl ((), .inl (5, false))) => (22683446809 / 1000000000000)
  | .inr (.inl ((), .inl (5, true))) => (2756668883 / 125000000000)
  | .inr (.inl ((), .inl (6, false))) => (2756668883 / 125000000000)
  | .inr (.inl ((), .inl (6, true))) => (945143617 / 50000000000)
  | .inr (.inl ((), .inl (7, false))) => (945143617 / 50000000000)
  | .inr (.inl ((), .inl (7, true))) => (15752393617 / 1000000000000)
  | .inr (.inl ((), .inl (8, false))) => (15752393617 / 1000000000000)
  | .inr (.inl ((), .inl (8, true))) => (6300957447 / 500000000000)
  | .inr (.inl ((), .inl (9, false))) => (6300957447 / 500000000000)
  | .inr (.inl ((), .inl (9, true))) => (945143617 / 100000000000)
  | .inr (.inl ((), .inl (10, false))) => (945143617 / 100000000000)
  | .inr (.inl ((), .inl (10, true))) => (6300957447 / 1000000000000)
  | .inr (.inl ((), .inl (11, false))) => (6300957447 / 1000000000000)
  | .inr (.inl ((), .inl (11, true))) => (3150478723 / 1000000000000)
  | .inr (.inl ((), .inl (12, false))) => (3150478723 / 1000000000000)
  | .inr (.inl ((), .inr (0, false))) => (-1171137957447 / 1000000000000)
  | .inr (.inl ((), .inr (0, true))) => (138771382979 / 1000000000000)
  | .inr (.inl ((), .inr (1, false))) => (-1046379 / 1000000)
  | .inr (.inl ((), .inr (2, false))) => (-1046379 / 1000000)
  | .inr (.inl ((), .inr (3, false))) => (-1046379 / 1000000)
  | .inr (.inl ((), .inr (4, false))) => (-1046379 / 1000000)
  | .inr (.inl ((), .inr (5, false))) => (-1200990957447 / 1000000000000)
  | .inr (.inl ((), .inr (5, true))) => (138771382979 / 1000000000000)
  | .inr (.inl ((), .inr (6, false))) => (-1200990957447 / 1000000000000)
  | .inr (.inl ((), .inr (6, true))) => (138771382979 / 1000000000000)
  | .inr (.inl ((), .inr (7, false))) => (-1179326457447 / 1000000000000)
  | .inr (.inl ((), .inr (7, true))) => (138771382979 / 1000000000000)
  | .inr (.inl ((), .inr (8, false))) => (-1179326457447 / 1000000000000)
  | .inr (.inl ((), .inr (8, true))) => (138771382979 / 1000000000000)
  | .inr (.inl ((), .inr (9, false))) => (-1179326457447 / 1000000000000)
  | .inr (.inl ((), .inr (9, true))) => (138771382979 / 1000000000000)
  | .inr (.inl ((), .inr (10, false))) => (-1179326457447 / 1000000000000)
  | .inr (.inl ((), .inr (10, true))) => (138771382979 / 1000000000000)
  | .inr (.inl ((), .inr (11, false))) => (-1179326457447 / 1000000000000)
  | .inr (.inl ((), .inr (11, true))) => (138771382979 / 1000000000000)
  | .inr (.inl ((), .inr (12, false))) => (-1179326457447 / 1000000000000)
  | .inr (.inl ((), .inr (12, true))) => (138771382979 / 1000000000000)
  | _ => 0

def certificate : UpperCertificate Row ℚ where
  multiplier := multipliers
  rowCap i := ((data.linearProblem.rows i).support (multipliers i)).getD 0
  residualBound := (12967 / 36234750000000000)

def bound : ℚ := (-3953296410207904564877 / 3946059391218750000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : data.verifyTransportUpper certificate bound = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem payoff_pieces : ∀ h, (payout h).verifyPieces firstGrid.cell lastGrid.cell = true := by
  decide +kernel

theorem witness_gap :
    0 ≤ bound - (-DufetelleMath.Examples.ArchivedSPXPrimal.September1330.Fixings02Memory.lowLaw.price DufetelleMath.Examples.ArchivedSPXPrimal.September1330.Fixings02Memory.contract) ∧ bound - (-DufetelleMath.Examples.ArchivedSPXPrimal.September1330.Fixings02Memory.lowLaw.price DufetelleMath.Examples.ArchivedSPXPrimal.September1330.Fixings02Memory.contract) ≤ (1 / 100000 : ℚ) := by
  rw [DufetelleMath.Examples.ArchivedSPXPrimal.September1330.Fixings02Memory.low_price]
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
  | .inl ((), .inl false) => (-12036614259 / 125000000000)
  | .inl ((), .inl true) => (10820108811 / 125000000000)
  | .inl ((), .inr (.inl (⟨1, _⟩, true))) => (18147391711 / 1000000000000)
  | .inl ((), .inr (.inl (⟨4, _⟩, false))) => (111540640321 / 500000000000)
  | .inl ((), .inr (.inl (⟨5, _⟩, true))) => (348564501 / 7812500000)
  | .inl ((), .inr (.inl (⟨12, _⟩, false))) => (42000900679 / 500000000000)
  | .inl ((), .inr (.inr (.inl ⟨0, _⟩))) => (-46727947829 / 500000000000)
  | .inl ((), .inr (.inr (.inl ⟨1, _⟩))) => (18147391711 / 1000000000000)
  | .inl ((), .inr (.inr (.inl ⟨3, _⟩))) => (-267697536771 / 1000000000000)
  | .inl ((), .inr (.inr (.inl ⟨4, _⟩))) => (348564501 / 7812500000)
  | .inl ((), .inr (.inr (.inl ⟨5, _⟩))) => (-1138091795027 / 1000000000000)
  | .inl ((), .inr (.inr (.inr ⟨0, _⟩))) => (534821995559 / 1000000000000)
  | .inl ((), .inr (.inr (.inr ⟨1, _⟩))) => (-67937804577 / 125000000000)
  | .inl ((), .inr (.inr (.inr ⟨2, _⟩))) => (196815548067 / 500000000000)
  | .inl ((), .inr (.inr (.inr ⟨3, _⟩))) => (-237721812971 / 500000000000)
  | .inl ((), .inr (.inr (.inr ⟨4, _⟩))) => (19810151081 / 250000000000)
  | .inl ((), .inr (.inr (.inr ⟨5, _⟩))) => (1136399404219 / 1000000000000)
  | .inl ((), .inr (.inr (.inr ⟨6, _⟩))) => (311334541939 / 1000000000000)
  | .inl ((), .inr (.inr (.inr ⟨10, _⟩))) => (10820108811 / 125000000000)
  | .inr (.inl (false, .inl (0, false))) => (1431807860471 / 1000000000000)
  | .inr (.inl (false, .inl (0, true))) => (1024953 / 1000000)
  | .inr (.inl (false, .inl (1, false))) => (1024953 / 1000000)
  | .inr (.inl (false, .inl (1, true))) => (1024953 / 1000000)
  | .inr (.inl (false, .inl (2, false))) => (558704347227 / 500000000000)
  | .inr (.inl (false, .inl (2, true))) => (44230297537 / 40000000000)
  | .inr (.inl (false, .inl (3, false))) => (44230297537 / 40000000000)
  | .inr (.inl (false, .inl (3, true))) => (269979933483 / 250000000000)
  | .inr (.inl (false, .inl (4, false))) => (269979933483 / 250000000000)
  | .inr (.inl (false, .inl (4, true))) => (1059249570337 / 1000000000000)
  | .inr (.inl (false, .inl (5, false))) => (1104329407453 / 1000000000000)
  | .inr (.inl (false, .inl (5, true))) => (1097755926817 / 1000000000000)
  | .inr (.inl (false, .inl (6, false))) => (1097755926817 / 1000000000000)
  | .inr (.inl (false, .inl (6, true))) => (212977704727 / 200000000000)
  | .inr (.inl (false, .inl (7, false))) => (212977704727 / 200000000000)
  | .inr (.inl (false, .inl (7, true))) => (258005280113 / 250000000000)
  | .inr (.inl (false, .inl (8, false))) => (258005280113 / 250000000000)
  | .inr (.inl (false, .inl (8, true))) => (1024953 / 1000000)
  | .inr (.inl (false, .inl (9, false))) => (1024953 / 1000000)
  | .inr (.inl (false, .inl (9, true))) => (1024953 / 1000000)
  | .inr (.inl (false, .inl (10, false))) => (1024953 / 1000000)
  | .inr (.inl (false, .inl (10, true))) => (1024953 / 1000000)
  | .inr (.inl (false, .inl (11, false))) => (1024953 / 1000000)
  | .inr (.inl (false, .inl (11, true))) => (1024953 / 1000000)
  | .inr (.inl (false, .inl (12, false))) => (1024953 / 1000000)
  | .inr (.inl (false, .inl (12, true))) => (1024953 / 1000000)
  | .inr (.inl (false, .inl (13, false))) => (1024953 / 1000000)
  | .inr (.inl (false, .inr (0, false))) => (-1431807860471 / 1000000000000)
  | .inr (.inl (false, .inr (0, true))) => (723866973079 / 500000000000)
  | .inr (.inl (false, .inr (1, false))) => (-1431807860471 / 1000000000000)
  | .inr (.inl (false, .inr (1, true))) => (723866973079 / 500000000000)
  | .inr (.inl (false, .inr (2, false))) => (-1431807860471 / 1000000000000)
  | .inr (.inl (false, .inr (2, true))) => (723866973079 / 500000000000)
  | .inr (.inl (false, .inr (3, false))) => (-1431807860471 / 1000000000000)
  | .inr (.inl (false, .inr (3, true))) => (723866973079 / 500000000000)
  | .inr (.inl (false, .inr (4, false))) => (-140282827269 / 125000000000)
  | .inr (.inl (false, .inr (4, true))) => (1138091795027 / 1000000000000)
  | .inr (.inl (false, .inr (5, false))) => (-140282827269 / 125000000000)
  | .inr (.inl (false, .inr (5, true))) => (1138091795027 / 1000000000000)
  | .inr (.inl (false, .inr (6, false))) => (-140282827269 / 125000000000)
  | .inr (.inl (false, .inr (6, true))) => (1138091795027 / 1000000000000)
  | .inr (.inl (false, .inr (12, false))) => (-1132904401 / 500000000000)
  | .inr (.inl (false, .inr (12, true))) => (255906913 / 100000000000)
  | .inr (.inl (true, .inl (0, false))) => (11013051759 / 125000000000)
  | .inr (.inl (true, .inl (0, true))) => (-213386965909 / 250000000000)
  | .inr (.inl (true, .inl (1, false))) => (-213386965909 / 250000000000)
  | .inr (.inl (true, .inl (1, true))) => (-867009 / 1000000)
  | .inr (.inl (true, .inl (2, false))) => (-479732347227 / 500000000000)
  | .inr (.inl (true, .inl (2, true))) => (-478393764667 / 500000000000)
  | .inr (.inl (true, .inl (3, false))) => (-478393764667 / 500000000000)
  | .inr (.inl (true, .inl (3, true))) => (-241431 / 250000)
  | .inr (.inl (true, .inl (4, false))) => (-241431 / 250000)
  | .inr (.inl (true, .inl (4, true))) => (-241431 / 250000)
  | .inr (.inl (true, .inl (5, false))) => (-252700959279 / 250000000000)
  | .inr (.inl (true, .inl (5, true))) => (-505598434709 / 500000000000)
  | .inr (.inl (true, .inl (6, false))) => (-504698948689 / 500000000000)
  | .inr (.inl (true, .inl (6, true))) => (-101316203093 / 100000000000)
  | .inr (.inl (true, .inl (7, false))) => (-101316203093 / 100000000000)
  | .inr (.inl (true, .inl (7, true))) => (-507563596221 / 500000000000)
  | .inr (.inl (true, .inl (8, false))) => (-507563596221 / 500000000000)
  | .inr (.inl (true, .inl (8, true))) => (-1017092353953 / 1000000000000)
  | .inr (.inl (true, .inl (9, false))) => (-1017092353953 / 1000000000000)
  | .inr (.inl (true, .inl (9, true))) => (-203811503093 / 200000000000)
  | .inr (.inl (true, .inl (10, false))) => (-203811503093 / 200000000000)
  | .inr (.inl (true, .inl (10, true))) => (-1021022676977 / 1000000000000)
  | .inr (.inl (true, .inl (11, false))) => (-1021022676977 / 1000000000000)
  | .inr (.inl (true, .inl (11, true))) => (-127873479811 / 125000000000)
  | .inr (.inl (true, .inl (12, false))) => (-127873479811 / 125000000000)
  | .inr (.inl (true, .inl (12, true))) => (-1024953 / 1000000)
  | .inr (.inl (true, .inl (13, false))) => (-1024953 / 1000000)
  | .inr (.inl (true, .inr (0, false))) => (-11013051759 / 125000000000)
  | .inr (.inl (true, .inr (0, true))) => (37654251973 / 500000000000)
  | .inr (.inl (true, .inr (1, false))) => (-10713 / 500000)
  | .inr (.inl (true, .inr (2, false))) => (-10713 / 500000)
  | .inr (.inl (true, .inr (3, false))) => (-10713 / 500000)
  | .inr (.inl (true, .inr (4, false))) => (-14744676759 / 125000000000)
  | .inr (.inl (true, .inr (4, true))) => (10820108811 / 125000000000)
  | .inr (.inl (true, .inr (5, false))) => (-14744676759 / 125000000000)
  | .inr (.inl (true, .inr (5, true))) => (10820108811 / 125000000000)
  | .inr (.inl (true, .inr (6, false))) => (-14744676759 / 125000000000)
  | .inr (.inl (true, .inr (6, true))) => (10820108811 / 125000000000)
  | .inr (.inl (true, .inr (7, false))) => (-12036614259 / 125000000000)
  | .inr (.inl (true, .inr (7, true))) => (10820108811 / 125000000000)
  | .inr (.inl (true, .inr (8, false))) => (-12036614259 / 125000000000)
  | .inr (.inl (true, .inr (8, true))) => (10820108811 / 125000000000)
  | .inr (.inl (true, .inr (9, false))) => (-12036614259 / 125000000000)
  | .inr (.inl (true, .inr (9, true))) => (10820108811 / 125000000000)
  | .inr (.inl (true, .inr (10, false))) => (-12036614259 / 125000000000)
  | .inr (.inl (true, .inr (10, true))) => (10820108811 / 125000000000)
  | .inr (.inl (true, .inr (11, false))) => (-12036614259 / 125000000000)
  | .inr (.inl (true, .inr (11, true))) => (10820108811 / 125000000000)
  | _ => 0

def certificate : UpperCertificate Row ℚ where
  multiplier := multipliers
  rowCap i := ((data.linearProblem.rows i).support (multipliers i)).getD 0
  residualBound := (64979 / 58081400000000000)

def bound : ℚ := (132408043497517158493 / 7015216695500000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : data.verifyTransportUpper certificate bound = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem payoff_pieces : ∀ h, (payout h).verifyPieces firstGrid.cell lastGrid.cell = true := by
  decide +kernel

theorem witness_gap :
    0 ≤ bound - (DufetelleMath.Examples.ArchivedSPXPrimal.September1330.Fixings02Memory.pairLeft.price DufetelleMath.Examples.ArchivedSPXPrimal.September1330.Fixings02Memory.contract - DufetelleMath.Examples.ArchivedSPXPrimal.September1330.Fixings02Memory.pairRight.price DufetelleMath.Examples.ArchivedSPXPrimal.September1330.Fixings02Memory.contract) ∧ bound - (DufetelleMath.Examples.ArchivedSPXPrimal.September1330.Fixings02Memory.pairLeft.price DufetelleMath.Examples.ArchivedSPXPrimal.September1330.Fixings02Memory.contract - DufetelleMath.Examples.ArchivedSPXPrimal.September1330.Fixings02Memory.pairRight.price DufetelleMath.Examples.ArchivedSPXPrimal.September1330.Fixings02Memory.contract) ≤ (1 / 100000 : ℚ) := by
  rw [DufetelleMath.Examples.ArchivedSPXPrimal.September1330.Fixings02Memory.price_gap]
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
  | .inl ((), .inl false) => (129363 / 125000)
  | .inl ((), .inr (.inr (.inl ⟨0, _⟩))) => (-200405562607 / 500000000000)
  | .inl ((), .inr (.inr (.inl ⟨5, _⟩))) => (-337180205871 / 500000000000)
  | .inl ((), .inr (.inr (.inr ⟨0, _⟩))) => (7193177725253 / 1000000000000)
  | .inl ((), .inr (.inr (.inr ⟨1, _⟩))) => (-11014553391793 / 1000000000000)
  | .inl ((), .inr (.inr (.inr ⟨2, _⟩))) => (1573507627399 / 500000000000)
  | .inl ((), .inr (.inr (.inr ⟨7, _⟩))) => (337180205871 / 500000000000)
  | .inr (.inl ((), .inl (2, false))) => (97168424491 / 1000000000000)
  | .inr (.inl ((), .inl (2, true))) => (91095397961 / 1000000000000)
  | .inr (.inl ((), .inl (3, false))) => (91095397961 / 1000000000000)
  | .inr (.inl ((), .inl (3, true))) => (37956415817 / 500000000000)
  | .inr (.inl ((), .inl (4, false))) => (37956415817 / 500000000000)
  | .inr (.inl ((), .inl (4, true))) => (60730265307 / 1000000000000)
  | .inr (.inl ((), .inl (5, false))) => (60730265307 / 1000000000000)
  | .inr (.inl ((), .inl (5, true))) => (2277384949 / 50000000000)
  | .inr (.inl ((), .inl (6, false))) => (2277384949 / 50000000000)
  | .inr (.inl ((), .inl (6, true))) => (15182566327 / 500000000000)
  | .inr (.inl ((), .inl (7, false))) => (15182566327 / 500000000000)
  | .inr (.inl ((), .inl (7, true))) => (15182566327 / 1000000000000)
  | .inr (.inl ((), .inl (8, false))) => (15182566327 / 1000000000000)
  | .inr (.inl ((), .inr (0, true))) => (537440320263 / 500000000000)
  | .inr (.inl ((), .inr (1, false))) => (44635743621 / 125000000000)
  | .inr (.inl ((), .inr (1, true))) => (337180205871 / 500000000000)
  | .inr (.inl ((), .inr (2, false))) => (44635743621 / 125000000000)
  | .inr (.inl ((), .inr (2, true))) => (337180205871 / 500000000000)
  | .inr (.inl ((), .inr (3, false))) => (44635743621 / 125000000000)
  | .inr (.inl ((), .inr (3, true))) => (337180205871 / 500000000000)
  | .inr (.inl ((), .inr (4, false))) => (44635743621 / 125000000000)
  | .inr (.inl ((), .inr (4, true))) => (337180205871 / 500000000000)
  | .inr (.inl ((), .inr (5, false))) => (44635743621 / 125000000000)
  | .inr (.inl ((), .inr (5, true))) => (337180205871 / 500000000000)
  | .inr (.inl ((), .inr (6, false))) => (129363 / 125000)
  | .inr (.inl ((), .inr (7, false))) => (129363 / 125000)
  | .inr (.inl ((), .inr (8, false))) => (129363 / 125000)
  | .inr (.inl ((), .inr (9, false))) => (129363 / 125000)
  | .inr (.inl ((), .inr (10, false))) => (129363 / 125000)
  | .inr (.inl ((), .inr (11, false))) => (129363 / 125000)
  | _ => 0

def certificate : UpperCertificate Row ℚ where
  multiplier := multipliers
  rowCap i := ((data.linearProblem.rows i).support (multipliers i)).getD 0
  residualBound := (748619 / 723475000000000000)

def bound : ℚ := (54834774413202160216337 / 52525551081250000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : data.verifyTransportUpper certificate bound = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem payoff_pieces : ∀ h, (payout h).verifyPieces firstGrid.cell lastGrid.cell = true := by
  decide +kernel

theorem witness_gap :
    0 ≤ bound - (DufetelleMath.Examples.ArchivedSPXPrimal.September1330.Fixings03Autocall.highLaw.price DufetelleMath.Examples.ArchivedSPXPrimal.September1330.Fixings03Autocall.contract) ∧ bound - (DufetelleMath.Examples.ArchivedSPXPrimal.September1330.Fixings03Autocall.highLaw.price DufetelleMath.Examples.ArchivedSPXPrimal.September1330.Fixings03Autocall.contract) ≤ (1 / 100000 : ℚ) := by
  rw [DufetelleMath.Examples.ArchivedSPXPrimal.September1330.Fixings03Autocall.high_price]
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
  | .inl ((), .inl false) => (-129363 / 125000)
  | .inl ((), .inr (.inl (⟨5, _⟩, false))) => (900900823033 / 1000000000000)
  | .inl ((), .inr (.inr (.inl ⟨4, _⟩))) => (900900823033 / 1000000000000)
  | .inl ((), .inr (.inr (.inl ⟨5, _⟩))) => (-900900823033 / 1000000000000)
  | .inl ((), .inr (.inr (.inr ⟨1, _⟩))) => (-1286470090909 / 200000000000)
  | .inl ((), .inr (.inr (.inr ⟨2, _⟩))) => (7418907272727 / 1000000000000)
  | .inr (.inl ((), .inl (0, false))) => (263871 / 250000)
  | .inr (.inl ((), .inl (0, true))) => (94620409091 / 500000000000)
  | .inr (.inl ((), .inl (1, false))) => (94620409091 / 500000000000)
  | .inr (.inl ((), .inl (1, true))) => (87957 / 500000)
  | .inr (.inl ((), .inr (0, false))) => (-263871 / 250000)
  | .inr (.inl ((), .inr (1, false))) => (-263871 / 250000)
  | .inr (.inl ((), .inr (2, false))) => (-263871 / 250000)
  | .inr (.inl ((), .inr (3, false))) => (-263871 / 250000)
  | .inr (.inl ((), .inr (4, false))) => (-263871 / 250000)
  | .inr (.inl ((), .inr (5, false))) => (-263871 / 250000)
  | .inr (.inl ((), .inr (6, false))) => (-129363 / 125000)
  | .inr (.inl ((), .inr (7, false))) => (-129363 / 125000)
  | .inr (.inl ((), .inr (8, false))) => (-129363 / 125000)
  | .inr (.inl ((), .inr (9, false))) => (-129363 / 125000)
  | .inr (.inl ((), .inr (10, false))) => (-129363 / 125000)
  | .inr (.inl ((), .inr (11, false))) => (-129363 / 125000)
  | _ => 0

def certificate : UpperCertificate Row ℚ where
  multiplier := multipliers
  rowCap i := ((data.linearProblem.rows i).support (multipliers i)).getD 0
  residualBound := (79813 / 434085000000000000)

def bound : ℚ := (-2434046815469164109107 / 2424256203750000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : data.verifyTransportUpper certificate bound = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem payoff_pieces : ∀ h, (payout h).verifyPieces firstGrid.cell lastGrid.cell = true := by
  decide +kernel

theorem witness_gap :
    0 ≤ bound - (-DufetelleMath.Examples.ArchivedSPXPrimal.September1330.Fixings03Autocall.lowLaw.price DufetelleMath.Examples.ArchivedSPXPrimal.September1330.Fixings03Autocall.contract) ∧ bound - (-DufetelleMath.Examples.ArchivedSPXPrimal.September1330.Fixings03Autocall.lowLaw.price DufetelleMath.Examples.ArchivedSPXPrimal.September1330.Fixings03Autocall.contract) ≤ (1 / 100000 : ℚ) := by
  rw [DufetelleMath.Examples.ArchivedSPXPrimal.September1330.Fixings03Autocall.low_price]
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
  | .inl ((), .inr (.inl (⟨5, _⟩, false))) => (365016823033 / 1000000000000)
  | .inl ((), .inr (.inr (.inl ⟨4, _⟩))) => (365016823033 / 1000000000000)
  | .inl ((), .inr (.inr (.inl ⟨5, _⟩))) => (-1406820823033 / 1000000000000)
  | .inl ((), .inr (.inr (.inr ⟨1, _⟩))) => (-453026890909 / 200000000000)
  | .inl ((), .inr (.inr (.inr ⟨2, _⟩))) => (2209887272727 / 1000000000000)
  | .inl ((), .inr (.inr (.inr ⟨6, _⟩))) => (260451 / 250000)
  | .inr (.inl (false, .inl (0, false))) => (129363 / 125000)
  | .inr (.inl (false, .inl (0, true))) => (129363 / 125000)
  | .inr (.inl (false, .inl (1, false))) => (129363 / 125000)
  | .inr (.inl (false, .inl (1, true))) => (129363 / 125000)
  | .inr (.inl (false, .inl (2, false))) => (7259763 / 6250000)
  | .inr (.inl (false, .inl (2, true))) => (57609 / 50000)
  | .inr (.inl (false, .inl (3, false))) => (57609 / 50000)
  | .inr (.inl (false, .inl (3, true))) => (705453 / 625000)
  | .inr (.inl (false, .inl (4, false))) => (705453 / 625000)
  | .inr (.inl (false, .inl (4, true))) => (1381587 / 1250000)
  | .inr (.inl (false, .inl (5, false))) => (1381587 / 1250000)
  | .inr (.inl (false, .inl (5, true))) => (338067 / 312500)
  | .inr (.inl (false, .inl (6, false))) => (338067 / 312500)
  | .inr (.inl (false, .inl (6, true))) => (1322949 / 1250000)
  | .inr (.inl (false, .inl (7, false))) => (1322949 / 1250000)
  | .inr (.inl (false, .inl (7, true))) => (129363 / 125000)
  | .inr (.inl (false, .inl (8, false))) => (129363 / 125000)
  | .inr (.inl (false, .inl (8, true))) => (129363 / 125000)
  | .inr (.inl (false, .inl (9, false))) => (129363 / 125000)
  | .inr (.inl (false, .inl (9, true))) => (129363 / 125000)
  | .inr (.inl (false, .inl (10, false))) => (129363 / 125000)
  | .inr (.inl (false, .inl (10, true))) => (129363 / 125000)
  | .inr (.inl (false, .inl (11, false))) => (129363 / 125000)
  | .inr (.inl (false, .inl (11, true))) => (129363 / 125000)
  | .inr (.inl (false, .inl (12, false))) => (129363 / 125000)
  | .inr (.inl (false, .inr (0, false))) => (-129363 / 125000)
  | .inr (.inl (false, .inr (0, true))) => (260451 / 250000)
  | .inr (.inl (false, .inr (1, false))) => (-129363 / 125000)
  | .inr (.inl (false, .inr (1, true))) => (260451 / 250000)
  | .inr (.inl (false, .inr (2, false))) => (-129363 / 125000)
  | .inr (.inl (false, .inr (2, true))) => (260451 / 250000)
  | .inr (.inl (false, .inr (3, false))) => (-129363 / 125000)
  | .inr (.inl (false, .inr (3, true))) => (260451 / 250000)
  | .inr (.inl (false, .inr (4, false))) => (-129363 / 125000)
  | .inr (.inl (false, .inr (4, true))) => (260451 / 250000)
  | .inr (.inl (false, .inr (5, false))) => (-129363 / 125000)
  | .inr (.inl (false, .inr (5, true))) => (260451 / 250000)
  | .inr (.inl (true, .inl (0, false))) => (1029 / 50000)
  | .inr (.inl (true, .inl (0, true))) => (-422831590909 / 500000000000)
  | .inr (.inl (true, .inl (1, false))) => (-422831590909 / 500000000000)
  | .inr (.inl (true, .inl (1, true))) => (-85899 / 100000)
  | .inr (.inl (true, .inl (2, false))) => (-12320601 / 12500000)
  | .inr (.inl (true, .inl (2, true))) => (-197030109091 / 200000000000)
  | .inr (.inl (true, .inl (3, false))) => (-197030109091 / 200000000000)
  | .inr (.inl (true, .inl (3, true))) => (-129363 / 125000)
  | .inr (.inl (true, .inl (4, false))) => (-129363 / 125000)
  | .inr (.inl (true, .inl (4, true))) => (-129363 / 125000)
  | .inr (.inl (true, .inl (5, false))) => (-129363 / 125000)
  | .inr (.inl (true, .inl (5, true))) => (-129363 / 125000)
  | .inr (.inl (true, .inl (6, false))) => (-129363 / 125000)
  | .inr (.inl (true, .inl (6, true))) => (-129363 / 125000)
  | .inr (.inl (true, .inl (7, false))) => (-129363 / 125000)
  | .inr (.inl (true, .inl (7, true))) => (-129363 / 125000)
  | .inr (.inl (true, .inl (8, false))) => (-129363 / 125000)
  | .inr (.inl (true, .inl (8, true))) => (-129363 / 125000)
  | .inr (.inl (true, .inl (9, false))) => (-129363 / 125000)
  | .inr (.inl (true, .inl (9, true))) => (-129363 / 125000)
  | .inr (.inl (true, .inl (10, false))) => (-129363 / 125000)
  | .inr (.inl (true, .inl (10, true))) => (-129363 / 125000)
  | .inr (.inl (true, .inl (11, false))) => (-129363 / 125000)
  | .inr (.inl (true, .inl (11, true))) => (-129363 / 125000)
  | .inr (.inl (true, .inl (12, false))) => (-129363 / 125000)
  | .inr (.inl (true, .inr (0, false))) => (-1029 / 50000)
  | .inr (.inl (true, .inr (1, false))) => (-1029 / 50000)
  | .inr (.inl (true, .inr (2, false))) => (-1029 / 50000)
  | .inr (.inl (true, .inr (3, false))) => (-1029 / 50000)
  | .inr (.inl (true, .inr (4, false))) => (-1029 / 50000)
  | .inr (.inl (true, .inr (5, false))) => (-1029 / 50000)
  | _ => 0

def certificate : UpperCertificate Row ℚ where
  multiplier := multipliers
  rowCap i := ((data.linearProblem.rows i).support (multipliers i)).getD 0
  residualBound := (79813 / 434085000000000000)

def bound : ℚ := (1876784930995171417109 / 63030661297500000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : data.verifyTransportUpper certificate bound = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem payoff_pieces : ∀ h, (payout h).verifyPieces firstGrid.cell lastGrid.cell = true := by
  decide +kernel

theorem witness_gap :
    0 ≤ bound - (DufetelleMath.Examples.ArchivedSPXPrimal.September1330.Fixings03Autocall.pairLeft.price DufetelleMath.Examples.ArchivedSPXPrimal.September1330.Fixings03Autocall.contract - DufetelleMath.Examples.ArchivedSPXPrimal.September1330.Fixings03Autocall.pairRight.price DufetelleMath.Examples.ArchivedSPXPrimal.September1330.Fixings03Autocall.contract) ∧ bound - (DufetelleMath.Examples.ArchivedSPXPrimal.September1330.Fixings03Autocall.pairLeft.price DufetelleMath.Examples.ArchivedSPXPrimal.September1330.Fixings03Autocall.contract - DufetelleMath.Examples.ArchivedSPXPrimal.September1330.Fixings03Autocall.pairRight.price DufetelleMath.Examples.ArchivedSPXPrimal.September1330.Fixings03Autocall.contract) ≤ (1 / 100000 : ℚ) := by
  rw [DufetelleMath.Examples.ArchivedSPXPrimal.September1330.Fixings03Autocall.price_gap]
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
  | .inl ((), .inl false) => (1024953 / 1000000)
  | .inl ((), .inr (.inl (⟨2, _⟩, false))) => (108739369903 / 1000000000000)
  | .inl ((), .inr (.inl (⟨4, _⟩, false))) => (19369258963 / 500000000000)
  | .inl ((), .inr (.inl (⟨5, _⟩, true))) => (1549540717 / 200000000000)
  | .inl ((), .inr (.inr (.inl ⟨0, _⟩))) => (-49371479159 / 500000000000)
  | .inl ((), .inr (.inr (.inl ⟨1, _⟩))) => (108739369903 / 1000000000000)
  | .inl ((), .inr (.inr (.inl ⟨2, _⟩))) => (-330967471443 / 500000000000)
  | .inl ((), .inr (.inr (.inl ⟨3, _⟩))) => (-46486221511 / 1000000000000)
  | .inl ((), .inr (.inr (.inl ⟨4, _⟩))) => (1549540717 / 200000000000)
  | .inl ((), .inr (.inr (.inl ⟨5, _⟩))) => (-377451777593 / 1000000000000)
  | .inl ((), .inr (.inr (.inr ⟨0, _⟩))) => (463931823581 / 250000000000)
  | .inl ((), .inr (.inr (.inr ⟨1, _⟩))) => (-781612675171 / 250000000000)
  | .inl ((), .inr (.inr (.inr ⟨2, _⟩))) => (2521090378767 / 1000000000000)
  | .inl ((), .inr (.inr (.inr ⟨3, _⟩))) => (-781353 / 400000)
  | .inl ((), .inr (.inr (.inr ⟨4, _⟩))) => (260451 / 800000)
  | .inl ((), .inr (.inr (.inr ⟨7, _⟩))) => (377451777593 / 1000000000000)
  | .inr (.inl ((), .inl (1, true))) => (6266983257 / 250000000000)
  | .inr (.inl ((), .inl (2, false))) => (6266983257 / 250000000000)
  | .inr (.inl ((), .inl (2, true))) => (10834374857 / 500000000000)
  | .inr (.inl ((), .inl (3, false))) => (10834374857 / 500000000000)
  | .inr (.inl ((), .inl (3, true))) => (3292697857 / 250000000000)
  | .inr (.inl ((), .inl (4, false))) => (3292697857 / 250000000000)
  | .inr (.inl ((), .inl (4, true))) => (44614281 / 1250000000)
  | .inr (.inl ((), .inl (5, false))) => (44614281 / 1250000000)
  | .inr (.inl ((), .inl (5, true))) => (20660791571 / 500000000000)
  | .inr (.inl ((), .inl (6, false))) => (20660791571 / 500000000000)
  | .inr (.inl ((), .inl (6, true))) => (25493874857 / 1000000000000)
  | .inr (.inl ((), .inl (7, false))) => (25493874857 / 1000000000000)
  | .inr (.inl ((), .inl (7, true))) => (16995916571 / 1000000000000)
  | .inr (.inl ((), .inl (8, false))) => (16995916571 / 1000000000000)
  | .inr (.inl ((), .inl (8, true))) => (4248979143 / 500000000000)
  | .inr (.inl ((), .inl (9, false))) => (4248979143 / 500000000000)
  | .inr (.inl ((), .inr (0, true))) => (1068057162207 / 1000000000000)
  | .inr (.inl ((), .inr (1, false))) => (87970918861 / 1000000000000)
  | .inr (.inl ((), .inr (1, true))) => (484692934251 / 500000000000)
  | .inr (.inl ((), .inr (2, false))) => (87970918861 / 1000000000000)
  | .inr (.inl ((), .inr (2, true))) => (484692934251 / 500000000000)
  | .inr (.inl ((), .inr (3, false))) => (38035977157 / 62500000000)
  | .inr (.inl ((), .inr (3, true))) => (416190295519 / 1000000000000)
  | .inr (.inl ((), .inr (4, false))) => (645565918861 / 1000000000000)
  | .inr (.inl ((), .inr (4, true))) => (377451777593 / 1000000000000)
  | .inr (.inl ((), .inr (5, false))) => (645565918861 / 1000000000000)
  | .inr (.inl ((), .inr (5, true))) => (377451777593 / 1000000000000)
  | .inr (.inl ((), .inr (6, false))) => (645565918861 / 1000000000000)
  | .inr (.inl ((), .inr (6, true))) => (377451777593 / 1000000000000)
  | .inr (.inl ((), .inr (7, false))) => (1024953 / 1000000)
  | .inr (.inl ((), .inr (8, false))) => (1024953 / 1000000)
  | .inr (.inl ((), .inr (9, false))) => (1024953 / 1000000)
  | .inr (.inl ((), .inr (10, false))) => (1024953 / 1000000)
  | .inr (.inl ((), .inr (11, false))) => (1024953 / 1000000)
  | .inr (.inl ((), .inr (12, false))) => (1024953 / 1000000)
  | _ => 0

def certificate : UpperCertificate Row ℚ where
  multiplier := multipliers
  rowCap i := ((data.linearProblem.rows i).support (multipliers i)).getD 0
  residualBound := (44791 / 108521250000000000)

def bound : ℚ := (8082594091746086922743 / 7878832662187500000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : data.verifyTransportUpper certificate bound = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem payoff_pieces : ∀ h, (payout h).verifyPieces firstGrid.cell lastGrid.cell = true := by
  decide +kernel

theorem witness_gap :
    0 ≤ bound - (DufetelleMath.Examples.ArchivedSPXPrimal.September1330.Fixings03Memory.highLaw.price DufetelleMath.Examples.ArchivedSPXPrimal.September1330.Fixings03Memory.contract) ∧ bound - (DufetelleMath.Examples.ArchivedSPXPrimal.September1330.Fixings03Memory.highLaw.price DufetelleMath.Examples.ArchivedSPXPrimal.September1330.Fixings03Memory.contract) ≤ (1 / 100000 : ℚ) := by
  rw [DufetelleMath.Examples.ArchivedSPXPrimal.September1330.Fixings03Memory.high_price]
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
  | .inl ((), .inl false) => (-1342097948937 / 1000000000000)
  | .inl ((), .inl true) => (72648102867 / 250000000000)
  | .inl ((), .inr (.inl (⟨5, _⟩, true))) => (178497012973 / 200000000000)
  | .inl ((), .inr (.inr (.inl ⟨0, _⟩))) => (-69057739189 / 500000000000)
  | .inl ((), .inr (.inr (.inl ⟨3, _⟩))) => (-754369586487 / 1000000000000)
  | .inl ((), .inr (.inr (.inl ⟨4, _⟩))) => (178497012973 / 200000000000)
  | .inl ((), .inr (.inr (.inl ⟨5, _⟩))) => (15247693309 / 100000000000)
  | .inl ((), .inr (.inr (.inr ⟨0, _⟩))) => (6615838739 / 1000000000000)
  | .inl ((), .inr (.inr (.inr ⟨1, _⟩))) => (-2775570959051 / 1000000000000)
  | .inl ((), .inr (.inr (.inr ⟨2, _⟩))) => (486703427109 / 125000000000)
  | .inl ((), .inr (.inr (.inr ⟨3, _⟩))) => (-506716232141 / 500000000000)
  | .inl ((), .inr (.inr (.inr ⟨4, _⟩))) => (361420026407 / 500000000000)
  | .inl ((), .inr (.inr (.inr ⟨9, _⟩))) => (15247693309 / 100000000000)
  | .inl ((), .inr (.inr (.inr ⟨10, _⟩))) => (69057739189 / 500000000000)
  | .inr (.inl ((), .inl (0, false))) => (115898622287 / 100000000000)
  | .inr (.inl ((), .inl (0, true))) => (42867792447 / 250000000000)
  | .inr (.inl ((), .inl (1, false))) => (42867792447 / 250000000000)
  | .inr (.inl ((), .inl (1, true))) => (9773 / 62500)
  | .inr (.inl ((), .inl (2, false))) => (29319 / 500000)
  | .inr (.inl ((), .inl (2, true))) => (29319 / 500000)
  | .inr (.inl ((), .inl (3, false))) => (29319 / 500000)
  | .inr (.inl ((), .inl (3, true))) => (29319 / 500000)
  | .inr (.inl ((), .inl (4, false))) => (29319 / 500000)
  | .inr (.inl ((), .inl (4, true))) => (29319 / 500000)
  | .inr (.inl ((), .inl (5, false))) => (43672442773 / 1000000000000)
  | .inr (.inl ((), .inl (5, true))) => (29319 / 500000)
  | .inr (.inl ((), .inl (6, false))) => (29319 / 500000)
  | .inr (.inl ((), .inl (6, true))) => (35821557429 / 1000000000000)
  | .inr (.inl ((), .inl (7, false))) => (35821557429 / 1000000000000)
  | .inr (.inl ((), .inl (7, true))) => (1171166119 / 40000000000)
  | .inr (.inl ((), .inl (8, false))) => (1171166119 / 40000000000)
  | .inr (.inl ((), .inl (8, true))) => (11368374261 / 500000000000)
  | .inr (.inl ((), .inl (9, false))) => (11368374261 / 500000000000)
  | .inr (.inl ((), .inl (9, true))) => (4048586017 / 250000000000)
  | .inr (.inl ((), .inl (10, false))) => (4048586017 / 250000000000)
  | .inr (.inl ((), .inl (10, true))) => (4825969807 / 500000000000)
  | .inr (.inl ((), .inl (11, false))) => (4825969807 / 500000000000)
  | .inr (.inl ((), .inl (11, true))) => (3109535161 / 1000000000000)
  | .inr (.inl ((), .inl (12, false))) => (3109535161 / 1000000000000)
  | .inr (.inl ((), .inr (0, false))) => (-115898622287 / 100000000000)
  | .inr (.inl ((), .inr (0, true))) => (69057739189 / 500000000000)
  | .inr (.inl ((), .inr (1, false))) => (-517969 / 500000)
  | .inr (.inl ((), .inr (2, false))) => (-517969 / 500000)
  | .inr (.inl ((), .inr (3, false))) => (-517969 / 500000)
  | .inr (.inl ((), .inr (4, false))) => (-517969 / 500000)
  | .inr (.inl ((), .inr (5, false))) => (-118883922287 / 100000000000)
  | .inr (.inl ((), .inr (5, true))) => (69057739189 / 500000000000)
  | .inr (.inl ((), .inr (6, false))) => (-118883922287 / 100000000000)
  | .inr (.inl ((), .inr (6, true))) => (69057739189 / 500000000000)
  | .inr (.inl ((), .inr (7, false))) => (-1342097948937 / 1000000000000)
  | .inr (.inl ((), .inr (7, true))) => (72648102867 / 250000000000)
  | .inr (.inl ((), .inr (8, false))) => (-1342097948937 / 1000000000000)
  | .inr (.inl ((), .inr (8, true))) => (72648102867 / 250000000000)
  | .inr (.inl ((), .inr (9, false))) => (-1342097948937 / 1000000000000)
  | .inr (.inl ((), .inr (9, true))) => (72648102867 / 250000000000)
  | .inr (.inl ((), .inr (10, false))) => (-1342097948937 / 1000000000000)
  | .inr (.inl ((), .inr (10, true))) => (72648102867 / 250000000000)
  | .inr (.inl ((), .inr (11, false))) => (-1342097948937 / 1000000000000)
  | .inr (.inl ((), .inr (11, true))) => (72648102867 / 250000000000)
  | .inr (.inl ((), .inr (12, false))) => (-1342097948937 / 1000000000000)
  | .inr (.inl ((), .inr (12, true))) => (72648102867 / 250000000000)
  | _ => 0

def certificate : UpperCertificate Row ℚ where
  multiplier := multipliers
  rowCap i := ((data.linearProblem.rows i).support (multipliers i)).getD 0
  residualBound := (75611 / 108521250000000000)

def bound : ℚ := (-124839146462789566185637 / 126061322595000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : data.verifyTransportUpper certificate bound = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem payoff_pieces : ∀ h, (payout h).verifyPieces firstGrid.cell lastGrid.cell = true := by
  decide +kernel

theorem witness_gap :
    0 ≤ bound - (-DufetelleMath.Examples.ArchivedSPXPrimal.September1330.Fixings03Memory.lowLaw.price DufetelleMath.Examples.ArchivedSPXPrimal.September1330.Fixings03Memory.contract) ∧ bound - (-DufetelleMath.Examples.ArchivedSPXPrimal.September1330.Fixings03Memory.lowLaw.price DufetelleMath.Examples.ArchivedSPXPrimal.September1330.Fixings03Memory.contract) ≤ (1 / 100000 : ℚ) := by
  rw [DufetelleMath.Examples.ArchivedSPXPrimal.September1330.Fixings03Memory.low_price]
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
  | .inl ((), .inl false) => (-1436631 / 10000000)
  | .inl ((), .inl true) => (260451 / 2000000)
  | .inl ((), .inr (.inl (⟨1, _⟩, true))) => (36659305419 / 500000000000)
  | .inl ((), .inr (.inl (⟨4, _⟩, false))) => (265346211457 / 1000000000000)
  | .inl ((), .inr (.inl (⟨5, _⟩, true))) => (296627579877 / 500000000000)
  | .inl ((), .inr (.inl (⟨6, _⟩, false))) => (150738428771 / 500000000000)
  | .inl ((), .inr (.inl (⟨12, _⟩, false))) => (260451 / 2000000)
  | .inl ((), .inr (.inr (.inl ⟨0, _⟩))) => (-101772055419 / 500000000000)
  | .inl ((), .inr (.inr (.inl ⟨1, _⟩))) => (36659305419 / 500000000000)
  | .inl ((), .inr (.inr (.inl ⟨3, _⟩))) => (-628771205209 / 1000000000000)
  | .inl ((), .inr (.inr (.inl ⟨4, _⟩))) => (55920751081 / 62500000000)
  | .inl ((), .inr (.inr (.inl ⟨5, _⟩))) => (-9295438327 / 8000000000)
  | .inl ((), .inr (.inr (.inr ⟨0, _⟩))) => (260451 / 2000000)
  | .inl ((), .inr (.inr (.inr ⟨1, _⟩))) => (-205028430303 / 250000000000)
  | .inl ((), .inr (.inr (.inr ⟨2, _⟩))) => (946217606061 / 1000000000000)
  | .inl ((), .inr (.inr (.inr ⟨3, _⟩))) => (-177580227273 / 500000000000)
  | .inl ((), .inr (.inr (.inr ⟨4, _⟩))) => (59193409091 / 1000000000000)
  | .inl ((), .inr (.inr (.inr ⟨5, _⟩))) => (33148309091 / 200000000000)
  | .inl ((), .inr (.inr (.inr ⟨6, _⟩))) => (860452933333 / 1000000000000)
  | .inl ((), .inr (.inr (.inr ⟨10, _⟩))) => (260451 / 2000000)
  | .inr (.inl (false, .inl (0, false))) => (1022848668833 / 1000000000000)
  | .inr (.inl (false, .inl (0, true))) => (1022848668833 / 1000000000000)
  | .inr (.inl (false, .inl (1, false))) => (1022848668833 / 1000000000000)
  | .inr (.inl (false, .inl (1, true))) => (1022848668833 / 1000000000000)
  | .inr (.inl (false, .inl (2, false))) => (1098139860833 / 1000000000000)
  | .inr (.inl (false, .inl (2, true))) => (545195478861 / 500000000000)
  | .inr (.inl (false, .inl (3, false))) => (545195478861 / 500000000000)
  | .inr (.inl (false, .inl (3, true))) => (133877337493 / 125000000000)
  | .inr (.inl (false, .inl (4, false))) => (133877337493 / 125000000000)
  | .inr (.inl (false, .inl (4, true))) => (527760446861 / 500000000000)
  | .inr (.inl (false, .inl (5, false))) => (546524606861 / 500000000000)
  | .inr (.inl (false, .inl (5, true))) => (272107115087 / 250000000000)
  | .inr (.inl (false, .inl (6, false))) => (272107115087 / 250000000000)
  | .inr (.inl (false, .inl (6, true))) => (1065324693479 / 1000000000000)
  | .inr (.inl (false, .inl (7, false))) => (1065324693479 / 1000000000000)
  | .inr (.inl (false, .inl (7, true))) => (104222092661 / 100000000000)
  | .inr (.inl (false, .inl (8, false))) => (104222092661 / 100000000000)
  | .inr (.inl (false, .inl (8, true))) => (1022848668833 / 1000000000000)
  | .inr (.inl (false, .inl (9, false))) => (1022848668833 / 1000000000000)
  | .inr (.inl (false, .inl (9, true))) => (1022848668833 / 1000000000000)
  | .inr (.inl (false, .inl (10, false))) => (1022848668833 / 1000000000000)
  | .inr (.inl (false, .inl (10, true))) => (1022848668833 / 1000000000000)
  | .inr (.inl (false, .inl (11, false))) => (1022848668833 / 1000000000000)
  | .inr (.inl (false, .inl (11, true))) => (1022848668833 / 1000000000000)
  | .inr (.inl (false, .inl (12, false))) => (1022848668833 / 1000000000000)
  | .inr (.inl (false, .inl (12, true))) => (1022848668833 / 1000000000000)
  | .inr (.inl (false, .inl (13, false))) => (1022848668833 / 1000000000000)
  | .inr (.inl (false, .inr (0, false))) => (-1022848668833 / 1000000000000)
  | .inr (.inl (false, .inr (0, true))) => (256548619697 / 250000000000)
  | .inr (.inl (false, .inr (1, false))) => (-1022848668833 / 1000000000000)
  | .inr (.inl (false, .inr (1, true))) => (256548619697 / 250000000000)
  | .inr (.inl (false, .inr (2, false))) => (-1022848668833 / 1000000000000)
  | .inr (.inl (false, .inr (2, true))) => (256548619697 / 250000000000)
  | .inr (.inl (false, .inr (3, false))) => (-1022848668833 / 1000000000000)
  | .inr (.inl (false, .inr (3, true))) => (256548619697 / 250000000000)
  | .inr (.inl (false, .inr (4, false))) => (-156320046777 / 250000000000)
  | .inr (.inl (false, .inr (4, true))) => (63062276733 / 100000000000)
  | .inr (.inl (false, .inr (5, false))) => (-858128268833 / 1000000000000)
  | .inr (.inl (false, .inr (5, true))) => (860452933333 / 1000000000000)
  | .inr (.inl (false, .inr (6, false))) => (-858128268833 / 1000000000000)
  | .inr (.inl (false, .inr (6, true))) => (860452933333 / 1000000000000)
  | .inr (.inl (false, .inr (7, false))) => (2104331167 / 1000000000000)
  | .inr (.inl (false, .inr (8, false))) => (2104331167 / 1000000000000)
  | .inr (.inl (false, .inr (9, false))) => (2104331167 / 1000000000000)
  | .inr (.inl (false, .inr (10, false))) => (2104331167 / 1000000000000)
  | .inr (.inl (false, .inr (11, false))) => (2104331167 / 1000000000000)
  | .inr (.inl (false, .inr (12, false))) => (2104331167 / 1000000000000)
  | .inr (.inl (true, .inl (0, false))) => (127433431167 / 1000000000000)
  | .inr (.inl (true, .inl (0, true))) => (-853153850651 / 1000000000000)
  | .inr (.inl (true, .inl (1, false))) => (-853153850651 / 1000000000000)
  | .inr (.inl (true, .inl (1, true))) => (-866480668833 / 1000000000000)
  | .inr (.inl (true, .inl (2, false))) => (-941771860833 / 1000000000000)
  | .inr (.inl (true, .inl (2, true))) => (-117863437897 / 125000000000)
  | .inr (.inl (true, .inl (3, false))) => (-117863437897 / 125000000000)
  | .inr (.inl (true, .inl (3, true))) => (-964210668833 / 1000000000000)
  | .inr (.inl (true, .inl (4, false))) => (-964210668833 / 1000000000000)
  | .inr (.inl (true, .inl (4, true))) => (-964210668833 / 1000000000000)
  | .inr (.inl (true, .inl (5, false))) => (-1001738988833 / 1000000000000)
  | .inr (.inl (true, .inl (5, true))) => (-200198537403 / 200000000000)
  | .inr (.inl (true, .inl (6, false))) => (-1002325368833 / 1000000000000)
  | .inr (.inl (true, .inl (6, true))) => (-1005257268833 / 1000000000000)
  | .inr (.inl (true, .inl (7, false))) => (-1005257268833 / 1000000000000)
  | .inr (.inl (true, .inl (7, true))) => (-1008189168833 / 1000000000000)
  | .inr (.inl (true, .inl (8, false))) => (-1008189168833 / 1000000000000)
  | .inr (.inl (true, .inl (8, true))) => (-1011121068833 / 1000000000000)
  | .inr (.inl (true, .inl (9, false))) => (-1011121068833 / 1000000000000)
  | .inr (.inl (true, .inl (9, true))) => (-1014052968833 / 1000000000000)
  | .inr (.inl (true, .inl (10, false))) => (-1014052968833 / 1000000000000)
  | .inr (.inl (true, .inl (10, true))) => (-1016984868833 / 1000000000000)
  | .inr (.inl (true, .inl (11, false))) => (-1016984868833 / 1000000000000)
  | .inr (.inl (true, .inl (11, true))) => (-1019916768833 / 1000000000000)
  | .inr (.inl (true, .inl (12, false))) => (-1019916768833 / 1000000000000)
  | .inr (.inl (true, .inl (12, true))) => (-1022848668833 / 1000000000000)
  | .inr (.inl (true, .inl (13, false))) => (-1022848668833 / 1000000000000)
  | .inr (.inl (true, .inr (0, false))) => (-127433431167 / 1000000000000)
  | .inr (.inl (true, .inr (0, true))) => (260451 / 2000000)
  | .inr (.inl (true, .inr (1, false))) => (-13089331167 / 1000000000000)
  | .inr (.inl (true, .inr (2, false))) => (-13089331167 / 1000000000000)
  | .inr (.inl (true, .inr (3, false))) => (-13089331167 / 1000000000000)
  | .inr (.inl (true, .inr (4, false))) => (-157286431167 / 1000000000000)
  | .inr (.inl (true, .inr (4, true))) => (260451 / 2000000)
  | .inr (.inl (true, .inr (5, false))) => (-157286431167 / 1000000000000)
  | .inr (.inl (true, .inr (5, true))) => (260451 / 2000000)
  | .inr (.inl (true, .inr (6, false))) => (-157286431167 / 1000000000000)
  | .inr (.inl (true, .inr (6, true))) => (260451 / 2000000)
  | .inr (.inl (true, .inr (7, false))) => (-145767431167 / 1000000000000)
  | .inr (.inl (true, .inr (7, true))) => (260451 / 2000000)
  | .inr (.inl (true, .inr (8, false))) => (-145767431167 / 1000000000000)
  | .inr (.inl (true, .inr (8, true))) => (260451 / 2000000)
  | .inr (.inl (true, .inr (9, false))) => (-145767431167 / 1000000000000)
  | .inr (.inl (true, .inr (9, true))) => (260451 / 2000000)
  | .inr (.inl (true, .inr (10, false))) => (-145767431167 / 1000000000000)
  | .inr (.inl (true, .inr (10, true))) => (260451 / 2000000)
  | .inr (.inl (true, .inr (11, false))) => (-145767431167 / 1000000000000)
  | .inr (.inl (true, .inr (11, true))) => (260451 / 2000000)
  | _ => 0

def certificate : UpperCertificate Row ℚ where
  multiplier := multipliers
  rowCap i := ((data.linearProblem.rows i).support (multipliers i)).getD 0
  residualBound := (480959 / 434085000000000000)

def bound : ℚ := (291868664147887516377 / 10505110216250000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : data.verifyTransportUpper certificate bound = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem payoff_pieces : ∀ h, (payout h).verifyPieces firstGrid.cell lastGrid.cell = true := by
  decide +kernel

theorem witness_gap :
    0 ≤ bound - (DufetelleMath.Examples.ArchivedSPXPrimal.September1330.Fixings03Memory.pairLeft.price DufetelleMath.Examples.ArchivedSPXPrimal.September1330.Fixings03Memory.contract - DufetelleMath.Examples.ArchivedSPXPrimal.September1330.Fixings03Memory.pairRight.price DufetelleMath.Examples.ArchivedSPXPrimal.September1330.Fixings03Memory.contract) ∧ bound - (DufetelleMath.Examples.ArchivedSPXPrimal.September1330.Fixings03Memory.pairLeft.price DufetelleMath.Examples.ArchivedSPXPrimal.September1330.Fixings03Memory.contract - DufetelleMath.Examples.ArchivedSPXPrimal.September1330.Fixings03Memory.pairRight.price DufetelleMath.Examples.ArchivedSPXPrimal.September1330.Fixings03Memory.contract) ≤ (1 / 100000 : ℚ) := by
  rw [DufetelleMath.Examples.ArchivedSPXPrimal.September1330.Fixings03Memory.price_gap]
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
  | .inl ((), .inl false) => (257621 / 250000)
  | .inl ((), .inr (.inl (⟨6, _⟩, true))) => (72177175033 / 200000000000)
  | .inl ((), .inr (.inr (.inl ⟨5, _⟩))) => (-1764158920619 / 1000000000000)
  | .inl ((), .inr (.inr (.inl ⟨6, _⟩))) => (72177175033 / 200000000000)
  | .inl ((), .inr (.inr (.inr ⟨0, _⟩))) => (1304451 / 100000)
  | .inl ((), .inr (.inr (.inr ⟨1, _⟩))) => (-4911455659091 / 250000000000)
  | .inl ((), .inr (.inr (.inr ⟨2, _⟩))) => (2806546090909 / 500000000000)
  | .inl ((), .inr (.inr (.inr ⟨6, _⟩))) => (280654609091 / 200000000000)
  | .inr (.inl ((), .inl (0, false))) => (367489022727 / 1000000000000)
  | .inr (.inl ((), .inl (2, false))) => (172033322727 / 1000000000000)
  | .inr (.inl ((), .inl (2, true))) => (39822528409 / 250000000000)
  | .inr (.inl ((), .inl (3, false))) => (39822528409 / 250000000000)
  | .inr (.inl ((), .inl (3, true))) => (127432090909 / 1000000000000)
  | .inr (.inl ((), .inl (4, false))) => (127432090909 / 1000000000000)
  | .inr (.inl ((), .inl (4, true))) => (47787034091 / 500000000000)
  | .inr (.inl ((), .inl (5, false))) => (47787034091 / 500000000000)
  | .inr (.inl ((), .inl (5, true))) => (12743209091 / 200000000000)
  | .inr (.inl ((), .inl (6, false))) => (12743209091 / 200000000000)
  | .inr (.inl ((), .inl (6, true))) => (31858022727 / 1000000000000)
  | .inr (.inl ((), .inl (7, false))) => (31858022727 / 1000000000000)
  | .inr (.inl ((), .inr (0, false))) => (-367489022727 / 1000000000000)
  | .inr (.inl ((), .inr (0, true))) => (280654609091 / 200000000000)
  | .inr (.inl ((), .inr (1, false))) => (-367489022727 / 1000000000000)
  | .inr (.inl ((), .inr (1, true))) => (280654609091 / 200000000000)
  | .inr (.inl ((), .inr (2, false))) => (-367489022727 / 1000000000000)
  | .inr (.inl ((), .inr (2, true))) => (280654609091 / 200000000000)
  | .inr (.inl ((), .inr (3, false))) => (-367489022727 / 1000000000000)
  | .inr (.inl ((), .inr (3, true))) => (280654609091 / 200000000000)
  | .inr (.inl ((), .inr (4, false))) => (-367489022727 / 1000000000000)
  | .inr (.inl ((), .inr (4, true))) => (280654609091 / 200000000000)
  | .inr (.inl ((), .inr (5, false))) => (-367489022727 / 1000000000000)
  | .inr (.inl ((), .inr (5, true))) => (280654609091 / 200000000000)
  | .inr (.inl ((), .inr (6, false))) => (257621 / 250000)
  | .inr (.inl ((), .inr (7, false))) => (257621 / 250000)
  | .inr (.inl ((), .inr (8, false))) => (257621 / 250000)
  | .inr (.inl ((), .inr (9, false))) => (257621 / 250000)
  | .inr (.inl ((), .inr (10, false))) => (257621 / 250000)
  | .inr (.inl ((), .inr (11, false))) => (257621 / 250000)
  | _ => 0

def certificate : UpperCertificate Row ℚ where
  multiplier := multipliers
  rowCap i := ((data.linearProblem.rows i).support (multipliers i)).getD 0
  residualBound := (1 / 1000000000000)

def bound : ℚ := (10940109431764817131231 / 10509744298500000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : data.verifyTransportUpper certificate bound = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem payoff_pieces : ∀ h, (payout h).verifyPieces firstGrid.cell lastGrid.cell = true := by
  decide +kernel

theorem witness_gap :
    0 ≤ bound - (DufetelleMath.Examples.ArchivedSPXPrimal.September1330.Fixings12Autocall.highLaw.price DufetelleMath.Examples.ArchivedSPXPrimal.September1330.Fixings12Autocall.contract) ∧ bound - (DufetelleMath.Examples.ArchivedSPXPrimal.September1330.Fixings12Autocall.highLaw.price DufetelleMath.Examples.ArchivedSPXPrimal.September1330.Fixings12Autocall.contract) ≤ (1 / 100000 : ℚ) := by
  rw [DufetelleMath.Examples.ArchivedSPXPrimal.September1330.Fixings12Autocall.high_price]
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
  | .inl ((), .inl false) => (-257621 / 250000)
  | .inl ((), .inr (.inl (⟨5, _⟩, false))) => (312963395509 / 200000000000)
  | .inl ((), .inr (.inr (.inl ⟨4, _⟩))) => (312963395509 / 200000000000)
  | .inl ((), .inr (.inr (.inl ⟨5, _⟩))) => (-312963395509 / 200000000000)
  | .inl ((), .inr (.inr (.inr ⟨1, _⟩))) => (-1610799340909 / 250000000000)
  | .inl ((), .inr (.inr (.inr ⟨2, _⟩))) => (3715708909091 / 500000000000)
  | .inr (.inl ((), .inl (0, false))) => (533061 / 500000)
  | .inr (.inl ((), .inl (0, true))) => (47787034091 / 250000000000)
  | .inr (.inl ((), .inl (1, false))) => (47787034091 / 250000000000)
  | .inr (.inl ((), .inl (1, true))) => (177687 / 1000000)
  | .inr (.inl ((), .inr (0, false))) => (-533061 / 500000)
  | .inr (.inl ((), .inr (1, false))) => (-533061 / 500000)
  | .inr (.inl ((), .inr (2, false))) => (-533061 / 500000)
  | .inr (.inl ((), .inr (3, false))) => (-533061 / 500000)
  | .inr (.inl ((), .inr (4, false))) => (-533061 / 500000)
  | .inr (.inl ((), .inr (5, false))) => (-533061 / 500000)
  | .inr (.inl ((), .inr (6, false))) => (-257621 / 250000)
  | .inr (.inl ((), .inr (7, false))) => (-257621 / 250000)
  | .inr (.inl ((), .inr (8, false))) => (-257621 / 250000)
  | .inr (.inl ((), .inr (9, false))) => (-257621 / 250000)
  | .inr (.inl ((), .inr (10, false))) => (-257621 / 250000)
  | .inr (.inl ((), .inr (11, false))) => (-257621 / 250000)
  | _ => 0

def certificate : UpperCertificate Row ℚ where
  multiplier := multipliers
  rowCap i := ((data.linearProblem.rows i).support (multipliers i)).getD 0
  residualBound := (6289 / 18117375000000000)

def bound : ℚ := (-10667965139092807211377 / 10509744298500000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : data.verifyTransportUpper certificate bound = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem payoff_pieces : ∀ h, (payout h).verifyPieces firstGrid.cell lastGrid.cell = true := by
  decide +kernel

theorem witness_gap :
    0 ≤ bound - (-DufetelleMath.Examples.ArchivedSPXPrimal.September1330.Fixings12Autocall.lowLaw.price DufetelleMath.Examples.ArchivedSPXPrimal.September1330.Fixings12Autocall.contract) ∧ bound - (-DufetelleMath.Examples.ArchivedSPXPrimal.September1330.Fixings12Autocall.lowLaw.price DufetelleMath.Examples.ArchivedSPXPrimal.September1330.Fixings12Autocall.contract) ≤ (1 / 100000 : ℚ) := by
  rw [DufetelleMath.Examples.ArchivedSPXPrimal.September1330.Fixings12Autocall.low_price]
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
  | .inl ((), .inr (.inr (.inl ⟨5, _⟩))) => (-1724195437903 / 1000000000000)
  | .inl ((), .inr (.inr (.inr ⟨5, _⟩))) => (59357974587 / 40000000000)
  | .inl ((), .inr (.inr (.inr ⟨6, _⟩))) => (60061518307 / 250000000000)
  | .inr (.inl (false, .inl (0, false))) => (846071994123 / 500000000000)
  | .inr (.inl (false, .inl (0, true))) => (1040509151337 / 1000000000000)
  | .inr (.inl (false, .inl (1, false))) => (1040509151337 / 1000000000000)
  | .inr (.inl (false, .inl (1, true))) => (257621 / 250000)
  | .inr (.inl (false, .inl (2, false))) => (1208171 / 1000000)
  | .inr (.inl (false, .inl (2, true))) => (596256737433 / 500000000000)
  | .inr (.inl (false, .inl (3, false))) => (596256737433 / 500000000000)
  | .inr (.inl (false, .inl (3, true))) => (72085603877 / 62500000000)
  | .inr (.inl (false, .inl (4, false))) => (72085603877 / 62500000000)
  | .inr (.inl (false, .inl (4, true))) => (1114225849197 / 1000000000000)
  | .inr (.inl (false, .inl (5, false))) => (1114225849197 / 1000000000000)
  | .inr (.inl (false, .inl (5, true))) => (1075082036363 / 1000000000000)
  | .inr (.inl (false, .inl (6, false))) => (1075082036363 / 1000000000000)
  | .inr (.inl (false, .inl (6, true))) => (129492277941 / 125000000000)
  | .inr (.inl (false, .inl (7, false))) => (129492277941 / 125000000000)
  | .inr (.inl (false, .inl (7, true))) => (257621 / 250000)
  | .inr (.inl (false, .inl (8, false))) => (257621 / 250000)
  | .inr (.inl (false, .inl (8, true))) => (257621 / 250000)
  | .inr (.inl (false, .inl (9, false))) => (257621 / 250000)
  | .inr (.inl (false, .inl (9, true))) => (257621 / 250000)
  | .inr (.inl (false, .inl (10, false))) => (257621 / 250000)
  | .inr (.inl (false, .inl (10, true))) => (257621 / 250000)
  | .inr (.inl (false, .inl (11, false))) => (257621 / 250000)
  | .inr (.inl (false, .inl (11, true))) => (257621 / 250000)
  | .inr (.inl (false, .inl (12, false))) => (257621 / 250000)
  | .inr (.inl (false, .inr (0, false))) => (-846071994123 / 500000000000)
  | .inr (.inl (false, .inr (0, true))) => (1724195437903 / 1000000000000)
  | .inr (.inl (false, .inr (1, false))) => (-846071994123 / 500000000000)
  | .inr (.inl (false, .inr (1, true))) => (1724195437903 / 1000000000000)
  | .inr (.inl (false, .inr (2, false))) => (-846071994123 / 500000000000)
  | .inr (.inl (false, .inr (2, true))) => (1724195437903 / 1000000000000)
  | .inr (.inl (false, .inr (3, false))) => (-846071994123 / 500000000000)
  | .inr (.inl (false, .inr (3, true))) => (1724195437903 / 1000000000000)
  | .inr (.inl (false, .inr (4, false))) => (-846071994123 / 500000000000)
  | .inr (.inl (false, .inr (4, true))) => (1724195437903 / 1000000000000)
  | .inr (.inl (false, .inr (5, false))) => (-846071994123 / 500000000000)
  | .inr (.inl (false, .inr (5, true))) => (1724195437903 / 1000000000000)
  | .inr (.inl (true, .inl (0, false))) => (17819 / 500000)
  | .inr (.inl (true, .inl (0, true))) => (-209833965909 / 250000000000)
  | .inr (.inl (true, .inl (1, false))) => (-209833965909 / 250000000000)
  | .inr (.inl (true, .inl (1, true))) => (-852797 / 1000000)
  | .inr (.inl (true, .inl (2, false))) => (-257621 / 250000)
  | .inr (.inl (true, .inl (2, true))) => (-257621 / 250000)
  | .inr (.inl (true, .inl (3, false))) => (-257621 / 250000)
  | .inr (.inl (true, .inl (3, true))) => (-257621 / 250000)
  | .inr (.inl (true, .inl (4, false))) => (-257621 / 250000)
  | .inr (.inl (true, .inl (4, true))) => (-257621 / 250000)
  | .inr (.inl (true, .inl (5, false))) => (-257621 / 250000)
  | .inr (.inl (true, .inl (5, true))) => (-257621 / 250000)
  | .inr (.inl (true, .inl (6, false))) => (-257621 / 250000)
  | .inr (.inl (true, .inl (6, true))) => (-257621 / 250000)
  | .inr (.inl (true, .inl (7, false))) => (-257621 / 250000)
  | .inr (.inl (true, .inl (7, true))) => (-257621 / 250000)
  | .inr (.inl (true, .inl (8, false))) => (-257621 / 250000)
  | .inr (.inl (true, .inl (8, true))) => (-257621 / 250000)
  | .inr (.inl (true, .inl (9, false))) => (-257621 / 250000)
  | .inr (.inl (true, .inl (9, true))) => (-257621 / 250000)
  | .inr (.inl (true, .inl (10, false))) => (-257621 / 250000)
  | .inr (.inl (true, .inl (10, true))) => (-257621 / 250000)
  | .inr (.inl (true, .inl (11, false))) => (-257621 / 250000)
  | .inr (.inl (true, .inl (11, true))) => (-257621 / 250000)
  | .inr (.inl (true, .inl (12, false))) => (-257621 / 250000)
  | .inr (.inl (true, .inr (0, false))) => (-17819 / 500000)
  | .inr (.inl (true, .inr (1, false))) => (-17819 / 500000)
  | .inr (.inl (true, .inr (2, false))) => (-17819 / 500000)
  | .inr (.inl (true, .inr (3, false))) => (-17819 / 500000)
  | .inr (.inl (true, .inr (4, false))) => (-17819 / 500000)
  | .inr (.inl (true, .inr (5, false))) => (-17819 / 500000)
  | _ => 0

def certificate : UpperCertificate Row ℚ where
  multiplier := multipliers
  rowCap i := ((data.linearProblem.rows i).support (multipliers i)).getD 0
  residualBound := (30887 / 108767250000000000)

def bound : ℚ := (24744488490134512999 / 2627436074625000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : data.verifyTransportUpper certificate bound = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem payoff_pieces : ∀ h, (payout h).verifyPieces firstGrid.cell lastGrid.cell = true := by
  decide +kernel

theorem witness_gap :
    0 ≤ bound - (DufetelleMath.Examples.ArchivedSPXPrimal.September1330.Fixings12Autocall.pairLeft.price DufetelleMath.Examples.ArchivedSPXPrimal.September1330.Fixings12Autocall.contract - DufetelleMath.Examples.ArchivedSPXPrimal.September1330.Fixings12Autocall.pairRight.price DufetelleMath.Examples.ArchivedSPXPrimal.September1330.Fixings12Autocall.contract) ∧ bound - (DufetelleMath.Examples.ArchivedSPXPrimal.September1330.Fixings12Autocall.pairLeft.price DufetelleMath.Examples.ArchivedSPXPrimal.September1330.Fixings12Autocall.contract - DufetelleMath.Examples.ArchivedSPXPrimal.September1330.Fixings12Autocall.pairRight.price DufetelleMath.Examples.ArchivedSPXPrimal.September1330.Fixings12Autocall.contract) ≤ (1 / 100000 : ℚ) := by
  rw [DufetelleMath.Examples.ArchivedSPXPrimal.September1330.Fixings12Autocall.price_gap]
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
  | .inl ((), .inl false) => (2041151 / 2000000)
  | .inl ((), .inr (.inl (⟨4, _⟩, false))) => (28068866403 / 50000000000)
  | .inl ((), .inr (.inl (⟨5, _⟩, true))) => (28068866403 / 250000000000)
  | .inl ((), .inr (.inl (⟨7, _⟩, true))) => (146488646959 / 500000000000)
  | .inl ((), .inr (.inr (.inl ⟨3, _⟩))) => (-84206599209 / 125000000000)
  | .inl ((), .inr (.inr (.inl ⟨4, _⟩))) => (28068866403 / 250000000000)
  | .inl ((), .inr (.inr (.inl ⟨5, _⟩))) => (-1277765106567 / 1000000000000)
  | .inl ((), .inr (.inr (.inl ⟨6, _⟩))) => (146488646959 / 500000000000)
  | .inl ((), .inr (.inr (.inr ⟨0, _⟩))) => (144939 / 20000)
  | .inl ((), .inr (.inr (.inr ⟨1, _⟩))) => (-10743310377079 / 1000000000000)
  | .inl ((), .inr (.inr (.inr ⟨2, _⟩))) => (478685709843 / 100000000000)
  | .inl ((), .inr (.inr (.inr ⟨3, _⟩))) => (-266278586959 / 125000000000)
  | .inl ((), .inr (.inr (.inr ⟨4, _⟩))) => (103222211959 / 250000000000)
  | .inl ((), .inr (.inr (.inr ⟨6, _⟩))) => (984787812649 / 1000000000000)
  | .inr (.inl ((), .inl (0, false))) => (494006186071 / 1000000000000)
  | .inr (.inl ((), .inl (1, true))) => (9111490483 / 100000000000)
  | .inr (.inl ((), .inl (2, false))) => (9111490483 / 100000000000)
  | .inr (.inl ((), .inl (2, true))) => (37964543679 / 250000000000)
  | .inr (.inl ((), .inl (3, false))) => (82171985953 / 1000000000000)
  | .inr (.inl ((), .inl (3, true))) => (59814688763 / 1000000000000)
  | .inr (.inl ((), .inl (4, false))) => (59814688763 / 1000000000000)
  | .inr (.inl ((), .inl (4, true))) => (14623877841 / 200000000000)
  | .inr (.inl ((), .inl (5, false))) => (14623877841 / 200000000000)
  | .inr (.inl ((), .inl (5, true))) => (19111391079 / 250000000000)
  | .inr (.inl ((), .inl (6, false))) => (19111391079 / 250000000000)
  | .inr (.inl ((), .inl (6, true))) => (44714594381 / 1000000000000)
  | .inr (.inl ((), .inl (7, false))) => (44714594381 / 1000000000000)
  | .inr (.inl ((), .inl (7, true))) => (22357297191 / 1000000000000)
  | .inr (.inl ((), .inl (8, false))) => (22357297191 / 1000000000000)
  | .inr (.inl ((), .inr (0, false))) => (-494006186071 / 1000000000000)
  | .inr (.inl ((), .inr (0, true))) => (386541285177 / 250000000000)
  | .inr (.inl ((), .inr (1, false))) => (-494006186071 / 1000000000000)
  | .inr (.inl ((), .inr (1, true))) => (386541285177 / 250000000000)
  | .inr (.inl ((), .inr (2, false))) => (-494006186071 / 1000000000000)
  | .inr (.inl ((), .inr (2, true))) => (386541285177 / 250000000000)
  | .inr (.inl ((), .inr (3, false))) => (-494006186071 / 1000000000000)
  | .inr (.inl ((), .inr (3, true))) => (386541285177 / 250000000000)
  | .inr (.inl ((), .inr (4, false))) => (40411626419 / 1000000000000)
  | .inr (.inl ((), .inr (4, true))) => (984787812649 / 1000000000000)
  | .inr (.inl ((), .inr (5, false))) => (40411626419 / 1000000000000)
  | .inr (.inl ((), .inr (5, true))) => (984787812649 / 1000000000000)
  | .inr (.inl ((), .inr (6, false))) => (40411626419 / 1000000000000)
  | .inr (.inl ((), .inr (6, true))) => (984787812649 / 1000000000000)
  | .inr (.inl ((), .inr (7, false))) => (2041151 / 2000000)
  | .inr (.inl ((), .inr (8, false))) => (2041151 / 2000000)
  | .inr (.inl ((), .inr (9, false))) => (2041151 / 2000000)
  | .inr (.inl ((), .inr (10, false))) => (2041151 / 2000000)
  | .inr (.inl ((), .inr (11, false))) => (2041151 / 2000000)
  | .inr (.inl ((), .inr (12, false))) => (2041151 / 2000000)
  | _ => 0

def certificate : UpperCertificate Row ℚ where
  multiplier := multipliers
  rowCap i := ((data.linearProblem.rows i).support (multipliers i)).getD 0
  residualBound := (45607 / 72511500000000000)

def bound : ℚ := (1193967181313895545827 / 1167749366500000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : data.verifyTransportUpper certificate bound = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem payoff_pieces : ∀ h, (payout h).verifyPieces firstGrid.cell lastGrid.cell = true := by
  decide +kernel

theorem witness_gap :
    0 ≤ bound - (DufetelleMath.Examples.ArchivedSPXPrimal.September1330.Fixings12Memory.highLaw.price DufetelleMath.Examples.ArchivedSPXPrimal.September1330.Fixings12Memory.contract) ∧ bound - (DufetelleMath.Examples.ArchivedSPXPrimal.September1330.Fixings12Memory.highLaw.price DufetelleMath.Examples.ArchivedSPXPrimal.September1330.Fixings12Memory.contract) ≤ (1 / 100000 : ℚ) := by
  rw [DufetelleMath.Examples.ArchivedSPXPrimal.September1330.Fixings12Memory.high_price]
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
  | .inl ((), .inl false) => (-1167501143447 / 1000000000000)
  | .inl ((), .inl true) => (132076297787 / 1000000000000)
  | .inl ((), .inr (.inl (⟨5, _⟩, true))) => (908978106639 / 1000000000000)
  | .inl ((), .inr (.inl (⟨6, _⟩, false))) => (284467770109 / 250000000000)
  | .inl ((), .inr (.inr (.inl ⟨0, _⟩))) => (-132076297787 / 1000000000000)
  | .inl ((), .inr (.inr (.inl ⟨3, _⟩))) => (-776901808851 / 1000000000000)
  | .inl ((), .inr (.inr (.inl ⟨4, _⟩))) => (81873967483 / 40000000000)
  | .inl ((), .inr (.inr (.inl ⟨5, _⟩))) => (-284467770109 / 250000000000)
  | .inl ((), .inr (.inr (.inr ⟨0, _⟩))) => (104889668001 / 1000000000000)
  | .inl ((), .inr (.inr (.inr ⟨1, _⟩))) => (-182912505121 / 62500000000)
  | .inl ((), .inr (.inr (.inr ⟨2, _⟩))) => (985501791567 / 250000000000)
  | .inl ((), .inr (.inr (.inr ⟨3, _⟩))) => (-1816444213277 / 1000000000000)
  | .inl ((), .inr (.inr (.inr ⟨4, _⟩))) => (168436791549 / 100000000000)
  | .inl ((), .inr (.inr (.inr ⟨10, _⟩))) => (132076297787 / 1000000000000)
  | .inr (.inl ((), .inl (0, false))) => (1163690143447 / 1000000000000)
  | .inr (.inl ((), .inl (0, true))) => (171775461557 / 1000000000000)
  | .inr (.inl ((), .inl (1, false))) => (171775461557 / 1000000000000)
  | .inr (.inl ((), .inl (1, true))) => (19743 / 125000)
  | .inr (.inl ((), .inl (2, false))) => (59229 / 1000000)
  | .inr (.inl ((), .inl (2, true))) => (59229 / 1000000)
  | .inr (.inl ((), .inl (3, false))) => (59229 / 1000000)
  | .inr (.inl ((), .inl (3, true))) => (59229 / 1000000)
  | .inr (.inl ((), .inl (4, false))) => (59229 / 1000000)
  | .inr (.inl ((), .inl (4, true))) => (59229 / 1000000)
  | .inr (.inl ((), .inl (5, false))) => (21589074139 / 1000000000000)
  | .inr (.inl ((), .inl (5, true))) => (4197875527 / 200000000000)
  | .inr (.inl ((), .inl (6, false))) => (4197875527 / 200000000000)
  | .inr (.inl ((), .inl (6, true))) => (4497723779 / 250000000000)
  | .inr (.inl ((), .inl (7, false))) => (4497723779 / 250000000000)
  | .inr (.inl ((), .inl (7, true))) => (14992412597 / 1000000000000)
  | .inr (.inl ((), .inl (8, false))) => (14992412597 / 1000000000000)
  | .inr (.inl ((), .inl (8, true))) => (11993930077 / 1000000000000)
  | .inr (.inl ((), .inl (9, false))) => (11993930077 / 1000000000000)
  | .inr (.inl ((), .inl (9, true))) => (4497723779 / 500000000000)
  | .inr (.inl ((), .inl (10, false))) => (4497723779 / 500000000000)
  | .inr (.inl ((), .inl (10, true))) => (5996965039 / 1000000000000)
  | .inr (.inl ((), .inl (11, false))) => (5996965039 / 1000000000000)
  | .inr (.inl ((), .inl (11, true))) => (2998482519 / 1000000000000)
  | .inr (.inl ((), .inl (12, false))) => (2998482519 / 1000000000000)
  | .inr (.inl ((), .inr (0, false))) => (-1163690143447 / 1000000000000)
  | .inr (.inl ((), .inr (0, true))) => (132076297787 / 1000000000000)
  | .inr (.inl ((), .inr (1, false))) => (-1046379 / 1000000)
  | .inr (.inl ((), .inr (2, false))) => (-1046379 / 1000000)
  | .inr (.inl ((), .inr (3, false))) => (-1046379 / 1000000)
  | .inr (.inl ((), .inr (4, false))) => (-1046379 / 1000000)
  | .inr (.inl ((), .inr (5, false))) => (-1193415643447 / 1000000000000)
  | .inr (.inl ((), .inr (5, true))) => (132076297787 / 1000000000000)
  | .inr (.inl ((), .inr (6, false))) => (-1193415643447 / 1000000000000)
  | .inr (.inl ((), .inr (6, true))) => (132076297787 / 1000000000000)
  | .inr (.inl ((), .inr (7, false))) => (-1167501143447 / 1000000000000)
  | .inr (.inl ((), .inr (7, true))) => (132076297787 / 1000000000000)
  | .inr (.inl ((), .inr (8, false))) => (-1167501143447 / 1000000000000)
  | .inr (.inl ((), .inr (8, true))) => (132076297787 / 1000000000000)
  | .inr (.inl ((), .inr (9, false))) => (-1167501143447 / 1000000000000)
  | .inr (.inl ((), .inr (9, true))) => (132076297787 / 1000000000000)
  | .inr (.inl ((), .inr (10, false))) => (-1167501143447 / 1000000000000)
  | .inr (.inl ((), .inr (10, true))) => (132076297787 / 1000000000000)
  | .inr (.inl ((), .inr (11, false))) => (-1167501143447 / 1000000000000)
  | .inr (.inl ((), .inr (11, true))) => (132076297787 / 1000000000000)
  | .inr (.inl ((), .inr (12, false))) => (-1167501143447 / 1000000000000)
  | .inr (.inl ((), .inr (12, true))) => (132076297787 / 1000000000000)
  | _ => 0

def certificate : UpperCertificate Row ℚ where
  multiplier := multipliers
  rowCap i := ((data.linearProblem.rows i).support (multipliers i)).getD 0
  residualBound := (1 / 1000000000000)

def bound : ℚ := (-2620616726605280056811 / 2627436074625000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : data.verifyTransportUpper certificate bound = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem payoff_pieces : ∀ h, (payout h).verifyPieces firstGrid.cell lastGrid.cell = true := by
  decide +kernel

theorem witness_gap :
    0 ≤ bound - (-DufetelleMath.Examples.ArchivedSPXPrimal.September1330.Fixings12Memory.lowLaw.price DufetelleMath.Examples.ArchivedSPXPrimal.September1330.Fixings12Memory.contract) ∧ bound - (-DufetelleMath.Examples.ArchivedSPXPrimal.September1330.Fixings12Memory.lowLaw.price DufetelleMath.Examples.ArchivedSPXPrimal.September1330.Fixings12Memory.contract) ≤ (1 / 100000 : ℚ) := by
  rw [DufetelleMath.Examples.ArchivedSPXPrimal.September1330.Fixings12Memory.low_price]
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
  | .inl ((), .inl false) => (-95821346529 / 1000000000000)
  | .inl ((), .inl true) => (86136962899 / 1000000000000)
  | .inl ((), .inr (.inl (⟨4, _⟩, false))) => (242041879853 / 500000000000)
  | .inl ((), .inr (.inl (⟨5, _⟩, true))) => (96816751941 / 1000000000000)
  | .inl ((), .inr (.inl (⟨12, _⟩, false))) => (86136962899 / 1000000000000)
  | .inl ((), .inr (.inr (.inl ⟨0, _⟩))) => (-74539851209 / 1000000000000)
  | .inl ((), .inr (.inr (.inl ⟨3, _⟩))) => (-580900511647 / 1000000000000)
  | .inl ((), .inr (.inr (.inl ⟨4, _⟩))) => (96816751941 / 1000000000000)
  | .inl ((), .inr (.inr (.inl ⟨5, _⟩))) => (-11047071327 / 10000000000)
  | .inl ((), .inr (.inr (.inr ⟨0, _⟩))) => (32666933153 / 500000000000)
  | .inl ((), .inr (.inr (.inr ⟨1, _⟩))) => (173215539693 / 1000000000000)
  | .inl ((), .inr (.inr (.inr ⟨2, _⟩))) => (81242233563 / 200000000000)
  | .inl ((), .inr (.inr (.inr ⟨3, _⟩))) => (-157525844521 / 200000000000)
  | .inl ((), .inr (.inr (.inr ⟨4, _⟩))) => (350746129853 / 500000000000)
  | .inl ((), .inr (.inr (.inr ⟨5, _⟩))) => (4753896837 / 5000000000)
  | .inl ((), .inr (.inr (.inr ⟨6, _⟩))) => (153927765301 / 1000000000000)
  | .inl ((), .inr (.inr (.inr ⟨10, _⟩))) => (86136962899 / 1000000000000)
  | .inr (.inl (false, .inl (0, false))) => (1637555649817 / 1000000000000)
  | .inr (.inl (false, .inl (0, true))) => (205908500739 / 200000000000)
  | .inr (.inl (false, .inl (1, false))) => (205908500739 / 200000000000)
  | .inr (.inl (false, .inl (1, true))) => (102027205541 / 100000000000)
  | .inr (.inl (false, .inl (2, false))) => (1118903455293 / 1000000000000)
  | .inr (.inl (false, .inl (2, true))) => (275923333029 / 250000000000)
  | .inr (.inl (false, .inl (3, false))) => (275923333029 / 250000000000)
  | .inr (.inl (false, .inl (3, true))) => (213878295277 / 200000000000)
  | .inr (.inl (false, .inl (4, false))) => (213878295277 / 200000000000)
  | .inr (.inl (false, .inl (4, true))) => (524663824573 / 500000000000)
  | .inr (.inl (false, .inl (5, false))) => (1094476777819 / 1000000000000)
  | .inr (.inl (false, .inl (5, true))) => (1086871716231 / 1000000000000)
  | .inr (.inl (false, .inl (6, false))) => (1086871716231 / 1000000000000)
  | .inr (.inl (false, .inl (6, true))) => (32776450259 / 31250000000)
  | .inr (.inl (false, .inl (7, false))) => (32776450259 / 31250000000)
  | .inr (.inl (false, .inl (7, true))) => (12797082803 / 12500000000)
  | .inr (.inl (false, .inl (8, false))) => (12797082803 / 12500000000)
  | .inr (.inl (false, .inl (8, true))) => (102027205541 / 100000000000)
  | .inr (.inl (false, .inl (9, false))) => (102027205541 / 100000000000)
  | .inr (.inl (false, .inl (9, true))) => (102027205541 / 100000000000)
  | .inr (.inl (false, .inl (10, false))) => (102027205541 / 100000000000)
  | .inr (.inl (false, .inl (10, true))) => (102027205541 / 100000000000)
  | .inr (.inl (false, .inl (11, false))) => (102027205541 / 100000000000)
  | .inr (.inl (false, .inl (11, true))) => (102027205541 / 100000000000)
  | .inr (.inl (false, .inl (12, false))) => (102027205541 / 100000000000)
  | .inr (.inl (false, .inl (12, true))) => (102027205541 / 100000000000)
  | .inr (.inl (false, .inl (13, false))) => (102027205541 / 100000000000)
  | .inr (.inl (false, .inr (0, false))) => (-1637555649817 / 1000000000000)
  | .inr (.inl (false, .inr (0, true))) => (334985571061 / 200000000000)
  | .inr (.inl (false, .inr (1, false))) => (-1637555649817 / 1000000000000)
  | .inr (.inl (false, .inr (1, true))) => (334985571061 / 200000000000)
  | .inr (.inl (false, .inr (2, false))) => (-1637555649817 / 1000000000000)
  | .inr (.inl (false, .inr (2, true))) => (334985571061 / 200000000000)
  | .inr (.inl (false, .inr (3, false))) => (-1637555649817 / 1000000000000)
  | .inr (.inl (false, .inr (3, true))) => (334985571061 / 200000000000)
  | .inr (.inl (false, .inr (4, false))) => (-540393561179 / 500000000000)
  | .inr (.inl (false, .inr (4, true))) => (11047071327 / 10000000000)
  | .inr (.inl (false, .inr (5, false))) => (-540393561179 / 500000000000)
  | .inr (.inl (false, .inr (5, true))) => (11047071327 / 10000000000)
  | .inr (.inl (false, .inr (6, false))) => (-540393561179 / 500000000000)
  | .inr (.inl (false, .inr (6, true))) => (11047071327 / 10000000000)
  | .inr (.inl (false, .inr (7, false))) => (30344459 / 100000000000)
  | .inr (.inl (false, .inr (8, false))) => (30344459 / 100000000000)
  | .inr (.inl (false, .inr (9, false))) => (30344459 / 100000000000)
  | .inr (.inl (false, .inr (10, false))) => (30344459 / 100000000000)
  | .inr (.inl (false, .inr (11, false))) => (30344459 / 100000000000)
  | .inr (.inl (false, .inr (12, false))) => (30344459 / 100000000000)
  | .inr (.inl (true, .inl (0, false))) => (92313791119 / 1000000000000)
  | .inr (.inl (true, .inl (0, true))) => (-424328959377 / 500000000000)
  | .inr (.inl (true, .inl (1, false))) => (-424328959377 / 500000000000)
  | .inr (.inl (true, .inl (1, true))) => (-86232805541 / 100000000000)
  | .inr (.inl (true, .inl (2, false))) => (-960959455293 / 1000000000000)
  | .inr (.inl (true, .inl (2, true))) => (-96104305541 / 100000000000)
  | .inr (.inl (true, .inl (3, false))) => (-96104305541 / 100000000000)
  | .inr (.inl (true, .inl (3, true))) => (-96104305541 / 100000000000)
  | .inr (.inl (true, .inl (4, false))) => (-96104305541 / 100000000000)
  | .inr (.inl (true, .inl (4, true))) => (-96104305541 / 100000000000)
  | .inr (.inl (true, .inl (5, false))) => (-1006192184083 / 1000000000000)
  | .inr (.inl (true, .inl (5, true))) => (-50329164581 / 50000000000)
  | .inr (.inl (true, .inl (6, false))) => (-125450384913 / 125000000000)
  | .inr (.inl (true, .inl (6, true))) => (-126067353663 / 125000000000)
  | .inr (.inl (true, .inl (7, false))) => (-126067353663 / 125000000000)
  | .inr (.inl (true, .inl (7, true))) => (-252623591747 / 250000000000)
  | .inr (.inl (true, .inl (8, false))) => (-252623591747 / 250000000000)
  | .inr (.inl (true, .inl (8, true))) => (-1012449904673 / 1000000000000)
  | .inr (.inl (true, .inl (9, false))) => (-1012449904673 / 1000000000000)
  | .inr (.inl (true, .inl (9, true))) => (-1014405442357 / 1000000000000)
  | .inr (.inl (true, .inl (10, false))) => (-1014405442357 / 1000000000000)
  | .inr (.inl (true, .inl (10, true))) => (-1016360980041 / 1000000000000)
  | .inr (.inl (true, .inl (11, false))) => (-1016360980041 / 1000000000000)
  | .inr (.inl (true, .inl (11, true))) => (-509158258863 / 500000000000)
  | .inr (.inl (true, .inl (12, false))) => (-509158258863 / 500000000000)
  | .inr (.inl (true, .inl (12, true))) => (-102027205541 / 100000000000)
  | .inr (.inl (true, .inl (13, false))) => (-102027205541 / 100000000000)
  | .inr (.inl (true, .inr (0, false))) => (-92313791119 / 1000000000000)
  | .inr (.inl (true, .inr (0, true))) => (74539851209 / 1000000000000)
  | .inr (.inl (true, .inr (1, false))) => (-2610694459 / 100000000000)
  | .inr (.inl (true, .inr (2, false))) => (-2610694459 / 100000000000)
  | .inr (.inl (true, .inr (3, false))) => (-2610694459 / 100000000000)
  | .inr (.inl (true, .inr (4, false))) => (-122039291119 / 1000000000000)
  | .inr (.inl (true, .inr (4, true))) => (86136962899 / 1000000000000)
  | .inr (.inl (true, .inr (5, false))) => (-122039291119 / 1000000000000)
  | .inr (.inl (true, .inr (5, true))) => (86136962899 / 1000000000000)
  | .inr (.inl (true, .inr (6, false))) => (-122039291119 / 1000000000000)
  | .inr (.inl (true, .inr (6, true))) => (86136962899 / 1000000000000)
  | .inr (.inl (true, .inr (7, false))) => (-96124791119 / 1000000000000)
  | .inr (.inl (true, .inr (7, true))) => (86136962899 / 1000000000000)
  | .inr (.inl (true, .inr (8, false))) => (-96124791119 / 1000000000000)
  | .inr (.inl (true, .inr (8, true))) => (86136962899 / 1000000000000)
  | .inr (.inl (true, .inr (9, false))) => (-96124791119 / 1000000000000)
  | .inr (.inl (true, .inr (9, true))) => (86136962899 / 1000000000000)
  | .inr (.inl (true, .inr (10, false))) => (-96124791119 / 1000000000000)
  | .inr (.inl (true, .inr (10, true))) => (86136962899 / 1000000000000)
  | .inr (.inl (true, .inr (11, false))) => (-96124791119 / 1000000000000)
  | .inr (.inl (true, .inr (11, true))) => (86136962899 / 1000000000000)
  | _ => 0

def certificate : UpperCertificate Row ℚ where
  multiplier := multipliers
  rowCap i := ((data.linearProblem.rows i).support (multipliers i)).getD 0
  residualBound := (707 / 603912500000000)

def bound : ℚ := (10532576320641945763 / 1050974429850000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : data.verifyTransportUpper certificate bound = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem payoff_pieces : ∀ h, (payout h).verifyPieces firstGrid.cell lastGrid.cell = true := by
  decide +kernel

theorem witness_gap :
    0 ≤ bound - (DufetelleMath.Examples.ArchivedSPXPrimal.September1330.Fixings12Memory.pairLeft.price DufetelleMath.Examples.ArchivedSPXPrimal.September1330.Fixings12Memory.contract - DufetelleMath.Examples.ArchivedSPXPrimal.September1330.Fixings12Memory.pairRight.price DufetelleMath.Examples.ArchivedSPXPrimal.September1330.Fixings12Memory.contract) ∧ bound - (DufetelleMath.Examples.ArchivedSPXPrimal.September1330.Fixings12Memory.pairLeft.price DufetelleMath.Examples.ArchivedSPXPrimal.September1330.Fixings12Memory.contract - DufetelleMath.Examples.ArchivedSPXPrimal.September1330.Fixings12Memory.pairRight.price DufetelleMath.Examples.ArchivedSPXPrimal.September1330.Fixings12Memory.contract) ≤ (1 / 100000 : ℚ) := by
  rw [DufetelleMath.Examples.ArchivedSPXPrimal.September1330.Fixings12Memory.price_gap]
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
  | .inl ((), .inl false) => (257621 / 250000)
  | .inl ((), .inr (.inr (.inl ⟨5, _⟩))) => (-1028344909091 / 1000000000000)
  | .inl ((), .inr (.inr (.inr ⟨0, _⟩))) => (1283067 / 125000)
  | .inl ((), .inr (.inr (.inr ⟨1, _⟩))) => (-15810033272727 / 1000000000000)
  | .inl ((), .inr (.inr (.inr ⟨2, _⟩))) => (1129288090909 / 250000000000)
  | .inl ((), .inr (.inr (.inr ⟨6, _⟩))) => (211342909091 / 500000000000)
  | .inl ((), .inr (.inr (.inr ⟨7, _⟩))) => (605659090909 / 1000000000000)
  | .inr (.inl ((), .inl (2, false))) => (138657604379 / 1000000000000)
  | .inr (.inl ((), .inl (2, true))) => (8087295731 / 62500000000)
  | .inr (.inl ((), .inl (3, false))) => (8087295731 / 62500000000)
  | .inr (.inl ((), .inl (3, true))) => (26561137497 / 250000000000)
  | .inr (.inl ((), .inl (4, false))) => (26561137497 / 250000000000)
  | .inr (.inl ((), .inl (4, true))) => (83092368281 / 1000000000000)
  | .inr (.inl ((), .inl (5, false))) => (83092368281 / 1000000000000)
  | .inr (.inl ((), .inl (5, true))) => (59940186573 / 1000000000000)
  | .inr (.inl ((), .inl (6, false))) => (59940186573 / 1000000000000)
  | .inr (.inl ((), .inl (6, true))) => (7357600973 / 200000000000)
  | .inr (.inl ((), .inl (7, false))) => (7357600973 / 200000000000)
  | .inr (.inl ((), .inl (7, true))) => (6817911579 / 500000000000)
  | .inr (.inl ((), .inl (8, false))) => (6817911579 / 500000000000)
  | .inr (.inl ((), .inr (0, true))) => (1028344909091 / 1000000000000)
  | .inr (.inl ((), .inr (1, true))) => (1028344909091 / 1000000000000)
  | .inr (.inl ((), .inr (2, true))) => (1028344909091 / 1000000000000)
  | .inr (.inl ((), .inr (3, true))) => (1028344909091 / 1000000000000)
  | .inr (.inl ((), .inr (4, true))) => (1028344909091 / 1000000000000)
  | .inr (.inl ((), .inr (5, true))) => (1028344909091 / 1000000000000)
  | .inr (.inl ((), .inr (6, false))) => (257621 / 250000)
  | .inr (.inl ((), .inr (7, false))) => (257621 / 250000)
  | .inr (.inl ((), .inr (8, false))) => (257621 / 250000)
  | .inr (.inl ((), .inr (9, false))) => (257621 / 250000)
  | .inr (.inl ((), .inr (10, false))) => (257621 / 250000)
  | .inr (.inl ((), .inr (11, false))) => (257621 / 250000)
  | _ => 0

def certificate : UpperCertificate Row ℚ where
  multiplier := multipliers
  rowCap i := ((data.linearProblem.rows i).support (multipliers i)).getD 0
  residualBound := (165199 / 434085000000000000)

def bound : ℚ := (5432238657297869919641 / 5246025746250000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : data.verifyTransportUpper certificate bound = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem payoff_pieces : ∀ h, (payout h).verifyPieces firstGrid.cell lastGrid.cell = true := by
  decide +kernel

theorem witness_gap :
    0 ≤ bound - (DufetelleMath.Examples.ArchivedSPXPrimal.September1330.Fixings13Autocall.highLaw.price DufetelleMath.Examples.ArchivedSPXPrimal.September1330.Fixings13Autocall.contract) ∧ bound - (DufetelleMath.Examples.ArchivedSPXPrimal.September1330.Fixings13Autocall.highLaw.price DufetelleMath.Examples.ArchivedSPXPrimal.September1330.Fixings13Autocall.contract) ≤ (1 / 100000 : ℚ) := by
  rw [DufetelleMath.Examples.ArchivedSPXPrimal.September1330.Fixings13Autocall.high_price]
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
  | .inl ((), .inl false) => (-257621 / 250000)
  | .inl ((), .inr (.inl (⟨5, _⟩, false))) => (548858303477 / 500000000000)
  | .inl ((), .inr (.inr (.inl ⟨4, _⟩))) => (548858303477 / 500000000000)
  | .inl ((), .inr (.inr (.inl ⟨5, _⟩))) => (-548858303477 / 500000000000)
  | .inl ((), .inr (.inr (.inr ⟨1, _⟩))) => (-1286470090909 / 200000000000)
  | .inl ((), .inr (.inr (.inr ⟨2, _⟩))) => (7418907272727 / 1000000000000)
  | .inr (.inl ((), .inl (0, false))) => (263871 / 250000)
  | .inr (.inl ((), .inl (0, true))) => (94620409091 / 500000000000)
  | .inr (.inl ((), .inl (1, false))) => (94620409091 / 500000000000)
  | .inr (.inl ((), .inl (1, true))) => (87957 / 500000)
  | .inr (.inl ((), .inr (0, false))) => (-263871 / 250000)
  | .inr (.inl ((), .inr (1, false))) => (-263871 / 250000)
  | .inr (.inl ((), .inr (2, false))) => (-263871 / 250000)
  | .inr (.inl ((), .inr (3, false))) => (-263871 / 250000)
  | .inr (.inl ((), .inr (4, false))) => (-263871 / 250000)
  | .inr (.inl ((), .inr (5, false))) => (-263871 / 250000)
  | .inr (.inl ((), .inr (6, false))) => (-257621 / 250000)
  | .inr (.inl ((), .inr (7, false))) => (-257621 / 250000)
  | .inr (.inl ((), .inr (8, false))) => (-257621 / 250000)
  | .inr (.inl ((), .inr (9, false))) => (-257621 / 250000)
  | .inr (.inl ((), .inr (10, false))) => (-257621 / 250000)
  | .inr (.inl ((), .inr (11, false))) => (-257621 / 250000)
  | _ => 0

def certificate : UpperCertificate Row ℚ where
  multiplier := multipliers
  rowCap i := ((data.linearProblem.rows i).support (multipliers i)).getD 0
  residualBound := (79813 / 434085000000000000)

def bound : ℚ := (-5250019712057256953783 / 5246025746250000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : data.verifyTransportUpper certificate bound = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem payoff_pieces : ∀ h, (payout h).verifyPieces firstGrid.cell lastGrid.cell = true := by
  decide +kernel

theorem witness_gap :
    0 ≤ bound - (-DufetelleMath.Examples.ArchivedSPXPrimal.September1330.Fixings13Autocall.lowLaw.price DufetelleMath.Examples.ArchivedSPXPrimal.September1330.Fixings13Autocall.contract) ∧ bound - (-DufetelleMath.Examples.ArchivedSPXPrimal.September1330.Fixings13Autocall.lowLaw.price DufetelleMath.Examples.ArchivedSPXPrimal.September1330.Fixings13Autocall.contract) ≤ (1 / 100000 : ℚ) := by
  rw [DufetelleMath.Examples.ArchivedSPXPrimal.September1330.Fixings13Autocall.low_price]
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
  | .inl ((), .inr (.inl (⟨5, _⟩, false))) => (339883324751 / 500000000000)
  | .inl ((), .inr (.inr (.inl ⟨4, _⟩))) => (339883324751 / 500000000000)
  | .inl ((), .inr (.inr (.inl ⟨5, _⟩))) => (-2080677331321 / 1000000000000)
  | .inl ((), .inr (.inr (.inr ⟨0, _⟩))) => (414353863637 / 1000000000000)
  | .inl ((), .inr (.inr (.inr ⟨1, _⟩))) => (-414353863637 / 500000000000)
  | .inl ((), .inr (.inr (.inr ⟨2, _⟩))) => (414353863637 / 1000000000000)
  | .inl ((), .inr (.inr (.inr ⟨6, _⟩))) => (700455340909 / 500000000000)
  | .inr (.inl (false, .inl (0, false))) => (348576534091 / 250000000000)
  | .inr (.inl (false, .inl (0, true))) => (257621 / 250000)
  | .inr (.inl (false, .inl (1, false))) => (257621 / 250000)
  | .inr (.inl (false, .inl (1, true))) => (257621 / 250000)
  | .inr (.inl (false, .inl (2, false))) => (300200184091 / 250000000000)
  | .inr (.inl (false, .inl (2, true))) => (594092340909 / 500000000000)
  | .inr (.inl (false, .inl (3, false))) => (594092340909 / 500000000000)
  | .inr (.inl (false, .inl (3, true))) => (231328909091 / 200000000000)
  | .inr (.inl (false, .inl (4, false))) => (231328909091 / 200000000000)
  | .inr (.inl (false, .inl (4, true))) => (1125104409091 / 1000000000000)
  | .inr (.inl (false, .inl (5, false))) => (1125104409091 / 1000000000000)
  | .inr (.inl (false, .inl (5, true))) => (1093564272727 / 1000000000000)
  | .inr (.inl (false, .inl (6, false))) => (1093564272727 / 1000000000000)
  | .inr (.inl (false, .inl (6, true))) => (265506034091 / 250000000000)
  | .inr (.inl (false, .inl (7, false))) => (265506034091 / 250000000000)
  | .inr (.inl (false, .inl (7, true))) => (257621 / 250000)
  | .inr (.inl (false, .inl (8, false))) => (257621 / 250000)
  | .inr (.inl (false, .inl (8, true))) => (257621 / 250000)
  | .inr (.inl (false, .inl (9, false))) => (257621 / 250000)
  | .inr (.inl (false, .inl (9, true))) => (257621 / 250000)
  | .inr (.inl (false, .inl (10, false))) => (257621 / 250000)
  | .inr (.inl (false, .inl (10, true))) => (257621 / 250000)
  | .inr (.inl (false, .inl (11, false))) => (257621 / 250000)
  | .inr (.inl (false, .inl (11, true))) => (257621 / 250000)
  | .inr (.inl (false, .inl (12, false))) => (257621 / 250000)
  | .inr (.inl (false, .inr (0, false))) => (-348576534091 / 250000000000)
  | .inr (.inl (false, .inr (0, true))) => (700455340909 / 500000000000)
  | .inr (.inl (false, .inr (1, false))) => (-348576534091 / 250000000000)
  | .inr (.inl (false, .inr (1, true))) => (700455340909 / 500000000000)
  | .inr (.inl (false, .inr (2, false))) => (-348576534091 / 250000000000)
  | .inr (.inl (false, .inr (2, true))) => (700455340909 / 500000000000)
  | .inr (.inl (false, .inr (3, false))) => (-348576534091 / 250000000000)
  | .inr (.inl (false, .inr (3, true))) => (700455340909 / 500000000000)
  | .inr (.inl (false, .inr (4, false))) => (-348576534091 / 250000000000)
  | .inr (.inl (false, .inr (4, true))) => (700455340909 / 500000000000)
  | .inr (.inl (false, .inr (5, false))) => (-348576534091 / 250000000000)
  | .inr (.inl (false, .inr (5, true))) => (700455340909 / 500000000000)
  | .inr (.inl (true, .inl (0, false))) => (1 / 40)
  | .inr (.inl (true, .inl (0, true))) => (-420621590909 / 500000000000)
  | .inr (.inl (true, .inl (1, false))) => (-420621590909 / 500000000000)
  | .inr (.inl (true, .inl (1, true))) => (-85457 / 100000)
  | .inr (.inl (true, .inl (2, false))) => (-256221684091 / 250000000000)
  | .inr (.inl (true, .inl (2, true))) => (-1021155227273 / 1000000000000)
  | .inr (.inl (true, .inl (3, false))) => (-1021155227273 / 1000000000000)
  | .inr (.inl (true, .inl (3, true))) => (-257621 / 250000)
  | .inr (.inl (true, .inl (4, false))) => (-257621 / 250000)
  | .inr (.inl (true, .inl (4, true))) => (-257621 / 250000)
  | .inr (.inl (true, .inl (5, false))) => (-257621 / 250000)
  | .inr (.inl (true, .inl (5, true))) => (-257621 / 250000)
  | .inr (.inl (true, .inl (6, false))) => (-257621 / 250000)
  | .inr (.inl (true, .inl (6, true))) => (-257621 / 250000)
  | .inr (.inl (true, .inl (7, false))) => (-257621 / 250000)
  | .inr (.inl (true, .inl (7, true))) => (-257621 / 250000)
  | .inr (.inl (true, .inl (8, false))) => (-257621 / 250000)
  | .inr (.inl (true, .inl (8, true))) => (-257621 / 250000)
  | .inr (.inl (true, .inl (9, false))) => (-257621 / 250000)
  | .inr (.inl (true, .inl (9, true))) => (-257621 / 250000)
  | .inr (.inl (true, .inl (10, false))) => (-257621 / 250000)
  | .inr (.inl (true, .inl (10, true))) => (-257621 / 250000)
  | .inr (.inl (true, .inl (11, false))) => (-257621 / 250000)
  | .inr (.inl (true, .inl (11, true))) => (-257621 / 250000)
  | .inr (.inl (true, .inl (12, false))) => (-257621 / 250000)
  | .inr (.inl (true, .inr (0, false))) => (-1 / 40)
  | .inr (.inl (true, .inr (1, false))) => (-1 / 40)
  | .inr (.inl (true, .inr (2, false))) => (-1 / 40)
  | .inr (.inl (true, .inr (3, false))) => (-1 / 40)
  | .inr (.inl (true, .inr (4, false))) => (-1 / 40)
  | .inr (.inl (true, .inr (5, false))) => (-1 / 40)
  | _ => 0

def certificate : UpperCertificate Row ℚ where
  multiplier := multipliers
  rowCap i := ((data.linearProblem.rows i).support (multipliers i)).getD 0
  residualBound := (8201 / 10095000000000000)

def bound : ℚ := (120209388772141061621 / 5246025746250000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : data.verifyTransportUpper certificate bound = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem payoff_pieces : ∀ h, (payout h).verifyPieces firstGrid.cell lastGrid.cell = true := by
  decide +kernel

theorem witness_gap :
    0 ≤ bound - (DufetelleMath.Examples.ArchivedSPXPrimal.September1330.Fixings13Autocall.pairLeft.price DufetelleMath.Examples.ArchivedSPXPrimal.September1330.Fixings13Autocall.contract - DufetelleMath.Examples.ArchivedSPXPrimal.September1330.Fixings13Autocall.pairRight.price DufetelleMath.Examples.ArchivedSPXPrimal.September1330.Fixings13Autocall.contract) ∧ bound - (DufetelleMath.Examples.ArchivedSPXPrimal.September1330.Fixings13Autocall.pairLeft.price DufetelleMath.Examples.ArchivedSPXPrimal.September1330.Fixings13Autocall.contract - DufetelleMath.Examples.ArchivedSPXPrimal.September1330.Fixings13Autocall.pairRight.price DufetelleMath.Examples.ArchivedSPXPrimal.September1330.Fixings13Autocall.contract) ≤ (1 / 100000 : ℚ) := by
  rw [DufetelleMath.Examples.ArchivedSPXPrimal.September1330.Fixings13Autocall.price_gap]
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
  | .inl ((), .inl false) => (2041151 / 2000000)
  | .inl ((), .inr (.inl (⟨4, _⟩, false))) => (122993689549 / 250000000000)
  | .inl ((), .inr (.inl (⟨5, _⟩, true))) => (98394951639 / 1000000000000)
  | .inl ((), .inr (.inr (.inl ⟨3, _⟩))) => (-118073941967 / 200000000000)
  | .inl ((), .inr (.inr (.inl ⟨4, _⟩))) => (98394951639 / 1000000000000)
  | .inl ((), .inr (.inr (.inl ⟨5, _⟩))) => (-551080956987 / 1000000000000)
  | .inl ((), .inr (.inr (.inr ⟨0, _⟩))) => (3505822797953 / 1000000000000)
  | .inl ((), .inr (.inr (.inr ⟨1, _⟩))) => (-1419916314229 / 250000000000)
  | .inl ((), .inr (.inr (.inr ⟨2, _⟩))) => (3525468416937 / 1000000000000)
  | .inl ((), .inr (.inr (.inr ⟨3, _⟩))) => (-1251579414961 / 500000000000)
  | .inl ((), .inr (.inr (.inr ⟨4, _⟩))) => (600451914961 / 1000000000000)
  | .inl ((), .inr (.inr (.inr ⟨6, _⟩))) => (60584722971 / 500000000000)
  | .inl ((), .inr (.inr (.inr ⟨7, _⟩))) => (107477877761 / 250000000000)
  | .inr (.inl ((), .inl (1, true))) => (11839526661 / 250000000000)
  | .inr (.inl ((), .inl (2, false))) => (11839526661 / 250000000000)
  | .inr (.inl ((), .inl (2, true))) => (3946508887 / 50000000000)
  | .inr (.inl ((), .inl (3, false))) => (3946508887 / 50000000000)
  | .inr (.inl ((), .inl (3, true))) => (7497059247 / 250000000000)
  | .inr (.inl ((), .inl (4, false))) => (7497059247 / 250000000000)
  | .inr (.inl ((), .inl (4, true))) => (13583167031 / 250000000000)
  | .inr (.inl ((), .inl (5, false))) => (13583167031 / 250000000000)
  | .inr (.inl ((), .inl (5, true))) => (60418775909 / 1000000000000)
  | .inr (.inl ((), .inl (6, false))) => (60418775909 / 1000000000000)
  | .inr (.inl ((), .inl (6, true))) => (34493137479 / 1000000000000)
  | .inr (.inl ((), .inl (7, false))) => (34493137479 / 1000000000000)
  | .inr (.inl ((), .inl (7, true))) => (883443509 / 40000000000)
  | .inr (.inl ((), .inl (8, false))) => (883443509 / 40000000000)
  | .inr (.inl ((), .inl (8, true))) => (9679037971 / 1000000000000)
  | .inr (.inl ((), .inl (9, false))) => (9679037971 / 1000000000000)
  | .inr (.inl ((), .inr (0, true))) => (1043055715183 / 1000000000000)
  | .inr (.inl ((), .inr (1, true))) => (1043055715183 / 1000000000000)
  | .inr (.inl ((), .inr (2, true))) => (1043055715183 / 1000000000000)
  | .inr (.inl ((), .inr (3, true))) => (1043055715183 / 1000000000000)
  | .inr (.inl ((), .inr (4, false))) => (234174111541 / 500000000000)
  | .inr (.inl ((), .inr (4, true))) => (551080956987 / 1000000000000)
  | .inr (.inl ((), .inr (5, false))) => (234174111541 / 500000000000)
  | .inr (.inl ((), .inr (5, true))) => (551080956987 / 1000000000000)
  | .inr (.inl ((), .inr (6, false))) => (234174111541 / 500000000000)
  | .inr (.inl ((), .inr (6, true))) => (551080956987 / 1000000000000)
  | .inr (.inl ((), .inr (7, false))) => (2041151 / 2000000)
  | .inr (.inl ((), .inr (8, false))) => (2041151 / 2000000)
  | .inr (.inl ((), .inr (9, false))) => (2041151 / 2000000)
  | .inr (.inl ((), .inr (10, false))) => (2041151 / 2000000)
  | .inr (.inl ((), .inr (11, false))) => (2041151 / 2000000)
  | .inr (.inl ((), .inr (12, false))) => (2041151 / 2000000)
  | _ => 0

def certificate : UpperCertificate Row ℚ where
  multiplier := multipliers
  rowCap i := ((data.linearProblem.rows i).support (multipliers i)).getD 0
  residualBound := (9773 / 10095000000000000)

def bound : ℚ := (32044155753211040000981 / 31476154477500000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : data.verifyTransportUpper certificate bound = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem payoff_pieces : ∀ h, (payout h).verifyPieces firstGrid.cell lastGrid.cell = true := by
  decide +kernel

theorem witness_gap :
    0 ≤ bound - (DufetelleMath.Examples.ArchivedSPXPrimal.September1330.Fixings13Memory.highLaw.price DufetelleMath.Examples.ArchivedSPXPrimal.September1330.Fixings13Memory.contract) ∧ bound - (DufetelleMath.Examples.ArchivedSPXPrimal.September1330.Fixings13Memory.highLaw.price DufetelleMath.Examples.ArchivedSPXPrimal.September1330.Fixings13Memory.contract) ≤ (1 / 100000 : ℚ) := by
  rw [DufetelleMath.Examples.ArchivedSPXPrimal.September1330.Fixings13Memory.high_price]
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
  | .inl ((), .inl false) => (-327863541879 / 250000000000)
  | .inl ((), .inl true) => (32958898211 / 125000000000)
  | .inl ((), .inr (.inl (⟨5, _⟩, true))) => (896066188561 / 1000000000000)
  | .inl ((), .inr (.inl (⟨6, _⟩, false))) => (15911364401 / 125000000000)
  | .inl ((), .inr (.inr (.inl ⟨0, _⟩))) => (-1704753381 / 12500000000)
  | .inl ((), .inr (.inr (.inl ⟨3, _⟩))) => (-759685918081 / 1000000000000)
  | .inl ((), .inr (.inr (.inl ⟨4, _⟩))) => (1023357103769 / 1000000000000)
  | .inl ((), .inr (.inr (.inr ⟨0, _⟩))) => (6760152497 / 200000000000)
  | .inl ((), .inr (.inr (.inr ⟨1, _⟩))) => (-352007392919 / 125000000000)
  | .inl ((), .inr (.inr (.inr ⟨2, _⟩))) => (3905195469529 / 1000000000000)
  | .inl ((), .inr (.inr (.inr ⟨3, _⟩))) => (-1022482885871 / 1000000000000)
  | .inl ((), .inr (.inr (.inr ⟨4, _⟩))) => (758811700183 / 1000000000000)
  | .inl ((), .inr (.inr (.inr ⟨10, _⟩))) => (32958898211 / 125000000000)
  | .inr (.inl ((), .inl (0, false))) => (1157071963789 / 1000000000000)
  | .inr (.inl ((), .inl (0, true))) => (171080504669 / 1000000000000)
  | .inr (.inl ((), .inl (1, false))) => (171080504669 / 1000000000000)
  | .inr (.inl ((), .inl (1, true))) => (9773 / 62500)
  | .inr (.inl ((), .inl (2, false))) => (29319 / 500000)
  | .inr (.inl ((), .inl (2, true))) => (29319 / 500000)
  | .inr (.inl ((), .inl (3, false))) => (29319 / 500000)
  | .inr (.inl ((), .inl (3, true))) => (29319 / 500000)
  | .inr (.inl ((), .inl (4, false))) => (29319 / 500000)
  | .inr (.inl ((), .inl (4, true))) => (29319 / 500000)
  | .inr (.inl ((), .inl (5, false))) => (42741355227 / 1000000000000)
  | .inr (.inl ((), .inl (5, true))) => (29319 / 500000)
  | .inr (.inl ((), .inl (6, false))) => (29319 / 500000)
  | .inr (.inl ((), .inl (6, true))) => (17808898011 / 500000000000)
  | .inr (.inl ((), .inl (7, false))) => (17808898011 / 500000000000)
  | .inr (.inl ((), .inl (7, true))) => (5936299337 / 200000000000)
  | .inr (.inl ((), .inl (8, false))) => (5936299337 / 200000000000)
  | .inr (.inl ((), .inl (8, true))) => (5936299337 / 250000000000)
  | .inr (.inl ((), .inl (9, false))) => (5936299337 / 250000000000)
  | .inr (.inl ((), .inl (9, true))) => (17808898011 / 1000000000000)
  | .inr (.inl ((), .inl (10, false))) => (17808898011 / 1000000000000)
  | .inr (.inl ((), .inl (10, true))) => (5936299337 / 500000000000)
  | .inr (.inl ((), .inl (11, false))) => (5936299337 / 500000000000)
  | .inr (.inl ((), .inl (11, true))) => (5936299337 / 1000000000000)
  | .inr (.inl ((), .inl (12, false))) => (5936299337 / 1000000000000)
  | .inr (.inl ((), .inr (0, false))) => (-1157071963789 / 1000000000000)
  | .inr (.inl ((), .inr (0, true))) => (1704753381 / 12500000000)
  | .inr (.inl ((), .inr (1, false))) => (-517969 / 500000)
  | .inr (.inl ((), .inr (2, false))) => (-517969 / 500000)
  | .inr (.inl ((), .inr (3, false))) => (-517969 / 500000)
  | .inr (.inl ((), .inr (4, false))) => (-517969 / 500000)
  | .inr (.inl ((), .inr (5, false))) => (-1186797463789 / 1000000000000)
  | .inr (.inl ((), .inr (5, true))) => (1704753381 / 12500000000)
  | .inr (.inl ((), .inr (6, false))) => (-1186797463789 / 1000000000000)
  | .inr (.inl ((), .inr (6, true))) => (1704753381 / 12500000000)
  | .inr (.inl ((), .inr (7, false))) => (-327863541879 / 250000000000)
  | .inr (.inl ((), .inr (7, true))) => (32958898211 / 125000000000)
  | .inr (.inl ((), .inr (8, false))) => (-327863541879 / 250000000000)
  | .inr (.inl ((), .inr (8, true))) => (32958898211 / 125000000000)
  | .inr (.inl ((), .inr (9, false))) => (-327863541879 / 250000000000)
  | .inr (.inl ((), .inr (9, true))) => (32958898211 / 125000000000)
  | .inr (.inl ((), .inr (10, false))) => (-327863541879 / 250000000000)
  | .inr (.inl ((), .inr (10, true))) => (32958898211 / 125000000000)
  | .inr (.inl ((), .inr (11, false))) => (-327863541879 / 250000000000)
  | .inr (.inl ((), .inr (11, true))) => (32958898211 / 125000000000)
  | .inr (.inl ((), .inr (12, false))) => (-327863541879 / 250000000000)
  | .inr (.inl ((), .inr (12, true))) => (32958898211 / 125000000000)
  | _ => 0

def certificate : UpperCertificate Row ℚ where
  multiplier := multipliers
  rowCap i := ((data.linearProblem.rows i).support (multipliers i)).getD 0
  residualBound := (248039 / 435069000000000000)

def bound : ℚ := (-3101889514372704931777 / 3147615447750000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : data.verifyTransportUpper certificate bound = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem payoff_pieces : ∀ h, (payout h).verifyPieces firstGrid.cell lastGrid.cell = true := by
  decide +kernel

theorem witness_gap :
    0 ≤ bound - (-DufetelleMath.Examples.ArchivedSPXPrimal.September1330.Fixings13Memory.lowLaw.price DufetelleMath.Examples.ArchivedSPXPrimal.September1330.Fixings13Memory.contract) ∧ bound - (-DufetelleMath.Examples.ArchivedSPXPrimal.September1330.Fixings13Memory.lowLaw.price DufetelleMath.Examples.ArchivedSPXPrimal.September1330.Fixings13Memory.contract) ≤ (1 / 100000 : ℚ) := by
  rw [DufetelleMath.Examples.ArchivedSPXPrimal.September1330.Fixings13Memory.low_price]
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
  | .inl ((), .inl false) => (-1817471309 / 20000000000)
  | .inl ((), .inl true) => (82373660999 / 1000000000000)
  | .inl ((), .inr (.inl (⟨1, _⟩, true))) => (6255127967 / 200000000000)
  | .inl ((), .inr (.inl (⟨4, _⟩, false))) => (119986951501 / 500000000000)
  | .inl ((), .inr (.inl (⟨5, _⟩, true))) => (239973903 / 5000000000)
  | .inl ((), .inr (.inl (⟨6, _⟩, false))) => (479211556809 / 1000000000000)
  | .inl ((), .inr (.inl (⟨12, _⟩, false))) => (243605009 / 3125000000)
  | .inl ((), .inr (.inr (.inl ⟨0, _⟩))) => (-50689799263 / 500000000000)
  | .inl ((), .inr (.inr (.inl ⟨1, _⟩))) => (6255127967 / 200000000000)
  | .inl ((), .inr (.inr (.inl ⟨3, _⟩))) => (-287968683603 / 1000000000000)
  | .inl ((), .inr (.inr (.inl ⟨4, _⟩))) => (527206337409 / 1000000000000)
  | .inl ((), .inr (.inr (.inl ⟨5, _⟩))) => (-733402134313 / 500000000000)
  | .inl ((), .inr (.inr (.inr ⟨0, _⟩))) => (49185927041 / 125000000000)
  | .inl ((), .inr (.inr (.inr ⟨1, _⟩))) => (-155777303639 / 500000000000)
  | .inl ((), .inr (.inr (.inr ⟨2, _⟩))) => (310518713643 / 1000000000000)
  | .inl ((), .inr (.inr (.inr ⟨3, _⟩))) => (-485665470001 / 1000000000000)
  | .inl ((), .inr (.inr (.inr ⟨4, _⟩))) => (16188849 / 200000000)
  | .inl ((), .inr (.inr (.inr ⟨5, _⟩))) => (161173782001 / 500000000000)
  | .inl ((), .inr (.inr (.inr ⟨6, _⟩))) => (987592711817 / 1000000000000)
  | .inl ((), .inr (.inr (.inr ⟨10, _⟩))) => (82373660999 / 1000000000000)
  | .inr (.inl (false, .inl (0, false))) => (81532584437 / 62500000000)
  | .inr (.inl (false, .inl (0, true))) => (2041151 / 2000000)
  | .inr (.inl (false, .inl (1, false))) => (2041151 / 2000000)
  | .inr (.inl (false, .inl (1, true))) => (2041151 / 2000000)
  | .inr (.inl (false, .inl (2, false))) => (278484275573 / 250000000000)
  | .inr (.inl (false, .inl (2, true))) => (1102429928851 / 1000000000000)
  | .inr (.inl (false, .inl (3, false))) => (1102429928851 / 1000000000000)
  | .inr (.inl (false, .inl (3, true))) => (1080195243081 / 1000000000000)
  | .inr (.inl (false, .inl (4, false))) => (1080195243081 / 1000000000000)
  | .inr (.inl (false, .inl (4, true))) => (212481498893 / 200000000000)
  | .inr (.inl (false, .inl (5, false))) => (1107692644031 / 1000000000000)
  | .inr (.inl (false, .inl (5, true))) => (220358847747 / 200000000000)
  | .inr (.inl (false, .inl (6, false))) => (220358847747 / 200000000000)
  | .inr (.inl (false, .inl (6, true))) => (1072302212253 / 1000000000000)
  | .inr (.inl (false, .inl (7, false))) => (1072302212253 / 1000000000000)
  | .inr (.inl (false, .inl (7, true))) => (104281018577 / 100000000000)
  | .inr (.inl (false, .inl (8, false))) => (104281018577 / 100000000000)
  | .inr (.inl (false, .inl (8, true))) => (2041151 / 2000000)
  | .inr (.inl (false, .inl (9, false))) => (2041151 / 2000000)
  | .inr (.inl (false, .inl (9, true))) => (2041151 / 2000000)
  | .inr (.inl (false, .inl (10, false))) => (2041151 / 2000000)
  | .inr (.inl (false, .inl (10, true))) => (2041151 / 2000000)
  | .inr (.inl (false, .inl (11, false))) => (2041151 / 2000000)
  | .inr (.inl (false, .inl (11, true))) => (2041151 / 2000000)
  | .inr (.inl (false, .inl (12, false))) => (2041151 / 2000000)
  | .inr (.inl (false, .inl (12, true))) => (2041151 / 2000000)
  | .inr (.inl (false, .inl (13, false))) => (2041151 / 2000000)
  | .inr (.inl (false, .inr (0, false))) => (-81532584437 / 62500000000)
  | .inr (.inl (false, .inr (0, true))) => (654970137909 / 500000000000)
  | .inr (.inl (false, .inr (1, false))) => (-81532584437 / 62500000000)
  | .inr (.inl (false, .inr (1, true))) => (654970137909 / 500000000000)
  | .inr (.inl (false, .inr (2, false))) => (-81532584437 / 62500000000)
  | .inr (.inl (false, .inr (2, true))) => (654970137909 / 500000000000)
  | .inr (.inl (false, .inr (3, false))) => (-81532584437 / 62500000000)
  | .inr (.inl (false, .inr (3, true))) => (654970137909 / 500000000000)
  | .inr (.inl (false, .inr (4, false))) => (-492395929831 / 500000000000)
  | .inr (.inl (false, .inr (4, true))) => (987592711817 / 1000000000000)
  | .inr (.inl (false, .inr (5, false))) => (-492395929831 / 500000000000)
  | .inr (.inl (false, .inr (5, true))) => (987592711817 / 1000000000000)
  | .inr (.inl (false, .inr (6, false))) => (-492395929831 / 500000000000)
  | .inr (.inl (false, .inr (6, true))) => (987592711817 / 1000000000000)
  | .inr (.inl (false, .inr (12, false))) => (-1940509223 / 500000000000)
  | .inr (.inl (false, .inr (12, true))) => (110501453 / 25000000000)
  | .inr (.inl (true, .inl (0, false))) => (1538341309 / 20000000000)
  | .inr (.inl (true, .inl (0, true))) => (-425440340909 / 500000000000)
  | .inr (.inl (true, .inl (1, false))) => (-425440340909 / 500000000000)
  | .inr (.inl (true, .inl (1, true))) => (-345683 / 400000)
  | .inr (.inl (true, .inl (2, false))) => (-239392275573 / 250000000000)
  | .inr (.inl (true, .inl (2, true))) => (-477473237153 / 500000000000)
  | .inr (.inl (true, .inl (3, false))) => (-477473237153 / 500000000000)
  | .inr (.inl (true, .inl (3, true))) => (-15391 / 16000)
  | .inr (.inl (true, .inl (4, false))) => (-15391 / 16000)
  | .inr (.inl (true, .inl (4, true))) => (-15391 / 16000)
  | .inr (.inl (true, .inl (5, false))) => (-503611324783 / 500000000000)
  | .inr (.inl (true, .inl (5, true))) => (-62860698839 / 62500000000)
  | .inr (.inl (true, .inl (6, false))) => (-1007593562079 / 1000000000000)
  | .inr (.inl (true, .inl (6, true))) => (-1009448124639 / 1000000000000)
  | .inr (.inl (true, .inl (7, false))) => (-1009448124639 / 1000000000000)
  | .inr (.inl (true, .inl (7, true))) => (-1011302687199 / 1000000000000)
  | .inr (.inl (true, .inl (8, false))) => (-1011302687199 / 1000000000000)
  | .inr (.inl (true, .inl (8, true))) => (-1013157249759 / 1000000000000)
  | .inr (.inl (true, .inl (9, false))) => (-1013157249759 / 1000000000000)
  | .inr (.inl (true, .inl (9, true))) => (-1015011812319 / 1000000000000)
  | .inr (.inl (true, .inl (10, false))) => (-1015011812319 / 1000000000000)
  | .inr (.inl (true, .inl (10, true))) => (-6355414843 / 6250000000)
  | .inr (.inl (true, .inl (11, false))) => (-6355414843 / 6250000000)
  | .inr (.inl (true, .inl (11, true))) => (-6367005859 / 6250000000)
  | .inr (.inl (true, .inl (12, false))) => (-6367005859 / 6250000000)
  | .inr (.inl (true, .inl (12, true))) => (-2041151 / 2000000)
  | .inr (.inl (true, .inl (13, false))) => (-2041151 / 2000000)
  | .inr (.inl (true, .inr (0, false))) => (-1538341309 / 20000000000)
  | .inr (.inl (true, .inr (0, true))) => (17525989673 / 250000000000)
  | .inr (.inl (true, .inr (1, false))) => (-1229 / 80000)
  | .inr (.inl (true, .inr (2, false))) => (-1229 / 80000)
  | .inr (.inl (true, .inr (3, false))) => (-1229 / 80000)
  | .inr (.inl (true, .inr (4, false))) => (-2132851309 / 20000000000)
  | .inr (.inl (true, .inr (4, true))) => (82373660999 / 1000000000000)
  | .inr (.inl (true, .inr (5, false))) => (-2132851309 / 20000000000)
  | .inr (.inl (true, .inr (5, true))) => (82373660999 / 1000000000000)
  | .inr (.inl (true, .inr (6, false))) => (-2132851309 / 20000000000)
  | .inr (.inl (true, .inr (6, true))) => (82373660999 / 1000000000000)
  | .inr (.inl (true, .inr (7, false))) => (-1817471309 / 20000000000)
  | .inr (.inl (true, .inr (7, true))) => (82373660999 / 1000000000000)
  | .inr (.inl (true, .inr (8, false))) => (-1817471309 / 20000000000)
  | .inr (.inl (true, .inr (8, true))) => (82373660999 / 1000000000000)
  | .inr (.inl (true, .inr (9, false))) => (-1817471309 / 20000000000)
  | .inr (.inl (true, .inr (9, true))) => (82373660999 / 1000000000000)
  | .inr (.inl (true, .inr (10, false))) => (-1817471309 / 20000000000)
  | .inr (.inl (true, .inr (10, true))) => (82373660999 / 1000000000000)
  | .inr (.inl (true, .inr (11, false))) => (-1817471309 / 20000000000)
  | .inr (.inl (true, .inr (11, true))) => (82373660999 / 1000000000000)
  | _ => 0

def certificate : UpperCertificate Row ℚ where
  multiplier := multipliers
  rowCap i := ((data.linearProblem.rows i).support (multipliers i)).getD 0
  residualBound := (4801769 / 4350690000000000000)

def bound : ℚ := (1382970610863943080319 / 62952308955000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : data.verifyTransportUpper certificate bound = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem payoff_pieces : ∀ h, (payout h).verifyPieces firstGrid.cell lastGrid.cell = true := by
  decide +kernel

theorem witness_gap :
    0 ≤ bound - (DufetelleMath.Examples.ArchivedSPXPrimal.September1330.Fixings13Memory.pairLeft.price DufetelleMath.Examples.ArchivedSPXPrimal.September1330.Fixings13Memory.contract - DufetelleMath.Examples.ArchivedSPXPrimal.September1330.Fixings13Memory.pairRight.price DufetelleMath.Examples.ArchivedSPXPrimal.September1330.Fixings13Memory.contract) ∧ bound - (DufetelleMath.Examples.ArchivedSPXPrimal.September1330.Fixings13Memory.pairLeft.price DufetelleMath.Examples.ArchivedSPXPrimal.September1330.Fixings13Memory.contract - DufetelleMath.Examples.ArchivedSPXPrimal.September1330.Fixings13Memory.pairRight.price DufetelleMath.Examples.ArchivedSPXPrimal.September1330.Fixings13Memory.contract) ≤ (1 / 100000 : ℚ) := by
  rw [DufetelleMath.Examples.ArchivedSPXPrimal.September1330.Fixings13Memory.price_gap]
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
  | .inl ((), .inl false) => (256659 / 250000)
  | .inl ((), .inr (.inr (.inl ⟨5, _⟩))) => (-1027749272727 / 1000000000000)
  | .inl ((), .inr (.inr (.inr ⟨0, _⟩))) => (1287981 / 125000)
  | .inl ((), .inr (.inr (.inr ⟨1, _⟩))) => (-7932118090909 / 500000000000)
  | .inl ((), .inr (.inr (.inr ⟨2, _⟩))) => (4532638909091 / 1000000000000)
  | .inl ((), .inr (.inr (.inr ⟨6, _⟩))) => (79057309091 / 200000000000)
  | .inl ((), .inr (.inr (.inr ⟨7, _⟩))) => (632462727273 / 1000000000000)
  | .inr (.inl ((), .inl (2, false))) => (3479716179 / 25000000000)
  | .inr (.inl ((), .inl (2, true))) => (25986627709 / 200000000000)
  | .inr (.inl ((), .inl (3, false))) => (25986627709 / 200000000000)
  | .inr (.inl ((), .inl (3, true))) => (106794367009 / 1000000000000)
  | .inr (.inl ((), .inl (4, false))) => (106794367009 / 1000000000000)
  | .inr (.inl ((), .inl (4, true))) => (83655595473 / 1000000000000)
  | .inr (.inl ((), .inl (5, false))) => (83655595473 / 1000000000000)
  | .inr (.inl ((), .inl (5, true))) => (472787687 / 7812500000)
  | .inr (.inl ((), .inl (6, false))) => (472787687 / 7812500000)
  | .inr (.inl ((), .inl (6, true))) => (93445131 / 2500000000)
  | .inr (.inl ((), .inl (7, false))) => (93445131 / 2500000000)
  | .inr (.inl ((), .inl (7, true))) => (444977527 / 31250000000)
  | .inr (.inl ((), .inl (8, false))) => (444977527 / 31250000000)
  | .inr (.inl ((), .inr (0, true))) => (1027749272727 / 1000000000000)
  | .inr (.inl ((), .inr (1, true))) => (1027749272727 / 1000000000000)
  | .inr (.inl ((), .inr (2, true))) => (1027749272727 / 1000000000000)
  | .inr (.inl ((), .inr (3, true))) => (1027749272727 / 1000000000000)
  | .inr (.inl ((), .inr (4, true))) => (1027749272727 / 1000000000000)
  | .inr (.inl ((), .inr (5, true))) => (1027749272727 / 1000000000000)
  | .inr (.inl ((), .inr (6, false))) => (256659 / 250000)
  | .inr (.inl ((), .inr (7, false))) => (256659 / 250000)
  | .inr (.inl ((), .inr (8, false))) => (256659 / 250000)
  | .inr (.inl ((), .inr (9, false))) => (256659 / 250000)
  | .inr (.inl ((), .inr (10, false))) => (256659 / 250000)
  | .inr (.inl ((), .inr (11, false))) => (256659 / 250000)
  | _ => 0

def certificate : UpperCertificate Row ℚ where
  multiplier := multipliers
  rowCap i := ((data.linearProblem.rows i).support (multipliers i)).getD 0
  residualBound := (16989 / 28939000000000000)

def bound : ℚ := (2155980724172660923777 / 2097194860500000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : data.verifyTransportUpper certificate bound = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem payoff_pieces : ∀ h, (payout h).verifyPieces firstGrid.cell lastGrid.cell = true := by
  decide +kernel

theorem witness_gap :
    0 ≤ bound - (DufetelleMath.Examples.ArchivedSPXPrimal.September1330.Fixings23Autocall.highLaw.price DufetelleMath.Examples.ArchivedSPXPrimal.September1330.Fixings23Autocall.contract) ∧ bound - (DufetelleMath.Examples.ArchivedSPXPrimal.September1330.Fixings23Autocall.highLaw.price DufetelleMath.Examples.ArchivedSPXPrimal.September1330.Fixings23Autocall.contract) ≤ (1 / 100000 : ℚ) := by
  rw [DufetelleMath.Examples.ArchivedSPXPrimal.September1330.Fixings23Autocall.high_price]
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
  | .inl ((), .inl false) => (-256659 / 250000)
  | .inl ((), .inr (.inl (⟨5, _⟩, false))) => (635344213949 / 500000000000)
  | .inl ((), .inr (.inr (.inl ⟨4, _⟩))) => (635344213949 / 500000000000)
  | .inl ((), .inr (.inr (.inl ⟨5, _⟩))) => (-635344213949 / 500000000000)
  | .inl ((), .inr (.inr (.inr ⟨1, _⟩))) => (-1286470090909 / 200000000000)
  | .inl ((), .inr (.inr (.inr ⟨2, _⟩))) => (7418907272727 / 1000000000000)
  | .inr (.inl ((), .inl (0, false))) => (263871 / 250000)
  | .inr (.inl ((), .inl (0, true))) => (94620409091 / 500000000000)
  | .inr (.inl ((), .inl (1, false))) => (94620409091 / 500000000000)
  | .inr (.inl ((), .inl (1, true))) => (87957 / 500000)
  | .inr (.inl ((), .inr (0, false))) => (-263871 / 250000)
  | .inr (.inl ((), .inr (1, false))) => (-263871 / 250000)
  | .inr (.inl ((), .inr (2, false))) => (-263871 / 250000)
  | .inr (.inl ((), .inr (3, false))) => (-263871 / 250000)
  | .inr (.inl ((), .inr (4, false))) => (-263871 / 250000)
  | .inr (.inl ((), .inr (5, false))) => (-263871 / 250000)
  | .inr (.inl ((), .inr (6, false))) => (-256659 / 250000)
  | .inr (.inl ((), .inr (7, false))) => (-256659 / 250000)
  | .inr (.inl ((), .inr (8, false))) => (-256659 / 250000)
  | .inr (.inl ((), .inr (9, false))) => (-256659 / 250000)
  | .inr (.inl ((), .inr (10, false))) => (-256659 / 250000)
  | .inr (.inl ((), .inr (11, false))) => (-256659 / 250000)
  | _ => 0

def certificate : UpperCertificate Row ℚ where
  multiplier := multipliers
  rowCap i := ((data.linearProblem.rows i).support (multipliers i)).getD 0
  residualBound := (79813 / 434085000000000000)

def bound : ℚ := (-5231936010144457805819 / 5242987151250000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : data.verifyTransportUpper certificate bound = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem payoff_pieces : ∀ h, (payout h).verifyPieces firstGrid.cell lastGrid.cell = true := by
  decide +kernel

theorem witness_gap :
    0 ≤ bound - (-DufetelleMath.Examples.ArchivedSPXPrimal.September1330.Fixings23Autocall.lowLaw.price DufetelleMath.Examples.ArchivedSPXPrimal.September1330.Fixings23Autocall.contract) ∧ bound - (-DufetelleMath.Examples.ArchivedSPXPrimal.September1330.Fixings23Autocall.lowLaw.price DufetelleMath.Examples.ArchivedSPXPrimal.September1330.Fixings23Autocall.contract) ≤ (1 / 100000 : ℚ) := by
  rw [DufetelleMath.Examples.ArchivedSPXPrimal.September1330.Fixings23Autocall.low_price]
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
  | .inl ((), .inr (.inl (⟨5, _⟩, false))) => (219279878697 / 250000000000)
  | .inl ((), .inr (.inr (.inl ⟨4, _⟩))) => (219279878697 / 250000000000)
  | .inl ((), .inr (.inr (.inl ⟨5, _⟩))) => (-1139015098303 / 500000000000)
  | .inl ((), .inr (.inr (.inr ⟨0, _⟩))) => (103588465909 / 250000000000)
  | .inl ((), .inr (.inr (.inr ⟨1, _⟩))) => (-828707727273 / 1000000000000)
  | .inl ((), .inr (.inr (.inr ⟨2, _⟩))) => (103588465909 / 250000000000)
  | .inl ((), .inr (.inr (.inr ⟨6, _⟩))) => (700455340909 / 500000000000)
  | .inr (.inl (false, .inl (0, false))) => (347614534091 / 250000000000)
  | .inr (.inl (false, .inl (0, true))) => (256659 / 250000)
  | .inr (.inl (false, .inl (1, false))) => (256659 / 250000)
  | .inr (.inl (false, .inl (1, true))) => (256659 / 250000)
  | .inr (.inl (false, .inl (2, false))) => (299238184091 / 250000000000)
  | .inr (.inl (false, .inl (2, true))) => (592168340909 / 500000000000)
  | .inr (.inl (false, .inl (3, false))) => (592168340909 / 500000000000)
  | .inr (.inl (false, .inl (3, true))) => (230559309091 / 200000000000)
  | .inr (.inl (false, .inl (4, false))) => (230559309091 / 200000000000)
  | .inr (.inl (false, .inl (4, true))) => (1121256409091 / 1000000000000)
  | .inr (.inl (false, .inl (5, false))) => (1121256409091 / 1000000000000)
  | .inr (.inl (false, .inl (5, true))) => (1089716272727 / 1000000000000)
  | .inr (.inl (false, .inl (6, false))) => (1089716272727 / 1000000000000)
  | .inr (.inl (false, .inl (6, true))) => (264544034091 / 250000000000)
  | .inr (.inl (false, .inl (7, false))) => (264544034091 / 250000000000)
  | .inr (.inl (false, .inl (7, true))) => (256659 / 250000)
  | .inr (.inl (false, .inl (8, false))) => (256659 / 250000)
  | .inr (.inl (false, .inl (8, true))) => (256659 / 250000)
  | .inr (.inl (false, .inl (9, false))) => (256659 / 250000)
  | .inr (.inl (false, .inl (9, true))) => (256659 / 250000)
  | .inr (.inl (false, .inl (10, false))) => (256659 / 250000)
  | .inr (.inl (false, .inl (10, true))) => (256659 / 250000)
  | .inr (.inl (false, .inl (11, false))) => (256659 / 250000)
  | .inr (.inl (false, .inl (11, true))) => (256659 / 250000)
  | .inr (.inl (false, .inl (12, false))) => (256659 / 250000)
  | .inr (.inl (false, .inr (0, false))) => (-347614534091 / 250000000000)
  | .inr (.inl (false, .inr (0, true))) => (700455340909 / 500000000000)
  | .inr (.inl (false, .inr (1, false))) => (-347614534091 / 250000000000)
  | .inr (.inl (false, .inr (1, true))) => (700455340909 / 500000000000)
  | .inr (.inl (false, .inr (2, false))) => (-347614534091 / 250000000000)
  | .inr (.inl (false, .inr (2, true))) => (700455340909 / 500000000000)
  | .inr (.inl (false, .inr (3, false))) => (-347614534091 / 250000000000)
  | .inr (.inl (false, .inr (3, true))) => (700455340909 / 500000000000)
  | .inr (.inl (false, .inr (4, false))) => (-347614534091 / 250000000000)
  | .inr (.inl (false, .inr (4, true))) => (700455340909 / 500000000000)
  | .inr (.inl (false, .inr (5, false))) => (-347614534091 / 250000000000)
  | .inr (.inl (false, .inr (5, true))) => (700455340909 / 500000000000)
  | .inr (.inl (true, .inl (0, false))) => (1803 / 62500)
  | .inr (.inl (true, .inl (0, true))) => (-418697590909 / 500000000000)
  | .inr (.inl (true, .inl (1, false))) => (-418697590909 / 500000000000)
  | .inr (.inl (true, .inl (1, true))) => (-425361 / 500000)
  | .inr (.inl (true, .inl (2, false))) => (-255259684091 / 250000000000)
  | .inr (.inl (true, .inl (2, true))) => (-1017307227273 / 1000000000000)
  | .inr (.inl (true, .inl (3, false))) => (-1017307227273 / 1000000000000)
  | .inr (.inl (true, .inl (3, true))) => (-256659 / 250000)
  | .inr (.inl (true, .inl (4, false))) => (-256659 / 250000)
  | .inr (.inl (true, .inl (4, true))) => (-256659 / 250000)
  | .inr (.inl (true, .inl (5, false))) => (-256659 / 250000)
  | .inr (.inl (true, .inl (5, true))) => (-256659 / 250000)
  | .inr (.inl (true, .inl (6, false))) => (-256659 / 250000)
  | .inr (.inl (true, .inl (6, true))) => (-256659 / 250000)
  | .inr (.inl (true, .inl (7, false))) => (-256659 / 250000)
  | .inr (.inl (true, .inl (7, true))) => (-256659 / 250000)
  | .inr (.inl (true, .inl (8, false))) => (-256659 / 250000)
  | .inr (.inl (true, .inl (8, true))) => (-256659 / 250000)
  | .inr (.inl (true, .inl (9, false))) => (-256659 / 250000)
  | .inr (.inl (true, .inl (9, true))) => (-256659 / 250000)
  | .inr (.inl (true, .inl (10, false))) => (-256659 / 250000)
  | .inr (.inl (true, .inl (10, true))) => (-256659 / 250000)
  | .inr (.inl (true, .inl (11, false))) => (-256659 / 250000)
  | .inr (.inl (true, .inl (11, true))) => (-256659 / 250000)
  | .inr (.inl (true, .inl (12, false))) => (-256659 / 250000)
  | .inr (.inl (true, .inr (0, false))) => (-1803 / 62500)
  | .inr (.inl (true, .inr (1, false))) => (-1803 / 62500)
  | .inr (.inl (true, .inr (2, false))) => (-1803 / 62500)
  | .inr (.inl (true, .inr (3, false))) => (-1803 / 62500)
  | .inr (.inl (true, .inr (4, false))) => (-1803 / 62500)
  | .inr (.inl (true, .inr (5, false))) => (-1803 / 62500)
  | _ => 0

def certificate : UpperCertificate Row ℚ where
  multiplier := multipliers
  rowCap i := ((data.linearProblem.rows i).support (multipliers i)).getD 0
  residualBound := (62873 / 43408500000000000)

def bound : ℚ := (102803466632159429269 / 6291584581500000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : data.verifyTransportUpper certificate bound = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem payoff_pieces : ∀ h, (payout h).verifyPieces firstGrid.cell lastGrid.cell = true := by
  decide +kernel

theorem witness_gap :
    0 ≤ bound - (DufetelleMath.Examples.ArchivedSPXPrimal.September1330.Fixings23Autocall.pairLeft.price DufetelleMath.Examples.ArchivedSPXPrimal.September1330.Fixings23Autocall.contract - DufetelleMath.Examples.ArchivedSPXPrimal.September1330.Fixings23Autocall.pairRight.price DufetelleMath.Examples.ArchivedSPXPrimal.September1330.Fixings23Autocall.contract) ∧ bound - (DufetelleMath.Examples.ArchivedSPXPrimal.September1330.Fixings23Autocall.pairLeft.price DufetelleMath.Examples.ArchivedSPXPrimal.September1330.Fixings23Autocall.contract - DufetelleMath.Examples.ArchivedSPXPrimal.September1330.Fixings23Autocall.pairRight.price DufetelleMath.Examples.ArchivedSPXPrimal.September1330.Fixings23Autocall.contract) ≤ (1 / 100000 : ℚ) := by
  rw [DufetelleMath.Examples.ArchivedSPXPrimal.September1330.Fixings23Autocall.price_gap]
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
  | .inl ((), .inl false) => (2033529 / 2000000)
  | .inl ((), .inr (.inl (⟨3, _⟩, false))) => (209870674759 / 500000000000)
  | .inl ((), .inr (.inl (⟨4, _⟩, false))) => (200689381497 / 250000000000)
  | .inl ((), .inr (.inl (⟨5, _⟩, true))) => (80275752599 / 500000000000)
  | .inl ((), .inr (.inr (.inl ⟨2, _⟩))) => (209870674759 / 500000000000)
  | .inl ((), .inr (.inr (.inl ⟨3, _⟩))) => (-481654515593 / 500000000000)
  | .inl ((), .inr (.inr (.inl ⟨4, _⟩))) => (80275752599 / 500000000000)
  | .inl ((), .inr (.inr (.inl ⟨5, _⟩))) => (-129274007927 / 200000000000)
  | .inl ((), .inr (.inr (.inr ⟨0, _⟩))) => (4408009737069 / 1000000000000)
  | .inl ((), .inr (.inr (.inr ⟨1, _⟩))) => (-1415226337477 / 200000000000)
  | .inl ((), .inr (.inr (.inr ⟨2, _⟩))) => (1056023731347 / 250000000000)
  | .inl ((), .inr (.inr (.inr ⟨3, _⟩))) => (-775607757353 / 250000000000)
  | .inl ((), .inr (.inr (.inr ⟨4, _⟩))) => (450044007353 / 500000000000)
  | .inl ((), .inr (.inr (.inr ⟨6, _⟩))) => (189707411419 / 1000000000000)
  | .inl ((), .inr (.inr (.inr ⟨7, _⟩))) => (91332525643 / 200000000000)
  | .inr (.inl ((), .inl (1, true))) => (59545221549 / 1000000000000)
  | .inr (.inl ((), .inl (2, false))) => (59545221549 / 1000000000000)
  | .inr (.inl ((), .inl (2, true))) => (19848407183 / 200000000000)
  | .inr (.inl ((), .inl (3, false))) => (19848407183 / 200000000000)
  | .inr (.inl ((), .inl (3, true))) => (7834374991 / 200000000000)
  | .inr (.inl ((), .inl (4, false))) => (7834374991 / 200000000000)
  | .inr (.inl ((), .inl (4, true))) => (67196844969 / 1000000000000)
  | .inr (.inl ((), .inl (5, false))) => (67196844969 / 1000000000000)
  | .inr (.inl ((), .inl (5, true))) => (4637692967 / 62500000000)
  | .inr (.inl ((), .inl (6, false))) => (4637692967 / 62500000000)
  | .inr (.inl ((), .inl (6, true))) => (39386094107 / 1000000000000)
  | .inr (.inl ((), .inl (7, false))) => (39386094107 / 1000000000000)
  | .inr (.inl ((), .inl (7, true))) => (12416851841 / 500000000000)
  | .inr (.inl ((), .inl (8, false))) => (12416851841 / 500000000000)
  | .inr (.inl ((), .inl (8, true))) => (5140656629 / 500000000000)
  | .inr (.inl ((), .inl (9, false))) => (5140656629 / 500000000000)
  | .inr (.inl ((), .inr (0, true))) => (205877243221 / 200000000000)
  | .inr (.inl ((), .inr (1, true))) => (205877243221 / 200000000000)
  | .inr (.inl ((), .inr (2, true))) => (205877243221 / 200000000000)
  | .inr (.inl ((), .inr (3, true))) => (205877243221 / 200000000000)
  | .inr (.inl ((), .inr (4, false))) => (371094617647 / 1000000000000)
  | .inr (.inl ((), .inr (4, true))) => (129274007927 / 200000000000)
  | .inr (.inl ((), .inr (5, false))) => (371094617647 / 1000000000000)
  | .inr (.inl ((), .inr (5, true))) => (129274007927 / 200000000000)
  | .inr (.inl ((), .inr (6, false))) => (371094617647 / 1000000000000)
  | .inr (.inl ((), .inr (6, true))) => (129274007927 / 200000000000)
  | .inr (.inl ((), .inr (7, false))) => (2033529 / 2000000)
  | .inr (.inl ((), .inr (8, false))) => (2033529 / 2000000)
  | .inr (.inl ((), .inr (9, false))) => (2033529 / 2000000)
  | .inr (.inl ((), .inr (10, false))) => (2033529 / 2000000)
  | .inr (.inl ((), .inr (11, false))) => (2033529 / 2000000)
  | .inr (.inl ((), .inr (12, false))) => (2033529 / 2000000)
  | _ => 0

def certificate : UpperCertificate Row ℚ where
  multiplier := multipliers
  rowCap i := ((data.linearProblem.rows i).support (multipliers i)).getD 0
  residualBound := (73103 / 144939000000000000)

def bound : ℚ := (198749150178895409243 / 196612018171875000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : data.verifyTransportUpper certificate bound = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem payoff_pieces : ∀ h, (payout h).verifyPieces firstGrid.cell lastGrid.cell = true := by
  decide +kernel

theorem witness_gap :
    0 ≤ bound - (DufetelleMath.Examples.ArchivedSPXPrimal.September1330.Fixings23Memory.highLaw.price DufetelleMath.Examples.ArchivedSPXPrimal.September1330.Fixings23Memory.contract) ∧ bound - (DufetelleMath.Examples.ArchivedSPXPrimal.September1330.Fixings23Memory.highLaw.price DufetelleMath.Examples.ArchivedSPXPrimal.September1330.Fixings23Memory.contract) ≤ (1 / 100000 : ℚ) := by
  rw [DufetelleMath.Examples.ArchivedSPXPrimal.September1330.Fixings23Memory.high_price]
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
  | .inl ((), .inl false) => (-2033529 / 2000000)
  | .inl ((), .inr (.inl (⟨5, _⟩, true))) => (1304451000001 / 1000000000000)
  | .inl ((), .inr (.inl (⟨6, _⟩, false))) => (857564926607 / 1000000000000)
  | .inl ((), .inr (.inr (.inl ⟨3, _⟩))) => (-1304451000001 / 1000000000000)
  | .inl ((), .inr (.inr (.inl ⟨4, _⟩))) => (2162015926607 / 1000000000000)
  | .inl ((), .inr (.inr (.inl ⟨5, _⟩))) => (-857564926607 / 1000000000000)
  | .inl ((), .inr (.inr (.inr ⟨1, _⟩))) => (-591934090909 / 200000000000)
  | .inl ((), .inr (.inr (.inr ⟨2, _⟩))) => (3946227272727 / 1000000000000)
  | .inl ((), .inr (.inr (.inr ⟨3, _⟩))) => (-1302254999999 / 1000000000000)
  | .inl ((), .inr (.inr (.inr ⟨4, _⟩))) => (1302254999999 / 1000000000000)
  | .inr (.inl ((), .inl (0, false))) => (1006619 / 1000000)
  | .inr (.inl ((), .inl (0, true))) => (70187909091 / 500000000000)
  | .inr (.inl ((), .inl (1, false))) => (70187909091 / 500000000000)
  | .inr (.inl ((), .inl (1, true))) => (127049 / 1000000)
  | .inr (.inl ((), .inl (2, false))) => (29319 / 1000000)
  | .inr (.inl ((), .inl (2, true))) => (29319 / 1000000)
  | .inr (.inl ((), .inl (3, false))) => (29319 / 1000000)
  | .inr (.inl ((), .inl (3, true))) => (29319 / 1000000)
  | .inr (.inl ((), .inl (4, false))) => (29319 / 1000000)
  | .inr (.inl ((), .inl (4, true))) => (29319 / 1000000)
  | .inr (.inl ((), .inl (5, true))) => (29319 / 1000000)
  | .inr (.inl ((), .inl (6, false))) => (29319 / 1000000)
  | .inr (.inl ((), .inr (0, false))) => (-1006619 / 1000000)
  | .inr (.inl ((), .inr (1, false))) => (-1006619 / 1000000)
  | .inr (.inl ((), .inr (2, false))) => (-1006619 / 1000000)
  | .inr (.inl ((), .inr (3, false))) => (-1006619 / 1000000)
  | .inr (.inl ((), .inr (4, false))) => (-1006619 / 1000000)
  | .inr (.inl ((), .inr (5, false))) => (-2072467 / 2000000)
  | .inr (.inl ((), .inr (6, false))) => (-2072467 / 2000000)
  | .inr (.inl ((), .inr (7, false))) => (-2033529 / 2000000)
  | .inr (.inl ((), .inr (8, false))) => (-2033529 / 2000000)
  | .inr (.inl ((), .inr (9, false))) => (-2033529 / 2000000)
  | .inr (.inl ((), .inr (10, false))) => (-2033529 / 2000000)
  | .inr (.inl ((), .inr (11, false))) => (-2033529 / 2000000)
  | .inr (.inl ((), .inr (12, false))) => (-2033529 / 2000000)
  | _ => 0

def certificate : UpperCertificate Row ℚ where
  multiplier := multipliers
  rowCap i := ((data.linearProblem.rows i).support (multipliers i)).getD 0
  residualBound := (1891 / 1932520000000000)

def bound : ℚ := (-1029985723062386655763 / 1048597430250000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : data.verifyTransportUpper certificate bound = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem payoff_pieces : ∀ h, (payout h).verifyPieces firstGrid.cell lastGrid.cell = true := by
  decide +kernel

theorem witness_gap :
    0 ≤ bound - (-DufetelleMath.Examples.ArchivedSPXPrimal.September1330.Fixings23Memory.lowLaw.price DufetelleMath.Examples.ArchivedSPXPrimal.September1330.Fixings23Memory.contract) ∧ bound - (-DufetelleMath.Examples.ArchivedSPXPrimal.September1330.Fixings23Memory.lowLaw.price DufetelleMath.Examples.ArchivedSPXPrimal.September1330.Fixings23Memory.contract) ≤ (1 / 100000 : ℚ) := by
  rw [DufetelleMath.Examples.ArchivedSPXPrimal.September1330.Fixings23Memory.low_price]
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
  | .inl ((), .inl false) => (77860329 / 500000000000)
  | .inl ((), .inr (.inl (⟨4, _⟩, false))) => (30325698269 / 100000000000)
  | .inl ((), .inr (.inl (⟨5, _⟩, true))) => (30325698269 / 500000000000)
  | .inl ((), .inr (.inl (⟨6, _⟩, false))) => (619508661717 / 1000000000000)
  | .inl ((), .inr (.inr (.inl ⟨3, _⟩))) => (-90977094807 / 250000000000)
  | .inl ((), .inr (.inr (.inl ⟨4, _⟩))) => (136032011651 / 200000000000)
  | .inl ((), .inr (.inr (.inl ⟨5, _⟩))) => (-201121314521 / 125000000000)
  | .inl ((), .inr (.inr (.inl ⟨10, _⟩))) => (-16847610149 / 1000000000000)
  | .inl ((), .inr (.inr (.inr ⟨0, _⟩))) => (32300962911 / 100000000000)
  | .inl ((), .inr (.inr (.inr ⟨1, _⟩))) => (-152039018369 / 500000000000)
  | .inl ((), .inr (.inr (.inr ⟨2, _⟩))) => (75293250117 / 250000000000)
  | .inl ((), .inr (.inr (.inr ⟨3, _⟩))) => (-404342643587 / 1000000000000)
  | .inl ((), .inr (.inr (.inr ⟨4, _⟩))) => (33695220299 / 500000000000)
  | .inl ((), .inr (.inr (.inr ⟨5, _⟩))) => (8002614821 / 25000000000)
  | .inl ((), .inr (.inr (.inr ⟨6, _⟩))) => (247365463613 / 250000000000)
  | .inl ((), .inr (.inr (.inr ⟨10, _⟩))) => (16847610149 / 1000000000000)
  | .inr (.inl (false, .inl (0, false))) => (1300382112003 / 1000000000000)
  | .inr (.inl (false, .inl (0, true))) => (2033529 / 2000000)
  | .inr (.inl (false, .inl (1, false))) => (2033529 / 2000000)
  | .inr (.inl (false, .inl (1, true))) => (2033529 / 2000000)
  | .inr (.inl (false, .inl (2, false))) => (1110131152123 / 1000000000000)
  | .inr (.inl (false, .inl (2, true))) => (54941466923 / 50000000000)
  | .inr (.inl (false, .inl (3, false))) => (54941466923 / 50000000000)
  | .inr (.inl (false, .inl (3, true))) => (67284535673 / 62500000000)
  | .inr (.inl (false, .inl (4, false))) => (67284535673 / 62500000000)
  | .inr (.inl (false, .inl (4, true))) => (529365578307 / 500000000000)
  | .inr (.inl (false, .inl (5, false))) => (1103905209907 / 1000000000000)
  | .inr (.inl (false, .inl (5, true))) => (68625530493 / 62500000000)
  | .inr (.inl (false, .inl (6, false))) => (68625530493 / 62500000000)
  | .inr (.inl (false, .inl (6, true))) => (106852487779 / 100000000000)
  | .inr (.inl (false, .inl (7, false))) => (106852487779 / 100000000000)
  | .inr (.inl (false, .inl (7, true))) => (259760316923 / 250000000000)
  | .inr (.inl (false, .inl (8, false))) => (259760316923 / 250000000000)
  | .inr (.inl (false, .inl (8, true))) => (2033529 / 2000000)
  | .inr (.inl (false, .inl (9, false))) => (2033529 / 2000000)
  | .inr (.inl (false, .inl (9, true))) => (2033529 / 2000000)
  | .inr (.inl (false, .inl (10, false))) => (2033529 / 2000000)
  | .inr (.inl (false, .inl (10, true))) => (2033529 / 2000000)
  | .inr (.inl (false, .inl (11, false))) => (2033529 / 2000000)
  | .inr (.inl (false, .inl (11, true))) => (2033529 / 2000000)
  | .inr (.inl (false, .inl (12, false))) => (2033529 / 2000000)
  | .inr (.inl (false, .inl (12, true))) => (2033529 / 2000000)
  | .inr (.inl (false, .inl (13, false))) => (2033529 / 2000000)
  | .inr (.inl (false, .inr (0, false))) => (-1300382112003 / 1000000000000)
  | .inr (.inl (false, .inr (0, true))) => (1309566447291 / 1000000000000)
  | .inr (.inl (false, .inr (1, false))) => (-1300382112003 / 1000000000000)
  | .inr (.inl (false, .inr (1, true))) => (1309566447291 / 1000000000000)
  | .inr (.inl (false, .inr (2, false))) => (-1300382112003 / 1000000000000)
  | .inr (.inl (false, .inr (2, true))) => (1309566447291 / 1000000000000)
  | .inr (.inl (false, .inr (3, false))) => (-1300382112003 / 1000000000000)
  | .inr (.inl (false, .inr (3, true))) => (1309566447291 / 1000000000000)
  | .inr (.inl (false, .inr (4, false))) => (-982985546137 / 1000000000000)
  | .inr (.inl (false, .inr (4, true))) => (247365463613 / 250000000000)
  | .inr (.inl (false, .inr (5, false))) => (-982985546137 / 1000000000000)
  | .inr (.inl (false, .inr (5, true))) => (247365463613 / 250000000000)
  | .inr (.inl (false, .inr (6, false))) => (-982985546137 / 1000000000000)
  | .inr (.inl (false, .inr (6, true))) => (247365463613 / 250000000000)
  | .inr (.inl (false, .inr (12, false))) => (77860329 / 500000000000)
  | .inr (.inl (true, .inl (0, false))) => (4220283629 / 500000000000)
  | .inr (.inl (true, .inl (0, true))) => (-857802614561 / 1000000000000)
  | .inr (.inl (true, .inl (1, false))) => (-857802614561 / 1000000000000)
  | .inr (.inl (true, .inl (1, true))) => (-435564716371 / 500000000000)
  | .inr (.inl (true, .inl (2, false))) => (-192899216973 / 200000000000)
  | .inr (.inl (true, .inl (2, true))) => (-962078816657 / 1000000000000)
  | .inr (.inl (true, .inl (3, false))) => (-962078816657 / 1000000000000)
  | .inr (.inl (true, .inl (3, true))) => (-484429716371 / 500000000000)
  | .inr (.inl (true, .inl (4, false))) => (-484429716371 / 500000000000)
  | .inr (.inl (true, .inl (4, true))) => (-484429716371 / 500000000000)
  | .inr (.inl (true, .inl (5, false))) => (-253508371509 / 250000000000)
  | .inr (.inl (true, .inl (5, true))) => (-202821869507 / 200000000000)
  | .inr (.inl (true, .inl (6, false))) => (-202821869507 / 200000000000)
  | .inr (.inl (true, .inl (6, true))) => (-101448865503 / 100000000000)
  | .inr (.inl (true, .inl (7, false))) => (-101448865503 / 100000000000)
  | .inr (.inl (true, .inl (7, true))) => (-40594718501 / 40000000000)
  | .inr (.inl (true, .inl (8, false))) => (-40594718501 / 40000000000)
  | .inr (.inl (true, .inl (8, true))) => (-50762363501 / 50000000000)
  | .inr (.inl (true, .inl (9, false))) => (-50762363501 / 50000000000)
  | .inr (.inl (true, .inl (9, true))) => (-203125315503 / 200000000000)
  | .inr (.inl (true, .inl (10, false))) => (-203125315503 / 200000000000)
  | .inr (.inl (true, .inl (10, true))) => (-101600588501 / 100000000000)
  | .inr (.inl (true, .inl (11, false))) => (-101600588501 / 100000000000)
  | .inr (.inl (true, .inl (11, true))) => (-203277038501 / 200000000000)
  | .inr (.inl (true, .inl (12, false))) => (-203277038501 / 200000000000)
  | .inr (.inl (true, .inl (12, true))) => (-2033529 / 2000000)
  | .inr (.inl (true, .inl (13, false))) => (-2033529 / 2000000)
  | .inr (.inl (true, .inr (0, false))) => (-4220283629 / 500000000000)
  | .inr (.inl (true, .inr (1, false))) => (-4220283629 / 500000000000)
  | .inr (.inl (true, .inr (2, false))) => (-4220283629 / 500000000000)
  | .inr (.inl (true, .inr (3, false))) => (-4220283629 / 500000000000)
  | .inr (.inl (true, .inr (4, false))) => (-19027533629 / 500000000000)
  | .inr (.inl (true, .inr (4, true))) => (16847610149 / 1000000000000)
  | .inr (.inl (true, .inr (5, false))) => (-19027533629 / 500000000000)
  | .inr (.inl (true, .inr (5, true))) => (16847610149 / 1000000000000)
  | .inr (.inl (true, .inr (6, false))) => (-19027533629 / 500000000000)
  | .inr (.inl (true, .inr (6, true))) => (16847610149 / 1000000000000)
  | .inr (.inl (true, .inr (7, false))) => (-9293033629 / 500000000000)
  | .inr (.inl (true, .inr (7, true))) => (16847610149 / 1000000000000)
  | .inr (.inl (true, .inr (8, false))) => (-9293033629 / 500000000000)
  | .inr (.inl (true, .inr (8, true))) => (16847610149 / 1000000000000)
  | .inr (.inl (true, .inr (9, false))) => (-9293033629 / 500000000000)
  | .inr (.inl (true, .inr (9, true))) => (16847610149 / 1000000000000)
  | .inr (.inl (true, .inr (10, false))) => (-9293033629 / 500000000000)
  | .inr (.inl (true, .inr (10, true))) => (16847610149 / 1000000000000)
  | .inr (.inl (true, .inr (11, false))) => (-9293033629 / 500000000000)
  | .inr (.inl (true, .inr (11, true))) => (16847610149 / 1000000000000)
  | _ => 0

def certificate : UpperCertificate Row ℚ where
  multiplier := multipliers
  rowCap i := ((data.linearProblem.rows i).support (multipliers i)).getD 0
  residualBound := (2518957 / 2170425000000000000)

def bound : ℚ := (2525064889255626615667 / 157289614537500000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : data.verifyTransportUpper certificate bound = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem payoff_pieces : ∀ h, (payout h).verifyPieces firstGrid.cell lastGrid.cell = true := by
  decide +kernel

theorem witness_gap :
    0 ≤ bound - (DufetelleMath.Examples.ArchivedSPXPrimal.September1330.Fixings23Memory.pairLeft.price DufetelleMath.Examples.ArchivedSPXPrimal.September1330.Fixings23Memory.contract - DufetelleMath.Examples.ArchivedSPXPrimal.September1330.Fixings23Memory.pairRight.price DufetelleMath.Examples.ArchivedSPXPrimal.September1330.Fixings23Memory.contract) ∧ bound - (DufetelleMath.Examples.ArchivedSPXPrimal.September1330.Fixings23Memory.pairLeft.price DufetelleMath.Examples.ArchivedSPXPrimal.September1330.Fixings23Memory.contract - DufetelleMath.Examples.ArchivedSPXPrimal.September1330.Fixings23Memory.pairRight.price DufetelleMath.Examples.ArchivedSPXPrimal.September1330.Fixings23Memory.contract) ≤ (1 / 100000 : ℚ) := by
  rw [DufetelleMath.Examples.ArchivedSPXPrimal.September1330.Fixings23Memory.price_gap]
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

end DufetelleMath.Examples.ArchivedSPXDual.September1330
