import Examples.ArchivedSPXDual.Common
import Examples.ArchivedSPXPrimal.September1530

/-! SPX continuous upper certificates. Regenerate with `scripts/import_v13_spx_duals.py`. -/

namespace DufetelleMath.Examples.ArchivedSPXDual.September1530

open DufetelleMath.MeasureTheory DufetelleMath.MathematicalFinance DufetelleMath.Optimization

open DufetelleMath.Examples.ArchivedSPXPrimal

open DufetelleMath.Examples.ArchivedSPXPrimal.September1530

namespace Fixings01Autocall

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
  | .inl ((), .inl false) => (258921 / 250000)
  | .inl ((), .inr (.inl (⟨6, _⟩, true))) => (351214076593 / 1000000000000)
  | .inl ((), .inr (.inr (.inl ⟨5, _⟩))) => (-1749168576593 / 1000000000000)
  | .inl ((), .inr (.inr (.inl ⟨6, _⟩))) => (351214076593 / 1000000000000)
  | .inl ((), .inr (.inr (.inr ⟨0, _⟩))) => (1299507 / 100000)
  | .inl ((), .inr (.inr (.inr ⟨1, _⟩))) => (-19571363 / 1000000)
  | .inl ((), .inr (.inr (.inr ⟨2, _⟩))) => (2795909 / 500000)
  | .inl ((), .inr (.inr (.inr ⟨6, _⟩))) => (2795909 / 2000000)
  | .inr (.inl ((), .inl (0, false))) => (369331772727 / 1000000000000)
  | .inr (.inl ((), .inl (2, false))) => (172895972727 / 1000000000000)
  | .inr (.inl ((), .inl (2, true))) => (40022215909 / 250000000000)
  | .inr (.inl ((), .inl (3, false))) => (40022215909 / 250000000000)
  | .inr (.inl ((), .inl (3, true))) => (128071090909 / 1000000000000)
  | .inr (.inl ((), .inl (4, false))) => (128071090909 / 1000000000000)
  | .inr (.inl ((), .inl (4, true))) => (48026659091 / 500000000000)
  | .inr (.inl ((), .inl (5, false))) => (48026659091 / 500000000000)
  | .inr (.inl ((), .inl (5, true))) => (12807109091 / 200000000000)
  | .inr (.inl ((), .inl (6, false))) => (12807109091 / 200000000000)
  | .inr (.inl ((), .inl (6, true))) => (32017772727 / 1000000000000)
  | .inr (.inl ((), .inl (7, false))) => (32017772727 / 1000000000000)
  | .inr (.inl ((), .inr (0, false))) => (-369331772727 / 1000000000000)
  | .inr (.inl ((), .inr (0, true))) => (2795909 / 2000000)
  | .inr (.inl ((), .inr (1, false))) => (-369331772727 / 1000000000000)
  | .inr (.inl ((), .inr (1, true))) => (2795909 / 2000000)
  | .inr (.inl ((), .inr (2, false))) => (-369331772727 / 1000000000000)
  | .inr (.inl ((), .inr (2, true))) => (2795909 / 2000000)
  | .inr (.inl ((), .inr (3, false))) => (-369331772727 / 1000000000000)
  | .inr (.inl ((), .inr (3, true))) => (2795909 / 2000000)
  | .inr (.inl ((), .inr (4, false))) => (-369331772727 / 1000000000000)
  | .inr (.inl ((), .inr (4, true))) => (2795909 / 2000000)
  | .inr (.inl ((), .inr (5, false))) => (-369331772727 / 1000000000000)
  | .inr (.inl ((), .inr (5, true))) => (2795909 / 2000000)
  | .inr (.inl ((), .inr (6, false))) => (258921 / 250000)
  | .inr (.inl ((), .inr (7, false))) => (258921 / 250000)
  | .inr (.inl ((), .inr (8, false))) => (258921 / 250000)
  | .inr (.inl ((), .inr (9, false))) => (258921 / 250000)
  | .inr (.inl ((), .inr (10, false))) => (258921 / 250000)
  | .inr (.inl ((), .inr (11, false))) => (258921 / 250000)
  | _ => 0

def certificate : UpperCertificate Row ℚ where
  multiplier := multipliers
  rowCap i := ((data.linearProblem.rows i).support (multipliers i)).getD 0
  residualBound := (1 / 2200000000000)

def bound : ℚ := (91589014757715411 / 86696500000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : data.verifyTransportUpper certificate bound = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem payoff_pieces : ∀ h, (payout h).verifyPieces firstGrid.cell lastGrid.cell = true := by
  decide +kernel

theorem witness_gap :
    0 ≤ bound - (DufetelleMath.Examples.ArchivedSPXPrimal.September1530.Fixings01Autocall.highLaw.price DufetelleMath.Examples.ArchivedSPXPrimal.September1530.Fixings01Autocall.contract) ∧ bound - (DufetelleMath.Examples.ArchivedSPXPrimal.September1530.Fixings01Autocall.highLaw.price DufetelleMath.Examples.ArchivedSPXPrimal.September1530.Fixings01Autocall.contract) ≤ (1 / 100000 : ℚ) := by
  rw [DufetelleMath.Examples.ArchivedSPXPrimal.September1530.Fixings01Autocall.high_price]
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
  | .inl ((), .inl false) => (-258921 / 250000)
  | .inl ((), .inr (.inl (⟨5, _⟩, false))) => (1557637975599 / 1000000000000)
  | .inl ((), .inr (.inr (.inl ⟨4, _⟩))) => (1557637975599 / 1000000000000)
  | .inl ((), .inr (.inr (.inl ⟨5, _⟩))) => (-1557637975599 / 1000000000000)
  | .inl ((), .inr (.inr (.inr ⟨1, _⟩))) => (-6418777 / 1000000)
  | .inl ((), .inr (.inr (.inr ⟨2, _⟩))) => (1850813 / 250000)
  | .inr (.inl ((), .inl (0, false))) => (267867 / 250000)
  | .inr (.inl ((), .inl (0, true))) => (48026659091 / 250000000000)
  | .inr (.inl ((), .inl (1, false))) => (48026659091 / 250000000000)
  | .inr (.inl ((), .inl (1, true))) => (89289 / 500000)
  | .inr (.inl ((), .inr (0, false))) => (-267867 / 250000)
  | .inr (.inl ((), .inr (1, false))) => (-267867 / 250000)
  | .inr (.inl ((), .inr (2, false))) => (-267867 / 250000)
  | .inr (.inl ((), .inr (3, false))) => (-267867 / 250000)
  | .inr (.inl ((), .inr (4, false))) => (-267867 / 250000)
  | .inr (.inl ((), .inr (5, false))) => (-267867 / 250000)
  | .inr (.inl ((), .inr (6, false))) => (-258921 / 250000)
  | .inr (.inl ((), .inr (7, false))) => (-258921 / 250000)
  | .inr (.inl ((), .inr (8, false))) => (-258921 / 250000)
  | .inr (.inl ((), .inr (9, false))) => (-258921 / 250000)
  | .inr (.inl ((), .inr (10, false))) => (-258921 / 250000)
  | .inr (.inl ((), .inr (11, false))) => (-258921 / 250000)
  | _ => 0

def certificate : UpperCertificate Row ℚ where
  multiplier := multipliers
  rowCap i := ((data.linearProblem.rows i).support (multipliers i)).getD 0
  residualBound := (1 / 2750000000000)

def bound : ℚ := (-22244865391273709 / 21674125000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : data.verifyTransportUpper certificate bound = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem payoff_pieces : ∀ h, (payout h).verifyPieces firstGrid.cell lastGrid.cell = true := by
  decide +kernel

theorem witness_gap :
    0 ≤ bound - (-DufetelleMath.Examples.ArchivedSPXPrimal.September1530.Fixings01Autocall.lowLaw.price DufetelleMath.Examples.ArchivedSPXPrimal.September1530.Fixings01Autocall.contract) ∧ bound - (-DufetelleMath.Examples.ArchivedSPXPrimal.September1530.Fixings01Autocall.lowLaw.price DufetelleMath.Examples.ArchivedSPXPrimal.September1530.Fixings01Autocall.contract) ≤ (1 / 100000 : ℚ) := by
  rw [DufetelleMath.Examples.ArchivedSPXPrimal.September1530.Fixings01Autocall.low_price]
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
  | .inl ((), .inr (.inr (.inl ⟨5, _⟩))) => (-429885416203 / 250000000000)
  | .inl ((), .inr (.inr (.inr ⟨5, _⟩))) => (744241494993 / 500000000000)
  | .inl ((), .inr (.inr (.inr ⟨6, _⟩))) => (115529337413 / 500000000000)
  | .inr (.inl (false, .inl (0, false))) => (212795992819 / 125000000000)
  | .inr (.inl (false, .inl (0, true))) => (1045785271857 / 1000000000000)
  | .inr (.inl (false, .inl (1, false))) => (1045785271857 / 1000000000000)
  | .inr (.inl (false, .inl (1, true))) => (258921 / 250000)
  | .inr (.inl (false, .inl (2, false))) => (607131 / 500000)
  | .inr (.inl (false, .inl (2, true))) => (1198508727853 / 1000000000000)
  | .inr (.inl (false, .inl (3, false))) => (1198508727853 / 1000000000000)
  | .inr (.inl (false, .inl (3, true))) => (579562773743 / 500000000000)
  | .inr (.inl (false, .inl (4, false))) => (579562773743 / 500000000000)
  | .inr (.inl (false, .inl (4, true))) => (559871183559 / 500000000000)
  | .inr (.inl (false, .inl (5, false))) => (559871183559 / 500000000000)
  | .inr (.inl (false, .inl (5, true))) => (1080359186751 / 1000000000000)
  | .inr (.inl (false, .inl (6, false))) => (1080359186751 / 1000000000000)
  | .inr (.inl (false, .inl (6, true))) => (1040976006383 / 1000000000000)
  | .inr (.inl (false, .inl (7, false))) => (1040976006383 / 1000000000000)
  | .inr (.inl (false, .inl (7, true))) => (258921 / 250000)
  | .inr (.inl (false, .inl (8, false))) => (258921 / 250000)
  | .inr (.inl (false, .inl (8, true))) => (258921 / 250000)
  | .inr (.inl (false, .inl (9, false))) => (258921 / 250000)
  | .inr (.inl (false, .inl (9, true))) => (258921 / 250000)
  | .inr (.inl (false, .inl (10, false))) => (258921 / 250000)
  | .inr (.inl (false, .inl (10, true))) => (258921 / 250000)
  | .inr (.inl (false, .inl (11, false))) => (258921 / 250000)
  | .inr (.inl (false, .inl (11, true))) => (258921 / 250000)
  | .inr (.inl (false, .inl (12, false))) => (258921 / 250000)
  | .inr (.inl (false, .inr (0, false))) => (-212795992819 / 125000000000)
  | .inr (.inl (false, .inr (0, true))) => (429885416203 / 250000000000)
  | .inr (.inl (false, .inr (1, false))) => (-212795992819 / 125000000000)
  | .inr (.inl (false, .inr (1, true))) => (429885416203 / 250000000000)
  | .inr (.inl (false, .inr (2, false))) => (-212795992819 / 125000000000)
  | .inr (.inl (false, .inr (2, true))) => (429885416203 / 250000000000)
  | .inr (.inl (false, .inr (3, false))) => (-212795992819 / 125000000000)
  | .inr (.inl (false, .inr (3, true))) => (429885416203 / 250000000000)
  | .inr (.inl (false, .inr (4, false))) => (-212795992819 / 125000000000)
  | .inr (.inl (false, .inr (4, true))) => (429885416203 / 250000000000)
  | .inr (.inl (false, .inr (5, false))) => (-212795992819 / 125000000000)
  | .inr (.inl (false, .inr (5, true))) => (429885416203 / 250000000000)
  | .inr (.inl (true, .inl (0, false))) => (4473 / 125000)
  | .inr (.inl (true, .inl (0, true))) => (-210894340909 / 250000000000)
  | .inr (.inl (true, .inl (1, false))) => (-210894340909 / 250000000000)
  | .inr (.inl (true, .inl (1, true))) => (-428553 / 500000)
  | .inr (.inl (true, .inl (2, false))) => (-258921 / 250000)
  | .inr (.inl (true, .inl (2, true))) => (-258921 / 250000)
  | .inr (.inl (true, .inl (3, false))) => (-258921 / 250000)
  | .inr (.inl (true, .inl (3, true))) => (-258921 / 250000)
  | .inr (.inl (true, .inl (4, false))) => (-258921 / 250000)
  | .inr (.inl (true, .inl (4, true))) => (-258921 / 250000)
  | .inr (.inl (true, .inl (5, false))) => (-258921 / 250000)
  | .inr (.inl (true, .inl (5, true))) => (-258921 / 250000)
  | .inr (.inl (true, .inl (6, false))) => (-258921 / 250000)
  | .inr (.inl (true, .inl (6, true))) => (-258921 / 250000)
  | .inr (.inl (true, .inl (7, false))) => (-258921 / 250000)
  | .inr (.inl (true, .inl (7, true))) => (-258921 / 250000)
  | .inr (.inl (true, .inl (8, false))) => (-258921 / 250000)
  | .inr (.inl (true, .inl (8, true))) => (-258921 / 250000)
  | .inr (.inl (true, .inl (9, false))) => (-258921 / 250000)
  | .inr (.inl (true, .inl (9, true))) => (-258921 / 250000)
  | .inr (.inl (true, .inl (10, false))) => (-258921 / 250000)
  | .inr (.inl (true, .inl (10, true))) => (-258921 / 250000)
  | .inr (.inl (true, .inl (11, false))) => (-258921 / 250000)
  | .inr (.inl (true, .inl (11, true))) => (-258921 / 250000)
  | .inr (.inl (true, .inl (12, false))) => (-258921 / 250000)
  | .inr (.inl (true, .inr (0, false))) => (-4473 / 125000)
  | .inr (.inl (true, .inr (1, false))) => (-4473 / 125000)
  | .inr (.inl (true, .inr (2, false))) => (-4473 / 125000)
  | .inr (.inl (true, .inr (3, false))) => (-4473 / 125000)
  | .inr (.inl (true, .inr (4, false))) => (-4473 / 125000)
  | .inr (.inl (true, .inr (5, false))) => (-4473 / 125000)
  | _ => 0

def certificate : UpperCertificate Row ℚ where
  multiplier := multipliers
  rowCap i := ((data.linearProblem.rows i).support (multipliers i)).getD 0
  residualBound := (234343 / 433169000000000000)

def bound : ℚ := (619290039103838023 / 53344085523437500000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : data.verifyTransportUpper certificate bound = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem payoff_pieces : ∀ h, (payout h).verifyPieces firstGrid.cell lastGrid.cell = true := by
  decide +kernel

theorem witness_gap :
    0 ≤ bound - (DufetelleMath.Examples.ArchivedSPXPrimal.September1530.Fixings01Autocall.pairLeft.price DufetelleMath.Examples.ArchivedSPXPrimal.September1530.Fixings01Autocall.contract - DufetelleMath.Examples.ArchivedSPXPrimal.September1530.Fixings01Autocall.pairRight.price DufetelleMath.Examples.ArchivedSPXPrimal.September1530.Fixings01Autocall.contract) ∧ bound - (DufetelleMath.Examples.ArchivedSPXPrimal.September1530.Fixings01Autocall.pairLeft.price DufetelleMath.Examples.ArchivedSPXPrimal.September1530.Fixings01Autocall.contract - DufetelleMath.Examples.ArchivedSPXPrimal.September1530.Fixings01Autocall.pairRight.price DufetelleMath.Examples.ArchivedSPXPrimal.September1530.Fixings01Autocall.contract) ≤ (1 / 100000 : ℚ) := by
  rw [DufetelleMath.Examples.ArchivedSPXPrimal.September1530.Fixings01Autocall.price_gap]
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
  | .inl ((), .inl false) => (2051451 / 2000000)
  | .inl ((), .inr (.inl (⟨4, _⟩, false))) => (560400798921 / 1000000000000)
  | .inl ((), .inr (.inl (⟨5, _⟩, true))) => (14010019973 / 125000000000)
  | .inl ((), .inr (.inl (⟨7, _⟩, true))) => (142886653603 / 500000000000)
  | .inl ((), .inr (.inr (.inl ⟨3, _⟩))) => (-134496191741 / 200000000000)
  | .inl ((), .inr (.inr (.inl ⟨4, _⟩))) => (14010019973 / 125000000000)
  | .inl ((), .inr (.inr (.inl ⟨5, _⟩))) => (-1266713560647 / 1000000000000)
  | .inl ((), .inr (.inr (.inl ⟨6, _⟩))) => (142886653603 / 500000000000)
  | .inl ((), .inr (.inr (.inr ⟨0, _⟩))) => (3609741666667 / 500000000000)
  | .inl ((), .inr (.inr (.inr ⟨1, _⟩))) => (-5350490274089 / 500000000000)
  | .inl ((), .inr (.inr (.inr ⟨2, _⟩))) => (1191272079183 / 250000000000)
  | .inl ((), .inr (.inr (.inr ⟨3, _⟩))) => (-1057911802967 / 500000000000)
  | .inl ((), .inr (.inr (.inr ⟨4, _⟩))) => (408158302967 / 1000000000000)
  | .inl ((), .inr (.inr (.inr ⟨6, _⟩))) => (980940253441 / 1000000000000)
  | .inr (.inl ((), .inl (0, false))) => (497408762201 / 1000000000000)
  | .inr (.inl ((), .inl (2, false))) => (18311511501 / 200000000000)
  | .inr (.inl ((), .inl (2, true))) => (76297964587 / 500000000000)
  | .inr (.inl ((), .inl (3, false))) => (82570849541 / 1000000000000)
  | .inr (.inl ((), .inl (3, true))) => (60104079633 / 1000000000000)
  | .inr (.inl ((), .inl (4, false))) => (60104079633 / 1000000000000)
  | .inr (.inl ((), .inl (4, true))) => (9177450211 / 125000000000)
  | .inr (.inl ((), .inl (5, false))) => (9177450211 / 125000000000)
  | .inr (.inl ((), .inl (5, true))) => (38374241101 / 500000000000)
  | .inr (.inl ((), .inl (6, false))) => (38374241101 / 500000000000)
  | .inr (.inl ((), .inl (6, true))) => (44933539817 / 1000000000000)
  | .inr (.inl ((), .inl (7, false))) => (44933539817 / 1000000000000)
  | .inr (.inl ((), .inl (7, true))) => (5616692477 / 250000000000)
  | .inr (.inl ((), .inl (8, false))) => (5616692477 / 250000000000)
  | .inr (.inl ((), .inr (0, false))) => (-497408762201 / 1000000000000)
  | .inr (.inl ((), .inr (0, true))) => (770670526181 / 500000000000)
  | .inr (.inl ((), .inr (1, false))) => (-497408762201 / 1000000000000)
  | .inr (.inl ((), .inr (1, true))) => (770670526181 / 500000000000)
  | .inr (.inl ((), .inr (2, false))) => (-497408762201 / 1000000000000)
  | .inr (.inl ((), .inr (2, true))) => (770670526181 / 500000000000)
  | .inr (.inl ((), .inr (3, false))) => (-497408762201 / 1000000000000)
  | .inr (.inl ((), .inr (3, true))) => (770670526181 / 500000000000)
  | .inr (.inl ((), .inr (4, false))) => (2545865883 / 62500000000)
  | .inr (.inl ((), .inr (4, true))) => (980940253441 / 1000000000000)
  | .inr (.inl ((), .inr (5, false))) => (2545865883 / 62500000000)
  | .inr (.inl ((), .inr (5, true))) => (980940253441 / 1000000000000)
  | .inr (.inl ((), .inr (6, false))) => (2545865883 / 62500000000)
  | .inr (.inl ((), .inr (6, true))) => (980940253441 / 1000000000000)
  | .inr (.inl ((), .inr (7, false))) => (2051451 / 2000000)
  | .inr (.inl ((), .inr (8, false))) => (2051451 / 2000000)
  | .inr (.inl ((), .inr (9, false))) => (2051451 / 2000000)
  | .inr (.inl ((), .inr (10, false))) => (2051451 / 2000000)
  | .inr (.inl ((), .inr (11, false))) => (2051451 / 2000000)
  | .inr (.inl ((), .inr (12, false))) => (2051451 / 2000000)
  | _ => 0

def certificate : UpperCertificate Row ℚ where
  multiplier := multipliers
  rowCap i := ((data.linearProblem.rows i).support (multipliers i)).getD 0
  residualBound := (376499 / 433169000000000000)

def bound : ℚ := (3537649469401417350897 / 3414021473500000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : data.verifyTransportUpper certificate bound = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem payoff_pieces : ∀ h, (payout h).verifyPieces firstGrid.cell lastGrid.cell = true := by
  decide +kernel

theorem witness_gap :
    0 ≤ bound - (DufetelleMath.Examples.ArchivedSPXPrimal.September1530.Fixings01Memory.highLaw.price DufetelleMath.Examples.ArchivedSPXPrimal.September1530.Fixings01Memory.contract) ∧ bound - (DufetelleMath.Examples.ArchivedSPXPrimal.September1530.Fixings01Memory.highLaw.price DufetelleMath.Examples.ArchivedSPXPrimal.September1530.Fixings01Memory.contract) ≤ (1 / 100000 : ℚ) := by
  rw [DufetelleMath.Examples.ArchivedSPXPrimal.September1530.Fixings01Memory.high_price]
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
  | .inl ((), .inl false) => (-1173322115127 / 1000000000000)
  | .inl ((), .inl true) => (131517103851 / 1000000000000)
  | .inl ((), .inr (.inl (⟨5, _⟩, true))) => (28309255889 / 31250000000)
  | .inl ((), .inr (.inl (⟨6, _⟩, false))) => (226463428679 / 200000000000)
  | .inl ((), .inr (.inl (⟨12, _⟩, false))) => (131517103851 / 1000000000000)
  | .inl ((), .inr (.inr (.inl ⟨0, _⟩))) => (-131517103851 / 1000000000000)
  | .inl ((), .inr (.inr (.inl ⟨3, _⟩))) => (-774379084597 / 1000000000000)
  | .inl ((), .inr (.inr (.inl ⟨4, _⟩))) => (2038213331843 / 1000000000000)
  | .inl ((), .inr (.inr (.inl ⟨5, _⟩))) => (-226463428679 / 200000000000)
  | .inl ((), .inr (.inr (.inr ⟨0, _⟩))) => (26352593251 / 250000000000)
  | .inl ((), .inr (.inr (.inr ⟨1, _⟩))) => (-1458437788407 / 500000000000)
  | .inl ((), .inr (.inr (.inr ⟨2, _⟩))) => (3927457307661 / 1000000000000)
  | .inl ((), .inr (.inr (.inr ⟨3, _⟩))) => (-361982275379 / 200000000000)
  | .inl ((), .inr (.inr (.inr ⟨4, _⟩))) => (419598568261 / 250000000000)
  | .inl ((), .inr (.inr (.inr ⟨10, _⟩))) => (131517103851 / 1000000000000)
  | .inr (.inl ((), .inl (0, false))) => (1169459615127 / 1000000000000)
  | .inr (.inl ((), .inl (0, true))) => (172623394553 / 1000000000000)
  | .inr (.inl ((), .inl (1, false))) => (172623394553 / 1000000000000)
  | .inr (.inl ((), .inl (1, true))) => (9921 / 62500)
  | .inr (.inl ((), .inl (2, false))) => (29763 / 500000)
  | .inr (.inl ((), .inl (2, true))) => (29763 / 500000)
  | .inr (.inl ((), .inl (3, false))) => (29763 / 500000)
  | .inr (.inl ((), .inl (3, true))) => (29763 / 500000)
  | .inr (.inl ((), .inl (4, false))) => (29763 / 500000)
  | .inr (.inl ((), .inl (4, true))) => (29763 / 500000)
  | .inr (.inl ((), .inl (5, false))) => (29763 / 500000)
  | .inr (.inl ((), .inl (5, true))) => (5271307683 / 250000000000)
  | .inr (.inl ((), .inl (6, false))) => (5271307683 / 250000000000)
  | .inr (.inl ((), .inl (6, true))) => (18073054913 / 1000000000000)
  | .inr (.inl ((), .inl (7, false))) => (18073054913 / 1000000000000)
  | .inr (.inl ((), .inl (7, true))) => (3012175819 / 200000000000)
  | .inr (.inl ((), .inl (8, false))) => (3012175819 / 200000000000)
  | .inr (.inl ((), .inl (8, true))) => (3012175819 / 250000000000)
  | .inr (.inl ((), .inl (9, false))) => (3012175819 / 250000000000)
  | .inr (.inl ((), .inl (9, true))) => (9036527457 / 1000000000000)
  | .inr (.inl ((), .inl (10, false))) => (9036527457 / 1000000000000)
  | .inr (.inl ((), .inl (10, true))) => (3012175819 / 500000000000)
  | .inr (.inl ((), .inl (11, false))) => (3012175819 / 500000000000)
  | .inr (.inl ((), .inl (11, true))) => (3012175819 / 1000000000000)
  | .inr (.inl ((), .inl (12, false))) => (3012175819 / 1000000000000)
  | .inr (.inl ((), .inr (0, false))) => (-1169459615127 / 1000000000000)
  | .inr (.inl ((), .inr (0, true))) => (131517103851 / 1000000000000)
  | .inr (.inl ((), .inr (1, false))) => (-525813 / 500000)
  | .inr (.inl ((), .inr (2, false))) => (-525813 / 500000)
  | .inr (.inl ((), .inr (3, false))) => (-525813 / 500000)
  | .inr (.inl ((), .inr (4, false))) => (-525813 / 500000)
  | .inr (.inl ((), .inr (5, false))) => (-1199335115127 / 1000000000000)
  | .inr (.inl ((), .inr (5, true))) => (131517103851 / 1000000000000)
  | .inr (.inl ((), .inr (6, false))) => (-1199335115127 / 1000000000000)
  | .inr (.inl ((), .inr (6, true))) => (131517103851 / 1000000000000)
  | .inr (.inl ((), .inr (7, false))) => (-1173322115127 / 1000000000000)
  | .inr (.inl ((), .inr (7, true))) => (131517103851 / 1000000000000)
  | .inr (.inl ((), .inr (8, false))) => (-1173322115127 / 1000000000000)
  | .inr (.inl ((), .inr (8, true))) => (131517103851 / 1000000000000)
  | .inr (.inl ((), .inr (9, false))) => (-1173322115127 / 1000000000000)
  | .inr (.inl ((), .inr (9, true))) => (131517103851 / 1000000000000)
  | .inr (.inl ((), .inr (10, false))) => (-1173322115127 / 1000000000000)
  | .inr (.inl ((), .inr (10, true))) => (131517103851 / 1000000000000)
  | .inr (.inl ((), .inr (11, false))) => (-1173322115127 / 1000000000000)
  | .inr (.inl ((), .inr (11, true))) => (131517103851 / 1000000000000)
  | .inr (.inl ((), .inr (12, false))) => (-256318688133 / 250000000000)
  | _ => 0

def certificate : UpperCertificate Row ℚ where
  multiplier := multipliers
  rowCap i := ((data.linearProblem.rows i).support (multipliers i)).getD 0
  residualBound := (190013 / 433169000000000000)

def bound : ℚ := (-3435571622809874784089 / 3414021473500000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : data.verifyTransportUpper certificate bound = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem payoff_pieces : ∀ h, (payout h).verifyPieces firstGrid.cell lastGrid.cell = true := by
  decide +kernel

theorem witness_gap :
    0 ≤ bound - (-DufetelleMath.Examples.ArchivedSPXPrimal.September1530.Fixings01Memory.lowLaw.price DufetelleMath.Examples.ArchivedSPXPrimal.September1530.Fixings01Memory.contract) ∧ bound - (-DufetelleMath.Examples.ArchivedSPXPrimal.September1530.Fixings01Memory.lowLaw.price DufetelleMath.Examples.ArchivedSPXPrimal.September1530.Fixings01Memory.contract) ≤ (1 / 100000 : ℚ) := by
  rw [DufetelleMath.Examples.ArchivedSPXPrimal.September1530.Fixings01Memory.low_price]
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
  | .inl ((), .inl false) => (-109934685111 / 1000000000000)
  | .inl ((), .inl true) => (9999894503 / 100000000000)
  | .inl ((), .inr (.inl (⟨1, _⟩, true))) => (5328752587 / 500000000000)
  | .inl ((), .inr (.inl (⟨4, _⟩, false))) => (466262338983 / 1000000000000)
  | .inl ((), .inr (.inl (⟨5, _⟩, true))) => (93252467797 / 1000000000000)
  | .inl ((), .inr (.inl (⟨11, _⟩, false))) => (12285475029 / 125000000000)
  | .inl ((), .inr (.inl (⟨12, _⟩, false))) => (43980243143 / 500000000000)
  | .inl ((), .inr (.inr (.inl ⟨0, _⟩))) => (-50206218759 / 500000000000)
  | .inl ((), .inr (.inr (.inl ⟨1, _⟩))) => (5328752587 / 500000000000)
  | .inl ((), .inr (.inr (.inl ⟨3, _⟩))) => (-27975740339 / 50000000000)
  | .inl ((), .inr (.inr (.inl ⟨4, _⟩))) => (93252467797 / 1000000000000)
  | .inl ((), .inr (.inr (.inl ⟨5, _⟩))) => (-275970705717 / 250000000000)
  | .inl ((), .inr (.inr (.inr ⟨0, _⟩))) => (11219366543 / 125000000000)
  | .inl ((), .inr (.inr (.inr ⟨1, _⟩))) => (83492215987 / 500000000000)
  | .inl ((), .inr (.inr (.inr ⟨2, _⟩))) => (399276852039 / 1000000000000)
  | .inl ((), .inr (.inr (.inr ⟨3, _⟩))) => (-799512274851 / 1000000000000)
  | .inl ((), .inr (.inr (.inr ⟨4, _⟩))) => (349756664911 / 500000000000)
  | .inl ((), .inr (.inr (.inr ⟨5, _⟩))) => (955551609129 / 1000000000000)
  | .inl ((), .inr (.inr (.inr ⟨6, _⟩))) => (74165606869 / 500000000000)
  | .inl ((), .inr (.inr (.inr ⟨9, _⟩))) => (9999894503 / 100000000000)
  | .inr (.inl (false, .inl (0, false))) => (1647607303847 / 1000000000000)
  | .inr (.inl (false, .inl (0, true))) => (1035147951573 / 1000000000000)
  | .inr (.inl (false, .inl (1, false))) => (1035147951573 / 1000000000000)
  | .inr (.inl (false, .inl (1, true))) => (2051451 / 2000000)
  | .inr (.inl (false, .inl (2, false))) => (2249871 / 2000000)
  | .inr (.inl (false, .inl (2, true))) => (1109634774709 / 1000000000000)
  | .inr (.inl (false, .inl (3, false))) => (1109634774709 / 1000000000000)
  | .inr (.inl (false, .inl (3, true))) => (1075207456191 / 1000000000000)
  | .inr (.inl (false, .inl (4, false))) => (1075207456191 / 1000000000000)
  | .inr (.inl (false, .inl (4, true))) => (263745351931 / 250000000000)
  | .inr (.inl (false, .inl (5, false))) => (1100307510897 / 1000000000000)
  | .inr (.inl (false, .inl (5, true))) => (273164287063 / 250000000000)
  | .inr (.inl (false, .inl (6, false))) => (273164287063 / 250000000000)
  | .inr (.inl (false, .inl (6, true))) => (1054405335023 / 1000000000000)
  | .inr (.inl (false, .inl (7, false))) => (1054405335023 / 1000000000000)
  | .inr (.inl (false, .inl (7, true))) => (1029122774439 / 1000000000000)
  | .inr (.inl (false, .inl (8, false))) => (1029122774439 / 1000000000000)
  | .inr (.inl (false, .inl (8, true))) => (2051451 / 2000000)
  | .inr (.inl (false, .inl (9, false))) => (2051451 / 2000000)
  | .inr (.inl (false, .inl (9, true))) => (2051451 / 2000000)
  | .inr (.inl (false, .inl (10, false))) => (2051451 / 2000000)
  | .inr (.inl (false, .inl (10, true))) => (2051451 / 2000000)
  | .inr (.inl (false, .inl (11, false))) => (2051451 / 2000000)
  | .inr (.inl (false, .inl (11, true))) => (2051451 / 2000000)
  | .inr (.inl (false, .inl (12, false))) => (2051451 / 2000000)
  | .inr (.inl (false, .inl (12, true))) => (2051451 / 2000000)
  | .inr (.inl (false, .inl (13, false))) => (2051451 / 2000000)
  | .inr (.inl (false, .inr (0, false))) => (-1647607303847 / 1000000000000)
  | .inr (.inl (false, .inr (0, true))) => (1670144106881 / 1000000000000)
  | .inr (.inl (false, .inr (1, false))) => (-1647607303847 / 1000000000000)
  | .inr (.inl (false, .inr (1, true))) => (1670144106881 / 1000000000000)
  | .inr (.inl (false, .inr (2, false))) => (-1647607303847 / 1000000000000)
  | .inr (.inl (false, .inr (2, true))) => (1670144106881 / 1000000000000)
  | .inr (.inl (false, .inr (3, false))) => (-1647607303847 / 1000000000000)
  | .inr (.inl (false, .inr (3, true))) => (1670144106881 / 1000000000000)
  | .inr (.inl (false, .inr (4, false))) => (-1089816940141 / 1000000000000)
  | .inr (.inl (false, .inr (4, true))) => (275970705717 / 250000000000)
  | .inr (.inl (false, .inr (5, false))) => (-1089816940141 / 1000000000000)
  | .inr (.inl (false, .inr (5, true))) => (275970705717 / 250000000000)
  | .inr (.inl (false, .inr (6, false))) => (-1089816940141 / 1000000000000)
  | .inr (.inl (false, .inr (6, true))) => (275970705717 / 250000000000)
  | .inr (.inl (false, .inr (11, false))) => (-24306033 / 15625000000)
  | .inr (.inl (false, .inr (11, true))) => (1715144797 / 1000000000000)
  | .inr (.inl (false, .inr (12, false))) => (-6824081 / 625000000)
  | .inr (.inl (false, .inr (12, true))) => (1504807343 / 125000000000)
  | .inr (.inl (true, .inl (0, false))) => (106072185111 / 1000000000000)
  | .inr (.inl (true, .inl (0, true))) => (-213365215909 / 250000000000)
  | .inr (.inl (true, .inl (1, false))) => (-213365215909 / 250000000000)
  | .inr (.inl (true, .inl (1, true))) => (-1733979 / 2000000)
  | .inr (.inl (true, .inl (2, false))) => (-1932399 / 2000000)
  | .inr (.inl (true, .inl (2, true))) => (-1932399 / 2000000)
  | .inr (.inl (true, .inl (3, false))) => (-1932399 / 2000000)
  | .inr (.inl (true, .inl (3, true))) => (-1932399 / 2000000)
  | .inr (.inl (true, .inl (4, false))) => (-1932399 / 2000000)
  | .inr (.inl (true, .inl (4, true))) => (-1932399 / 2000000)
  | .inr (.inl (true, .inl (5, false))) => (-1011525603173 / 1000000000000)
  | .inr (.inl (true, .inl (5, true))) => (-1011983664361 / 1000000000000)
  | .inr (.inl (true, .inl (6, false))) => (-1011983664361 / 1000000000000)
  | .inr (.inl (true, .inl (6, true))) => (-1014273970301 / 1000000000000)
  | .inr (.inl (true, .inl (7, false))) => (-1014273970301 / 1000000000000)
  | .inr (.inl (true, .inl (7, true))) => (-1016564276241 / 1000000000000)
  | .inr (.inl (true, .inl (8, false))) => (-1016564276241 / 1000000000000)
  | .inr (.inl (true, .inl (8, true))) => (-1018854582181 / 1000000000000)
  | .inr (.inl (true, .inl (9, false))) => (-1018854582181 / 1000000000000)
  | .inr (.inl (true, .inl (9, true))) => (-25528622203 / 25000000000)
  | .inr (.inl (true, .inl (10, false))) => (-25528622203 / 25000000000)
  | .inr (.inl (true, .inl (10, true))) => (-51171759703 / 50000000000)
  | .inr (.inl (true, .inl (11, false))) => (-51171759703 / 50000000000)
  | .inr (.inl (true, .inl (11, true))) => (-2051451 / 2000000)
  | .inr (.inl (true, .inl (12, false))) => (-2051451 / 2000000)
  | .inr (.inl (true, .inl (12, true))) => (-2051451 / 2000000)
  | .inr (.inl (true, .inl (13, false))) => (-2051451 / 2000000)
  | .inr (.inl (true, .inr (0, false))) => (-106072185111 / 1000000000000)
  | .inr (.inl (true, .inr (0, true))) => (11219366543 / 125000000000)
  | .inr (.inl (true, .inr (1, false))) => (-51801 / 2000000)
  | .inr (.inl (true, .inr (2, false))) => (-51801 / 2000000)
  | .inr (.inl (true, .inr (3, false))) => (-51801 / 2000000)
  | .inr (.inl (true, .inr (4, false))) => (-135947685111 / 1000000000000)
  | .inr (.inl (true, .inr (4, true))) => (9999894503 / 100000000000)
  | .inr (.inl (true, .inr (5, false))) => (-135947685111 / 1000000000000)
  | .inr (.inl (true, .inr (5, true))) => (9999894503 / 100000000000)
  | .inr (.inl (true, .inr (6, false))) => (-135947685111 / 1000000000000)
  | .inr (.inl (true, .inr (6, true))) => (9999894503 / 100000000000)
  | .inr (.inl (true, .inr (7, false))) => (-109934685111 / 1000000000000)
  | .inr (.inl (true, .inr (7, true))) => (9999894503 / 100000000000)
  | .inr (.inl (true, .inr (8, false))) => (-109934685111 / 1000000000000)
  | .inr (.inl (true, .inr (8, true))) => (9999894503 / 100000000000)
  | .inr (.inl (true, .inr (9, false))) => (-109934685111 / 1000000000000)
  | .inr (.inl (true, .inr (9, true))) => (9999894503 / 100000000000)
  | .inr (.inl (true, .inr (10, false))) => (-109934685111 / 1000000000000)
  | .inr (.inl (true, .inr (10, true))) => (9999894503 / 100000000000)
  | _ => 0

def certificate : UpperCertificate Row ℚ where
  multiplier := multipliers
  rowCap i := ((data.linearProblem.rows i).support (multipliers i)).getD 0
  residualBound := (1072323 / 866965000000000000)

def bound : ℚ := (421770727634597019081 / 34140214735000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : data.verifyTransportUpper certificate bound = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem payoff_pieces : ∀ h, (payout h).verifyPieces firstGrid.cell lastGrid.cell = true := by
  decide +kernel

theorem witness_gap :
    0 ≤ bound - (DufetelleMath.Examples.ArchivedSPXPrimal.September1530.Fixings01Memory.pairLeft.price DufetelleMath.Examples.ArchivedSPXPrimal.September1530.Fixings01Memory.contract - DufetelleMath.Examples.ArchivedSPXPrimal.September1530.Fixings01Memory.pairRight.price DufetelleMath.Examples.ArchivedSPXPrimal.September1530.Fixings01Memory.contract) ∧ bound - (DufetelleMath.Examples.ArchivedSPXPrimal.September1530.Fixings01Memory.pairLeft.price DufetelleMath.Examples.ArchivedSPXPrimal.September1530.Fixings01Memory.contract - DufetelleMath.Examples.ArchivedSPXPrimal.September1530.Fixings01Memory.pairRight.price DufetelleMath.Examples.ArchivedSPXPrimal.September1530.Fixings01Memory.contract) ≤ (1 / 100000 : ℚ) := by
  rw [DufetelleMath.Examples.ArchivedSPXPrimal.September1530.Fixings01Memory.price_gap]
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
  | .inl ((), .inl false) => (258921 / 250000)
  | .inl ((), .inr (.inr (.inl ⟨5, _⟩))) => (-204919 / 200000)
  | .inl ((), .inr (.inr (.inr ⟨0, _⟩))) => (1031169 / 100000)
  | .inl ((), .inr (.inr (.inr ⟨1, _⟩))) => (-15870799 / 1000000)
  | .inl ((), .inr (.inr (.inr ⟨2, _⟩))) => (2267257 / 500000)
  | .inl ((), .inr (.inr (.inr ⟨6, _⟩))) => (185197 / 500000)
  | .inl ((), .inr (.inr (.inr ⟨7, _⟩))) => (654201 / 1000000)
  | .inr (.inl ((), .inl (2, false))) => (14126738081 / 100000000000)
  | .inr (.inl ((), .inl (2, true))) => (65954798389 / 500000000000)
  | .inr (.inl ((), .inl (3, false))) => (65954798389 / 500000000000)
  | .inr (.inl ((), .inl (3, true))) => (108515136697 / 1000000000000)
  | .inr (.inl ((), .inl (4, false))) => (108515136697 / 1000000000000)
  | .inr (.inl ((), .inl (4, true))) => (85120676617 / 1000000000000)
  | .inr (.inl ((), .inl (5, false))) => (85120676617 / 1000000000000)
  | .inr (.inl ((), .inl (5, true))) => (7715777067 / 125000000000)
  | .inr (.inl ((), .inl (6, false))) => (7715777067 / 125000000000)
  | .inr (.inl ((), .inl (6, true))) => (7666351291 / 200000000000)
  | .inr (.inl ((), .inl (7, false))) => (7666351291 / 200000000000)
  | .inr (.inl ((), .inl (7, true))) => (119498371 / 8000000000)
  | .inr (.inl ((), .inl (8, false))) => (119498371 / 8000000000)
  | .inr (.inl ((), .inr (0, true))) => (204919 / 200000)
  | .inr (.inl ((), .inr (1, true))) => (204919 / 200000)
  | .inr (.inl ((), .inr (2, true))) => (204919 / 200000)
  | .inr (.inl ((), .inr (3, true))) => (204919 / 200000)
  | .inr (.inl ((), .inr (4, true))) => (204919 / 200000)
  | .inr (.inl ((), .inr (5, true))) => (204919 / 200000)
  | .inr (.inl ((), .inr (6, false))) => (258921 / 250000)
  | .inr (.inl ((), .inr (7, false))) => (258921 / 250000)
  | .inr (.inl ((), .inr (8, false))) => (258921 / 250000)
  | .inr (.inl ((), .inr (9, false))) => (258921 / 250000)
  | .inr (.inl ((), .inr (10, false))) => (258921 / 250000)
  | .inr (.inl ((), .inr (11, false))) => (258921 / 250000)
  | _ => 0

def certificate : UpperCertificate Row ℚ where
  multiplier := multipliers
  rowCap i := ((data.linearProblem.rows i).support (multipliers i)).getD 0
  residualBound := (17977 / 36081000000000000)

def bound : ℚ := (626361551994029723 / 595336500000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : data.verifyTransportUpper certificate bound = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem payoff_pieces : ∀ h, (payout h).verifyPieces firstGrid.cell lastGrid.cell = true := by
  decide +kernel

theorem witness_gap :
    0 ≤ bound - (DufetelleMath.Examples.ArchivedSPXPrimal.September1530.Fixings02Autocall.highLaw.price DufetelleMath.Examples.ArchivedSPXPrimal.September1530.Fixings02Autocall.contract) ∧ bound - (DufetelleMath.Examples.ArchivedSPXPrimal.September1530.Fixings02Autocall.highLaw.price DufetelleMath.Examples.ArchivedSPXPrimal.September1530.Fixings02Autocall.contract) ≤ (1 / 100000 : ℚ) := by
  rw [DufetelleMath.Examples.ArchivedSPXPrimal.September1530.Fixings02Autocall.high_price]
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
  | .inl ((), .inl false) => (-258921 / 250000)
  | .inl ((), .inr (.inl (⟨5, _⟩, false))) => (174137344103 / 125000000000)
  | .inl ((), .inr (.inr (.inl ⟨4, _⟩))) => (174137344103 / 125000000000)
  | .inl ((), .inr (.inr (.inl ⟨5, _⟩))) => (-174137344103 / 125000000000)
  | .inl ((), .inr (.inr (.inr ⟨1, _⟩))) => (-3207928909091 / 500000000000)
  | .inl ((), .inr (.inr (.inr ⟨2, _⟩))) => (7399885090909 / 1000000000000)
  | .inr (.inl ((), .inl (0, false))) => (133461 / 125000)
  | .inr (.inl ((), .inl (0, true))) => (191428909091 / 1000000000000)
  | .inr (.inl ((), .inl (1, false))) => (191428909091 / 1000000000000)
  | .inr (.inl ((), .inl (1, true))) => (44487 / 250000)
  | .inr (.inl ((), .inr (0, false))) => (-133461 / 125000)
  | .inr (.inl ((), .inr (1, false))) => (-133461 / 125000)
  | .inr (.inl ((), .inr (2, false))) => (-133461 / 125000)
  | .inr (.inl ((), .inr (3, false))) => (-133461 / 125000)
  | .inr (.inl ((), .inr (4, false))) => (-133461 / 125000)
  | .inr (.inl ((), .inr (5, false))) => (-133461 / 125000)
  | .inr (.inl ((), .inr (6, false))) => (-258921 / 250000)
  | .inr (.inl ((), .inr (7, false))) => (-258921 / 250000)
  | .inr (.inl ((), .inr (8, false))) => (-258921 / 250000)
  | .inr (.inl ((), .inr (9, false))) => (-258921 / 250000)
  | .inr (.inl ((), .inr (10, false))) => (-258921 / 250000)
  | .inr (.inl ((), .inr (11, false))) => (-258921 / 250000)
  | _ => 0

def certificate : UpperCertificate Row ℚ where
  multiplier := multipliers
  rowCap i := ((data.linearProblem.rows i).support (multipliers i)).getD 0
  residualBound := (54373 / 216486000000000000)

def bound : ℚ := (-21220423074252828203 / 20853976110000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : data.verifyTransportUpper certificate bound = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem payoff_pieces : ∀ h, (payout h).verifyPieces firstGrid.cell lastGrid.cell = true := by
  decide +kernel

theorem witness_gap :
    0 ≤ bound - (-DufetelleMath.Examples.ArchivedSPXPrimal.September1530.Fixings02Autocall.lowLaw.price DufetelleMath.Examples.ArchivedSPXPrimal.September1530.Fixings02Autocall.contract) ∧ bound - (-DufetelleMath.Examples.ArchivedSPXPrimal.September1530.Fixings02Autocall.lowLaw.price DufetelleMath.Examples.ArchivedSPXPrimal.September1530.Fixings02Autocall.contract) ≤ (1 / 100000 : ℚ) := by
  rw [DufetelleMath.Examples.ArchivedSPXPrimal.September1530.Fixings02Autocall.low_price]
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
  | .inl ((), .inr (.inl (⟨5, _⟩, false))) => (202628500949 / 200000000000)
  | .inl ((), .inr (.inr (.inl ⟨4, _⟩))) => (202628500949 / 200000000000)
  | .inl ((), .inr (.inr (.inl ⟨5, _⟩))) => (-2410461232017 / 1000000000000)
  | .inl ((), .inr (.inr (.inr ⟨0, _⟩))) => (82658290909 / 200000000000)
  | .inl ((), .inr (.inr (.inr ⟨1, _⟩))) => (-826582909091 / 1000000000000)
  | .inl ((), .inr (.inr (.inr ⟨2, _⟩))) => (206645727273 / 500000000000)
  | .inl ((), .inr (.inr (.inr ⟨6, _⟩))) => (1397318727273 / 1000000000000)
  | .inr (.inl (false, .inl (0, false))) => (701856409091 / 500000000000)
  | .inr (.inl (false, .inl (0, true))) => (258921 / 250000)
  | .inr (.inl (false, .inl (1, false))) => (258921 / 250000)
  | .inr (.inl (false, .inl (1, true))) => (258921 / 250000)
  | .inr (.inl (false, .inl (2, false))) => (603985009091 / 500000000000)
  | .inr (.inl (false, .inl (2, true))) => (1195208090909 / 1000000000000)
  | .inr (.inl (false, .inl (3, false))) => (1195208090909 / 1000000000000)
  | .inr (.inl (false, .inl (3, true))) => (1163303272727 / 1000000000000)
  | .inr (.inl (false, .inl (4, false))) => (1163303272727 / 1000000000000)
  | .inr (.inl (false, .inl (4, true))) => (226279690909 / 200000000000)
  | .inr (.inl (false, .inl (5, false))) => (226279690909 / 200000000000)
  | .inr (.inl (false, .inl (5, true))) => (274873409091 / 250000000000)
  | .inr (.inl (false, .inl (6, false))) => (274873409091 / 250000000000)
  | .inr (.inl (false, .inl (6, true))) => (533794409091 / 500000000000)
  | .inr (.inl (false, .inl (7, false))) => (533794409091 / 500000000000)
  | .inr (.inl (false, .inl (7, true))) => (258921 / 250000)
  | .inr (.inl (false, .inl (8, false))) => (258921 / 250000)
  | .inr (.inl (false, .inl (8, true))) => (258921 / 250000)
  | .inr (.inl (false, .inl (9, false))) => (258921 / 250000)
  | .inr (.inl (false, .inl (9, true))) => (258921 / 250000)
  | .inr (.inl (false, .inl (10, false))) => (258921 / 250000)
  | .inr (.inl (false, .inl (10, true))) => (258921 / 250000)
  | .inr (.inl (false, .inl (11, false))) => (258921 / 250000)
  | .inr (.inl (false, .inl (11, true))) => (258921 / 250000)
  | .inr (.inl (false, .inl (12, false))) => (258921 / 250000)
  | .inr (.inl (false, .inr (0, false))) => (-701856409091 / 500000000000)
  | .inr (.inl (false, .inr (0, true))) => (1397318727273 / 1000000000000)
  | .inr (.inl (false, .inr (1, false))) => (-701856409091 / 500000000000)
  | .inr (.inl (false, .inr (1, true))) => (1397318727273 / 1000000000000)
  | .inr (.inl (false, .inr (2, false))) => (-701856409091 / 500000000000)
  | .inr (.inl (false, .inr (2, true))) => (1397318727273 / 1000000000000)
  | .inr (.inl (false, .inr (3, false))) => (-701856409091 / 500000000000)
  | .inr (.inl (false, .inr (3, true))) => (1397318727273 / 1000000000000)
  | .inr (.inl (false, .inr (4, false))) => (-701856409091 / 500000000000)
  | .inr (.inl (false, .inr (4, true))) => (1397318727273 / 1000000000000)
  | .inr (.inl (false, .inr (5, false))) => (-701856409091 / 500000000000)
  | .inr (.inl (false, .inr (5, true))) => (1397318727273 / 1000000000000)
  | .inr (.inl (true, .inl (0, false))) => (8001 / 250000)
  | .inr (.inl (true, .inl (0, true))) => (-844255090909 / 1000000000000)
  | .inr (.inl (true, .inl (1, false))) => (-844255090909 / 1000000000000)
  | .inr (.inl (true, .inl (1, true))) => (-107217 / 125000)
  | .inr (.inl (true, .inl (2, false))) => (-515011009091 / 500000000000)
  | .inr (.inl (true, .inl (2, true))) => (-256561840909 / 250000000000)
  | .inr (.inl (true, .inl (3, false))) => (-256561840909 / 250000000000)
  | .inr (.inl (true, .inl (3, true))) => (-258921 / 250000)
  | .inr (.inl (true, .inl (4, false))) => (-258921 / 250000)
  | .inr (.inl (true, .inl (4, true))) => (-258921 / 250000)
  | .inr (.inl (true, .inl (5, false))) => (-258921 / 250000)
  | .inr (.inl (true, .inl (5, true))) => (-258921 / 250000)
  | .inr (.inl (true, .inl (6, false))) => (-258921 / 250000)
  | .inr (.inl (true, .inl (6, true))) => (-258921 / 250000)
  | .inr (.inl (true, .inl (7, false))) => (-258921 / 250000)
  | .inr (.inl (true, .inl (7, true))) => (-258921 / 250000)
  | .inr (.inl (true, .inl (8, false))) => (-258921 / 250000)
  | .inr (.inl (true, .inl (8, true))) => (-258921 / 250000)
  | .inr (.inl (true, .inl (9, false))) => (-258921 / 250000)
  | .inr (.inl (true, .inl (9, true))) => (-258921 / 250000)
  | .inr (.inl (true, .inl (10, false))) => (-258921 / 250000)
  | .inr (.inl (true, .inl (10, true))) => (-258921 / 250000)
  | .inr (.inl (true, .inl (11, false))) => (-258921 / 250000)
  | .inr (.inl (true, .inl (11, true))) => (-258921 / 250000)
  | .inr (.inl (true, .inl (12, false))) => (-258921 / 250000)
  | .inr (.inl (true, .inr (0, false))) => (-8001 / 250000)
  | .inr (.inl (true, .inr (1, false))) => (-8001 / 250000)
  | .inr (.inl (true, .inr (2, false))) => (-8001 / 250000)
  | .inr (.inl (true, .inr (3, false))) => (-8001 / 250000)
  | .inr (.inl (true, .inr (4, false))) => (-8001 / 250000)
  | .inr (.inl (true, .inr (5, false))) => (-8001 / 250000)
  | _ => 0

def certificate : UpperCertificate Row ℚ where
  multiplier := multipliers
  rowCap i := ((data.linearProblem.rows i).support (multipliers i)).getD 0
  residualBound := (1 / 1000000000000)

def bound : ℚ := (60641931987245248451 / 3128096416500000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : data.verifyTransportUpper certificate bound = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem payoff_pieces : ∀ h, (payout h).verifyPieces firstGrid.cell lastGrid.cell = true := by
  decide +kernel

theorem witness_gap :
    0 ≤ bound - (DufetelleMath.Examples.ArchivedSPXPrimal.September1530.Fixings02Autocall.pairLeft.price DufetelleMath.Examples.ArchivedSPXPrimal.September1530.Fixings02Autocall.contract - DufetelleMath.Examples.ArchivedSPXPrimal.September1530.Fixings02Autocall.pairRight.price DufetelleMath.Examples.ArchivedSPXPrimal.September1530.Fixings02Autocall.contract) ∧ bound - (DufetelleMath.Examples.ArchivedSPXPrimal.September1530.Fixings02Autocall.pairLeft.price DufetelleMath.Examples.ArchivedSPXPrimal.September1530.Fixings02Autocall.contract - DufetelleMath.Examples.ArchivedSPXPrimal.September1530.Fixings02Autocall.pairRight.price DufetelleMath.Examples.ArchivedSPXPrimal.September1530.Fixings02Autocall.contract) ≤ (1 / 100000 : ℚ) := by
  rw [DufetelleMath.Examples.ArchivedSPXPrimal.September1530.Fixings02Autocall.price_gap]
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
  | .inl ((), .inl false) => (2051451 / 2000000)
  | .inl ((), .inr (.inl (⟨4, _⟩, false))) => (14714047017 / 31250000000)
  | .inl ((), .inr (.inl (⟨5, _⟩, true))) => (94169900909 / 1000000000000)
  | .inl ((), .inr (.inr (.inl ⟨3, _⟩))) => (-141254851363 / 250000000000)
  | .inl ((), .inr (.inr (.inl ⟨4, _⟩))) => (94169900909 / 1000000000000)
  | .inl ((), .inr (.inr (.inl ⟨5, _⟩))) => (-141859023921 / 250000000000)
  | .inl ((), .inr (.inr (.inr ⟨0, _⟩))) => (971947921823 / 250000000000)
  | .inl ((), .inr (.inr (.inr ⟨1, _⟩))) => (-3118659448083 / 500000000000)
  | .inl ((), .inr (.inr (.inr ⟨2, _⟩))) => (3545063998981 / 1000000000000)
  | .inl ((), .inr (.inr (.inr ⟨3, _⟩))) => (-1113514885791 / 500000000000)
  | .inl ((), .inr (.inr (.inr ⟨4, _⟩))) => (464056885791 / 1000000000000)
  | .inl ((), .inr (.inr (.inr ⟨7, _⟩))) => (141859023921 / 250000000000)
  | .inr (.inl ((), .inl (1, true))) => (13315425231 / 250000000000)
  | .inr (.inl ((), .inl (2, false))) => (13315425231 / 250000000000)
  | .inr (.inl ((), .inl (2, true))) => (4438475077 / 50000000000)
  | .inr (.inl ((), .inl (3, false))) => (1502475613 / 31250000000)
  | .inr (.inl ((), .inl (3, true))) => (35123016347 / 1000000000000)
  | .inr (.inl ((), .inl (4, false))) => (35123016347 / 1000000000000)
  | .inr (.inl ((), .inl (4, true))) => (14240264959 / 250000000000)
  | .inr (.inl ((), .inl (5, false))) => (14240264959 / 250000000000)
  | .inr (.inl ((), .inl (5, true))) => (15605142677 / 250000000000)
  | .inr (.inl ((), .inl (6, false))) => (15605142677 / 250000000000)
  | .inr (.inl ((), .inl (6, true))) => (2429288113 / 62500000000)
  | .inr (.inl ((), .inl (7, false))) => (2429288113 / 62500000000)
  | .inr (.inl ((), .inl (7, true))) => (25912406539 / 1000000000000)
  | .inr (.inl ((), .inl (8, false))) => (25912406539 / 1000000000000)
  | .inr (.inl ((), .inl (8, true))) => (12956203269 / 1000000000000)
  | .inr (.inl ((), .inl (9, false))) => (12956203269 / 1000000000000)
  | .inr (.inl ((), .inr (0, true))) => (1038285600227 / 1000000000000)
  | .inr (.inl ((), .inr (1, true))) => (1038285600227 / 1000000000000)
  | .inr (.inl ((), .inr (2, true))) => (1038285600227 / 1000000000000)
  | .inr (.inl ((), .inr (3, true))) => (1038285600227 / 1000000000000)
  | .inr (.inl ((), .inr (4, false))) => (452148149611 / 1000000000000)
  | .inr (.inl ((), .inr (4, true))) => (141859023921 / 250000000000)
  | .inr (.inl ((), .inr (5, false))) => (452148149611 / 1000000000000)
  | .inr (.inl ((), .inr (5, true))) => (141859023921 / 250000000000)
  | .inr (.inl ((), .inr (6, false))) => (452148149611 / 1000000000000)
  | .inr (.inl ((), .inr (6, true))) => (141859023921 / 250000000000)
  | .inr (.inl ((), .inr (7, false))) => (2051451 / 2000000)
  | .inr (.inl ((), .inr (8, false))) => (2051451 / 2000000)
  | .inr (.inl ((), .inr (9, false))) => (2051451 / 2000000)
  | .inr (.inl ((), .inr (10, false))) => (2051451 / 2000000)
  | .inr (.inl ((), .inr (11, false))) => (2051451 / 2000000)
  | .inr (.inl ((), .inr (12, false))) => (2051451 / 2000000)
  | _ => 0

def certificate : UpperCertificate Row ℚ where
  multiplier := multipliers
  rowCap i := ((data.linearProblem.rows i).support (multipliers i)).getD 0
  residualBound := (1 / 1000000000000)

def bound : ℚ := (12921799187878995466307 / 12512385666000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : data.verifyTransportUpper certificate bound = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem payoff_pieces : ∀ h, (payout h).verifyPieces firstGrid.cell lastGrid.cell = true := by
  decide +kernel

theorem witness_gap :
    0 ≤ bound - (DufetelleMath.Examples.ArchivedSPXPrimal.September1530.Fixings02Memory.highLaw.price DufetelleMath.Examples.ArchivedSPXPrimal.September1530.Fixings02Memory.contract) ∧ bound - (DufetelleMath.Examples.ArchivedSPXPrimal.September1530.Fixings02Memory.highLaw.price DufetelleMath.Examples.ArchivedSPXPrimal.September1530.Fixings02Memory.contract) ≤ (1 / 100000 : ℚ) := by
  rw [DufetelleMath.Examples.ArchivedSPXPrimal.September1530.Fixings02Memory.high_price]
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
  | .inl ((), .inl false) => (-587309674087 / 500000000000)
  | .inl ((), .inl true) => (66541085963 / 500000000000)
  | .inl ((), .inr (.inl (⟨5, _⟩, true))) => (901200984221 / 1000000000000)
  | .inl ((), .inr (.inl (⟨6, _⟩, false))) => (97539547723 / 100000000000)
  | .inl ((), .inr (.inr (.inl ⟨0, _⟩))) => (-66541085963 / 500000000000)
  | .inl ((), .inr (.inr (.inl ⟨3, _⟩))) => (-153623762459 / 200000000000)
  | .inl ((), .inr (.inr (.inl ⟨4, _⟩))) => (469149115363 / 250000000000)
  | .inl ((), .inr (.inr (.inl ⟨5, _⟩))) => (-97539547723 / 100000000000)
  | .inl ((), .inr (.inr (.inr ⟨0, _⟩))) => (19976493289 / 250000000000)
  | .inl ((), .inr (.inr (.inr ⟨1, _⟩))) => (-2877635139903 / 1000000000000)
  | .inl ((), .inr (.inr (.inr ⟨2, _⟩))) => (3914838611401 / 1000000000000)
  | .inl ((), .inr (.inr (.inr ⟨3, _⟩))) => (-1799338968443 / 1000000000000)
  | .inl ((), .inr (.inr (.inr ⟨4, _⟩))) => (416564199129 / 250000000000)
  | .inl ((), .inr (.inr (.inr ⟨10, _⟩))) => (66541085963 / 500000000000)
  | .inr (.inl ((), .inl (0, false))) => (583575924087 / 500000000000)
  | .inr (.inl ((), .inl (0, true))) => (86192704359 / 500000000000)
  | .inr (.inl ((), .inl (1, false))) => (86192704359 / 500000000000)
  | .inr (.inl ((), .inl (1, true))) => (4943 / 31250)
  | .inr (.inl ((), .inl (2, false))) => (14829 / 250000)
  | .inr (.inl ((), .inl (2, true))) => (14829 / 250000)
  | .inr (.inl ((), .inl (3, false))) => (14829 / 250000)
  | .inr (.inl ((), .inl (3, true))) => (14829 / 250000)
  | .inr (.inl ((), .inl (4, false))) => (14829 / 250000)
  | .inr (.inl ((), .inl (4, true))) => (14829 / 250000)
  | .inr (.inl ((), .inl (5, false))) => (14829 / 250000)
  | .inr (.inl ((), .inl (5, true))) => (21270549739 / 1000000000000)
  | .inr (.inl ((), .inl (6, false))) => (21270549739 / 1000000000000)
  | .inr (.inl ((), .inl (6, true))) => (142436717 / 7812500000)
  | .inr (.inl ((), .inl (7, false))) => (142436717 / 7812500000)
  | .inr (.inl ((), .inl (7, true))) => (7596624907 / 500000000000)
  | .inr (.inl ((), .inl (8, false))) => (7596624907 / 500000000000)
  | .inr (.inl ((), .inl (8, true))) => (12154599851 / 1000000000000)
  | .inr (.inl ((), .inl (9, false))) => (12154599851 / 1000000000000)
  | .inr (.inl ((), .inl (9, true))) => (142436717 / 15625000000)
  | .inr (.inl ((), .inl (10, false))) => (142436717 / 15625000000)
  | .inr (.inl ((), .inl (10, true))) => (243091997 / 40000000000)
  | .inr (.inl ((), .inl (11, false))) => (243091997 / 40000000000)
  | .inr (.inl ((), .inl (11, true))) => (3038649963 / 1000000000000)
  | .inr (.inl ((), .inl (12, false))) => (3038649963 / 1000000000000)
  | .inr (.inl ((), .inr (0, false))) => (-583575924087 / 500000000000)
  | .inr (.inl ((), .inr (0, true))) => (66541085963 / 500000000000)
  | .inr (.inl ((), .inr (1, false))) => (-261979 / 250000)
  | .inr (.inl ((), .inr (2, false))) => (-261979 / 250000)
  | .inr (.inl ((), .inr (3, false))) => (-261979 / 250000)
  | .inr (.inl ((), .inr (4, false))) => (-261979 / 250000)
  | .inr (.inl ((), .inr (5, false))) => (-598513674087 / 500000000000)
  | .inr (.inl ((), .inr (5, true))) => (66541085963 / 500000000000)
  | .inr (.inl ((), .inr (6, false))) => (-598513674087 / 500000000000)
  | .inr (.inl ((), .inr (6, true))) => (66541085963 / 500000000000)
  | .inr (.inl ((), .inr (7, false))) => (-587309674087 / 500000000000)
  | .inr (.inl ((), .inr (7, true))) => (66541085963 / 500000000000)
  | .inr (.inl ((), .inr (8, false))) => (-587309674087 / 500000000000)
  | .inr (.inl ((), .inr (8, true))) => (66541085963 / 500000000000)
  | .inr (.inl ((), .inr (9, false))) => (-587309674087 / 500000000000)
  | .inr (.inl ((), .inr (9, true))) => (66541085963 / 500000000000)
  | .inr (.inl ((), .inr (10, false))) => (-587309674087 / 500000000000)
  | .inr (.inl ((), .inr (10, true))) => (66541085963 / 500000000000)
  | .inr (.inl ((), .inr (11, false))) => (-587309674087 / 500000000000)
  | .inr (.inl ((), .inr (11, true))) => (66541085963 / 500000000000)
  | .inr (.inl ((), .inr (12, false))) => (-587309674087 / 500000000000)
  | .inr (.inl ((), .inr (12, true))) => (66541085963 / 500000000000)
  | _ => 0

def certificate : UpperCertificate Row ℚ where
  multiplier := multipliers
  rowCap i := ((data.linearProblem.rows i).support (multipliers i)).getD 0
  residualBound := (1 / 1000000000000)

def bound : ℚ := (-12508807031930274835381 / 12512385666000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : data.verifyTransportUpper certificate bound = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem payoff_pieces : ∀ h, (payout h).verifyPieces firstGrid.cell lastGrid.cell = true := by
  decide +kernel

theorem witness_gap :
    0 ≤ bound - (-DufetelleMath.Examples.ArchivedSPXPrimal.September1530.Fixings02Memory.lowLaw.price DufetelleMath.Examples.ArchivedSPXPrimal.September1530.Fixings02Memory.contract) ∧ bound - (-DufetelleMath.Examples.ArchivedSPXPrimal.September1530.Fixings02Memory.lowLaw.price DufetelleMath.Examples.ArchivedSPXPrimal.September1530.Fixings02Memory.contract) ≤ (1 / 100000 : ℚ) := by
  rw [DufetelleMath.Examples.ArchivedSPXPrimal.September1530.Fixings02Memory.low_price]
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
  | .inl ((), .inl false) => (-4824448871 / 50000000000)
  | .inl ((), .inl true) => (10780299891 / 125000000000)
  | .inl ((), .inr (.inl (⟨1, _⟩, true))) => (8941482097 / 500000000000)
  | .inl ((), .inr (.inl (⟨4, _⟩, false))) => (13870382051 / 62500000000)
  | .inl ((), .inr (.inl (⟨5, _⟩, true))) => (44385222563 / 1000000000000)
  | .inl ((), .inr (.inl (⟨6, _⟩, false))) => (180574412801 / 250000000000)
  | .inl ((), .inr (.inl (⟨12, _⟩, false))) => (83720588871 / 1000000000000)
  | .inl ((), .inr (.inr (.inl ⟨0, _⟩))) => (-18586652107 / 200000000000)
  | .inl ((), .inr (.inr (.inl ⟨1, _⟩))) => (8941482097 / 500000000000)
  | .inl ((), .inr (.inr (.inl ⟨3, _⟩))) => (-266311335379 / 1000000000000)
  | .inl ((), .inr (.inr (.inl ⟨4, _⟩))) => (766682873767 / 1000000000000)
  | .inl ((), .inr (.inr (.inl ⟨5, _⟩))) => (-171848528519 / 100000000000)
  | .inl ((), .inr (.inr (.inr ⟨0, _⟩))) => (395379169543 / 1000000000000)
  | .inl ((), .inr (.inr (.inr ⟨1, _⟩))) => (-133123641119 / 500000000000)
  | .inl ((), .inr (.inr (.inr ⟨2, _⟩))) => (254086920979 / 1000000000000)
  | .inl ((), .inr (.inr (.inr ⟨3, _⟩))) => (-473293093287 / 1000000000000)
  | .inl ((), .inr (.inr (.inr ⟨4, _⟩))) => (39441091107 / 500000000000)
  | .inl ((), .inr (.inr (.inr ⟨5, _⟩))) => (38521063993 / 125000000000)
  | .inl ((), .inr (.inr (.inr ⟨6, _⟩))) => (498093816993 / 500000000000)
  | .inl ((), .inr (.inr (.inr ⟨10, _⟩))) => (10780299891 / 125000000000)
  | .inr (.inl (false, .inl (0, false))) => (1310972763977 / 1000000000000)
  | .inr (.inl (false, .inl (0, true))) => (2051451 / 2000000)
  | .inr (.inl (false, .inl (1, false))) => (2051451 / 2000000)
  | .inr (.inl (false, .inl (1, true))) => (2051451 / 2000000)
  | .inr (.inl (false, .inl (2, false))) => (560098540277 / 500000000000)
  | .inr (.inl (false, .inl (2, true))) => (554898344879 / 500000000000)
  | .inr (.inl (false, .inl (3, false))) => (554898344879 / 500000000000)
  | .inr (.inl (false, .inl (3, true))) => (543525425903 / 500000000000)
  | .inr (.inl (false, .inl (4, false))) => (543525425903 / 500000000000)
  | .inr (.inl (false, .inl (4, true))) => (213770836289 / 200000000000)
  | .inr (.inl (false, .inl (5, false))) => (1113992209253 / 1000000000000)
  | .inr (.inl (false, .inl (5, true))) => (1108035766407 / 1000000000000)
  | .inr (.inl (false, .inl (6, false))) => (1108035766407 / 1000000000000)
  | .inr (.inl (false, .inl (6, true))) => (1078253552179 / 1000000000000)
  | .inr (.inl (false, .inl (7, false))) => (1078253552179 / 1000000000000)
  | .inr (.inl (false, .inl (7, true))) => (32764729311 / 31250000000)
  | .inr (.inl (false, .inl (8, false))) => (32764729311 / 31250000000)
  | .inr (.inl (false, .inl (8, true))) => (2051451 / 2000000)
  | .inr (.inl (false, .inl (9, false))) => (2051451 / 2000000)
  | .inr (.inl (false, .inl (9, true))) => (2051451 / 2000000)
  | .inr (.inl (false, .inl (10, false))) => (2051451 / 2000000)
  | .inr (.inl (false, .inl (10, true))) => (2051451 / 2000000)
  | .inr (.inl (false, .inl (11, false))) => (2051451 / 2000000)
  | .inr (.inl (false, .inl (11, true))) => (2051451 / 2000000)
  | .inr (.inl (false, .inl (12, false))) => (2051451 / 2000000)
  | .inr (.inl (false, .inl (12, true))) => (2051451 / 2000000)
  | .inr (.inl (false, .inl (13, false))) => (2051451 / 2000000)
  | .inr (.inl (false, .inr (0, false))) => (-1310972763977 / 1000000000000)
  | .inr (.inl (false, .inr (0, true))) => (130435614593 / 100000000000)
  | .inr (.inl (false, .inr (1, false))) => (-1310972763977 / 1000000000000)
  | .inr (.inl (false, .inr (1, true))) => (130435614593 / 100000000000)
  | .inr (.inl (false, .inr (2, false))) => (-1310972763977 / 1000000000000)
  | .inr (.inl (false, .inr (2, true))) => (130435614593 / 100000000000)
  | .inr (.inl (false, .inr (3, false))) => (-1310972763977 / 1000000000000)
  | .inr (.inl (false, .inr (3, true))) => (130435614593 / 100000000000)
  | .inr (.inl (false, .inr (4, false))) => (-1001154707823 / 1000000000000)
  | .inr (.inl (false, .inr (4, true))) => (498093816993 / 500000000000)
  | .inr (.inl (false, .inr (5, false))) => (-1001154707823 / 1000000000000)
  | .inr (.inl (false, .inr (5, true))) => (498093816993 / 500000000000)
  | .inr (.inl (false, .inr (6, false))) => (-1001154707823 / 1000000000000)
  | .inr (.inl (false, .inr (6, true))) => (498093816993 / 500000000000)
  | .inr (.inl (false, .inr (12, false))) => (-2245627967 / 1000000000000)
  | .inr (.inl (false, .inr (12, true))) => (1260905129 / 500000000000)
  | .inr (.inl (true, .inl (0, false))) => (4451073871 / 50000000000)
  | .inr (.inl (true, .inl (0, true))) => (-854068590909 / 1000000000000)
  | .inr (.inl (true, .inl (1, false))) => (-854068590909 / 1000000000000)
  | .inr (.inl (true, .inl (1, true))) => (-1735099 / 2000000)
  | .inr (.inl (true, .inl (2, false))) => (-481010540277 / 500000000000)
  | .inr (.inl (true, .inl (2, true))) => (-192121592497 / 200000000000)
  | .inr (.inl (true, .inl (3, false))) => (-192121592497 / 200000000000)
  | .inr (.inl (true, .inl (3, true))) => (-1932819 / 2000000)
  | .inr (.inl (true, .inl (4, false))) => (-1932819 / 2000000)
  | .inr (.inl (true, .inl (4, true))) => (-1932819 / 2000000)
  | .inr (.inl (true, .inl (5, false))) => (-7902715061 / 7812500000)
  | .inr (.inl (true, .inl (5, true))) => (-1011941360369 / 1000000000000)
  | .inr (.inl (true, .inl (6, false))) => (-1011941360369 / 1000000000000)
  | .inr (.inl (true, .inl (6, true))) => (-1013910523173 / 1000000000000)
  | .inr (.inl (true, .inl (7, false))) => (-1013910523173 / 1000000000000)
  | .inr (.inl (true, .inl (7, true))) => (-507939842989 / 500000000000)
  | .inr (.inl (true, .inl (8, false))) => (-507939842989 / 500000000000)
  | .inr (.inl (true, .inl (8, true))) => (-508924424391 / 500000000000)
  | .inr (.inl (true, .inl (9, false))) => (-508924424391 / 500000000000)
  | .inr (.inl (true, .inl (9, true))) => (-1019818011587 / 1000000000000)
  | .inr (.inl (true, .inl (10, false))) => (-1019818011587 / 1000000000000)
  | .inr (.inl (true, .inl (10, true))) => (-1021787174391 / 1000000000000)
  | .inr (.inl (true, .inl (11, false))) => (-1021787174391 / 1000000000000)
  | .inr (.inl (true, .inl (11, true))) => (-255939084299 / 250000000000)
  | .inr (.inl (true, .inl (12, false))) => (-255939084299 / 250000000000)
  | .inr (.inl (true, .inl (12, true))) => (-2051451 / 2000000)
  | .inr (.inl (true, .inl (13, false))) => (-2051451 / 2000000)
  | .inr (.inl (true, .inr (0, false))) => (-4451073871 / 50000000000)
  | .inr (.inl (true, .inr (0, true))) => (75050296341 / 1000000000000)
  | .inr (.inl (true, .inr (1, false))) => (-44381 / 2000000)
  | .inr (.inl (true, .inr (2, false))) => (-44381 / 2000000)
  | .inr (.inl (true, .inr (3, false))) => (-44381 / 2000000)
  | .inr (.inl (true, .inr (4, false))) => (-5944848871 / 50000000000)
  | .inr (.inl (true, .inr (4, true))) => (10780299891 / 125000000000)
  | .inr (.inl (true, .inr (5, false))) => (-5944848871 / 50000000000)
  | .inr (.inl (true, .inr (5, true))) => (10780299891 / 125000000000)
  | .inr (.inl (true, .inr (6, false))) => (-5944848871 / 50000000000)
  | .inr (.inl (true, .inr (6, true))) => (10780299891 / 125000000000)
  | .inr (.inl (true, .inr (7, false))) => (-4824448871 / 50000000000)
  | .inr (.inl (true, .inr (7, true))) => (10780299891 / 125000000000)
  | .inr (.inl (true, .inr (8, false))) => (-4824448871 / 50000000000)
  | .inr (.inl (true, .inr (8, true))) => (10780299891 / 125000000000)
  | .inr (.inl (true, .inr (9, false))) => (-4824448871 / 50000000000)
  | .inr (.inl (true, .inr (9, true))) => (10780299891 / 125000000000)
  | .inr (.inl (true, .inr (10, false))) => (-4824448871 / 50000000000)
  | .inr (.inl (true, .inr (10, true))) => (10780299891 / 125000000000)
  | .inr (.inl (true, .inr (11, false))) => (-4824448871 / 50000000000)
  | .inr (.inl (true, .inr (11, true))) => (10780299891 / 125000000000)
  | _ => 0

def certificate : UpperCertificate Row ℚ where
  multiplier := multipliers
  rowCap i := ((data.linearProblem.rows i).support (multipliers i)).getD 0
  residualBound := (43987 / 27060750000000000)

def bound : ℚ := (17915902964842489697 / 938428924950000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : data.verifyTransportUpper certificate bound = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem payoff_pieces : ∀ h, (payout h).verifyPieces firstGrid.cell lastGrid.cell = true := by
  decide +kernel

theorem witness_gap :
    0 ≤ bound - (DufetelleMath.Examples.ArchivedSPXPrimal.September1530.Fixings02Memory.pairLeft.price DufetelleMath.Examples.ArchivedSPXPrimal.September1530.Fixings02Memory.contract - DufetelleMath.Examples.ArchivedSPXPrimal.September1530.Fixings02Memory.pairRight.price DufetelleMath.Examples.ArchivedSPXPrimal.September1530.Fixings02Memory.contract) ∧ bound - (DufetelleMath.Examples.ArchivedSPXPrimal.September1530.Fixings02Memory.pairLeft.price DufetelleMath.Examples.ArchivedSPXPrimal.September1530.Fixings02Memory.contract - DufetelleMath.Examples.ArchivedSPXPrimal.September1530.Fixings02Memory.pairRight.price DufetelleMath.Examples.ArchivedSPXPrimal.September1530.Fixings02Memory.contract) ≤ (1 / 100000 : ℚ) := by
  rw [DufetelleMath.Examples.ArchivedSPXPrimal.September1530.Fixings02Memory.price_gap]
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
  | .inl ((), .inl false) => (258921 / 250000)
  | .inl ((), .inr (.inr (.inl ⟨0, _⟩))) => (-440998142513 / 1000000000000)
  | .inl ((), .inr (.inr (.inl ⟨5, _⟩))) => (-158427570693 / 250000000000)
  | .inl ((), .inr (.inr (.inr ⟨0, _⟩))) => (6759576349571 / 1000000000000)
  | .inl ((), .inr (.inr (.inr ⟨1, _⟩))) => (-10350601285281 / 1000000000000)
  | .inl ((), .inr (.inr (.inr ⟨2, _⟩))) => (2957314652937 / 1000000000000)
  | .inl ((), .inr (.inr (.inr ⟨7, _⟩))) => (158427570693 / 250000000000)
  | .inr (.inl ((), .inl (2, false))) => (22958080369 / 250000000000)
  | .inr (.inl ((), .inl (2, true))) => (86092801383 / 1000000000000)
  | .inr (.inl ((), .inl (3, false))) => (86092801383 / 1000000000000)
  | .inr (.inl ((), .inl (3, true))) => (71744001153 / 1000000000000)
  | .inr (.inl ((), .inl (4, false))) => (71744001153 / 1000000000000)
  | .inr (.inl ((), .inl (4, true))) => (28697600461 / 500000000000)
  | .inr (.inl ((), .inl (5, false))) => (28697600461 / 500000000000)
  | .inr (.inl ((), .inl (5, true))) => (10761600173 / 250000000000)
  | .inr (.inl ((), .inl (6, false))) => (10761600173 / 250000000000)
  | .inr (.inl ((), .inl (6, true))) => (28697600461 / 1000000000000)
  | .inr (.inl ((), .inl (7, false))) => (28697600461 / 1000000000000)
  | .inr (.inl ((), .inl (7, true))) => (14348800231 / 1000000000000)
  | .inr (.inl ((), .inl (8, false))) => (14348800231 / 1000000000000)
  | .inr (.inl ((), .inr (0, true))) => (53718517917 / 50000000000)
  | .inr (.inl ((), .inr (1, false))) => (197557594697 / 500000000000)
  | .inr (.inl ((), .inr (1, true))) => (158427570693 / 250000000000)
  | .inr (.inl ((), .inr (2, false))) => (197557594697 / 500000000000)
  | .inr (.inl ((), .inr (2, true))) => (158427570693 / 250000000000)
  | .inr (.inl ((), .inr (3, false))) => (197557594697 / 500000000000)
  | .inr (.inl ((), .inr (3, true))) => (158427570693 / 250000000000)
  | .inr (.inl ((), .inr (4, false))) => (197557594697 / 500000000000)
  | .inr (.inl ((), .inr (4, true))) => (158427570693 / 250000000000)
  | .inr (.inl ((), .inr (5, false))) => (197557594697 / 500000000000)
  | .inr (.inl ((), .inr (5, true))) => (158427570693 / 250000000000)
  | .inr (.inl ((), .inr (6, false))) => (258921 / 250000)
  | .inr (.inl ((), .inr (7, false))) => (258921 / 250000)
  | .inr (.inl ((), .inr (8, false))) => (258921 / 250000)
  | .inr (.inl ((), .inr (9, false))) => (258921 / 250000)
  | .inr (.inl ((), .inr (10, false))) => (258921 / 250000)
  | .inr (.inl ((), .inr (11, false))) => (258921 / 250000)
  | _ => 0

def certificate : UpperCertificate Row ℚ where
  multiplier := multipliers
  rowCap i := ((data.linearProblem.rows i).support (multipliers i)).getD 0
  residualBound := (20517 / 21574450000000000)

def bound : ℚ := (9760365469632407256941 / 9352146522125000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : data.verifyTransportUpper certificate bound = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem payoff_pieces : ∀ h, (payout h).verifyPieces firstGrid.cell lastGrid.cell = true := by
  decide +kernel

theorem witness_gap :
    0 ≤ bound - (DufetelleMath.Examples.ArchivedSPXPrimal.September1530.Fixings03Autocall.highLaw.price DufetelleMath.Examples.ArchivedSPXPrimal.September1530.Fixings03Autocall.contract) ∧ bound - (DufetelleMath.Examples.ArchivedSPXPrimal.September1530.Fixings03Autocall.highLaw.price DufetelleMath.Examples.ArchivedSPXPrimal.September1530.Fixings03Autocall.contract) ≤ (1 / 100000 : ℚ) := by
  rw [DufetelleMath.Examples.ArchivedSPXPrimal.September1530.Fixings03Autocall.high_price]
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
  | .inl ((), .inl false) => (-258921 / 250000)
  | .inl ((), .inr (.inl (⟨5, _⟩, false))) => (847768757343 / 1000000000000)
  | .inl ((), .inr (.inr (.inl ⟨4, _⟩))) => (847768757343 / 1000000000000)
  | .inl ((), .inr (.inr (.inl ⟨5, _⟩))) => (-847768757343 / 1000000000000)
  | .inl ((), .inr (.inr (.inr ⟨1, _⟩))) => (-3196941227273 / 500000000000)
  | .inl ((), .inr (.inr (.inr ⟨2, _⟩))) => (7374539272727 / 1000000000000)
  | .inr (.inl ((), .inl (0, false))) => (26379 / 25000)
  | .inr (.inl ((), .inl (0, true))) => (189182727273 / 1000000000000)
  | .inr (.inl ((), .inl (1, false))) => (189182727273 / 1000000000000)
  | .inr (.inl ((), .inl (1, true))) => (8793 / 50000)
  | .inr (.inl ((), .inr (0, false))) => (-26379 / 25000)
  | .inr (.inl ((), .inr (1, false))) => (-26379 / 25000)
  | .inr (.inl ((), .inr (2, false))) => (-26379 / 25000)
  | .inr (.inl ((), .inr (3, false))) => (-26379 / 25000)
  | .inr (.inl ((), .inr (4, false))) => (-26379 / 25000)
  | .inr (.inl ((), .inr (5, false))) => (-26379 / 25000)
  | .inr (.inl ((), .inr (6, false))) => (-258921 / 250000)
  | .inr (.inl ((), .inr (7, false))) => (-258921 / 250000)
  | .inr (.inl ((), .inr (8, false))) => (-258921 / 250000)
  | .inr (.inl ((), .inr (9, false))) => (-258921 / 250000)
  | .inr (.inl ((), .inr (10, false))) => (-258921 / 250000)
  | .inr (.inl ((), .inr (11, false))) => (-258921 / 250000)
  | _ => 0

def certificate : UpperCertificate Row ℚ where
  multiplier := multipliers
  rowCap i := ((data.linearProblem.rows i).support (multipliers i)).getD 0
  residualBound := (32241 / 43148900000000000)

def bound : ℚ := (-37461658768001324276241 / 37408586088500000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : data.verifyTransportUpper certificate bound = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem payoff_pieces : ∀ h, (payout h).verifyPieces firstGrid.cell lastGrid.cell = true := by
  decide +kernel

theorem witness_gap :
    0 ≤ bound - (-DufetelleMath.Examples.ArchivedSPXPrimal.September1530.Fixings03Autocall.lowLaw.price DufetelleMath.Examples.ArchivedSPXPrimal.September1530.Fixings03Autocall.contract) ∧ bound - (-DufetelleMath.Examples.ArchivedSPXPrimal.September1530.Fixings03Autocall.lowLaw.price DufetelleMath.Examples.ArchivedSPXPrimal.September1530.Fixings03Autocall.contract) ≤ (1 / 100000 : ℚ) := by
  rw [DufetelleMath.Examples.ArchivedSPXPrimal.September1530.Fixings03Autocall.low_price]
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
  | .inl ((), .inr (.inl (⟨5, _⟩, false))) => (1355259018213 / 1000000000000)
  | .inl ((), .inr (.inr (.inl ⟨4, _⟩))) => (1355259018213 / 1000000000000)
  | .inl ((), .inr (.inr (.inl ⟨5, _⟩))) => (-2368320148647 / 1000000000000)
  | .inl ((), .inr (.inr (.inr ⟨1, _⟩))) => (-332144200593 / 250000000000)
  | .inl ((), .inr (.inr (.inr ⟨2, _⟩))) => (1296172490119 / 1000000000000)
  | .inl ((), .inr (.inr (.inr ⟨7, _⟩))) => (202612226087 / 200000000000)
  | .inr (.inl (false, .inl (0, false))) => (258921 / 250000)
  | .inr (.inl (false, .inl (0, true))) => (258921 / 250000)
  | .inr (.inl (false, .inl (1, false))) => (258921 / 250000)
  | .inr (.inl (false, .inl (1, true))) => (258921 / 250000)
  | .inr (.inl (false, .inl (2, false))) => (236497773913 / 200000000000)
  | .inr (.inl (false, .inl (2, true))) => (1173313565217 / 1000000000000)
  | .inr (.inl (false, .inl (3, false))) => (1173313565217 / 1000000000000)
  | .inr (.inl (false, .inl (3, true))) => (287593826087 / 250000000000)
  | .inr (.inl (false, .inl (4, false))) => (287593826087 / 250000000000)
  | .inr (.inl (false, .inl (4, true))) => (563718521739 / 500000000000)
  | .inr (.inl (false, .inl (5, false))) => (563718521739 / 500000000000)
  | .inr (.inl (false, .inl (5, true))) => (1104498782609 / 1000000000000)
  | .inr (.inl (false, .inl (6, false))) => (1104498782609 / 1000000000000)
  | .inr (.inl (false, .inl (6, true))) => (1081560521739 / 1000000000000)
  | .inr (.inl (false, .inl (7, false))) => (1081560521739 / 1000000000000)
  | .inr (.inl (false, .inl (7, true))) => (105862226087 / 100000000000)
  | .inr (.inl (false, .inl (8, false))) => (105862226087 / 100000000000)
  | .inr (.inl (false, .inl (8, true))) => (258921 / 250000)
  | .inr (.inl (false, .inl (9, false))) => (258921 / 250000)
  | .inr (.inl (false, .inl (9, true))) => (258921 / 250000)
  | .inr (.inl (false, .inl (10, false))) => (258921 / 250000)
  | .inr (.inl (false, .inl (10, true))) => (258921 / 250000)
  | .inr (.inl (false, .inl (11, false))) => (258921 / 250000)
  | .inr (.inl (false, .inl (11, true))) => (258921 / 250000)
  | .inr (.inl (false, .inl (12, false))) => (258921 / 250000)
  | .inr (.inl (false, .inr (0, false))) => (-258921 / 250000)
  | .inr (.inl (false, .inr (0, true))) => (202612226087 / 200000000000)
  | .inr (.inl (false, .inr (1, false))) => (-258921 / 250000)
  | .inr (.inl (false, .inr (1, true))) => (202612226087 / 200000000000)
  | .inr (.inl (false, .inr (2, false))) => (-258921 / 250000)
  | .inr (.inl (false, .inr (2, true))) => (202612226087 / 200000000000)
  | .inr (.inl (false, .inr (3, false))) => (-258921 / 250000)
  | .inr (.inl (false, .inr (3, true))) => (202612226087 / 200000000000)
  | .inr (.inl (false, .inr (4, false))) => (-258921 / 250000)
  | .inr (.inl (false, .inr (4, true))) => (202612226087 / 200000000000)
  | .inr (.inl (false, .inr (5, false))) => (-258921 / 250000)
  | .inr (.inl (false, .inr (5, true))) => (202612226087 / 200000000000)
  | .inr (.inl (true, .inl (0, false))) => (4869 / 250000)
  | .inr (.inl (true, .inl (0, true))) => (-846501272727 / 1000000000000)
  | .inr (.inl (true, .inl (1, false))) => (-846501272727 / 1000000000000)
  | .inr (.inl (true, .inl (1, true))) => (-53739 / 62500)
  | .inr (.inl (true, .inl (2, false))) => (-201325773913 / 200000000000)
  | .inr (.inl (true, .inl (2, true))) => (-1006335383399 / 1000000000000)
  | .inr (.inl (true, .inl (3, false))) => (-1006335383399 / 1000000000000)
  | .inr (.inl (true, .inl (3, true))) => (-258921 / 250000)
  | .inr (.inl (true, .inl (4, false))) => (-258921 / 250000)
  | .inr (.inl (true, .inl (4, true))) => (-258921 / 250000)
  | .inr (.inl (true, .inl (5, false))) => (-258921 / 250000)
  | .inr (.inl (true, .inl (5, true))) => (-258921 / 250000)
  | .inr (.inl (true, .inl (6, false))) => (-258921 / 250000)
  | .inr (.inl (true, .inl (6, true))) => (-258921 / 250000)
  | .inr (.inl (true, .inl (7, false))) => (-258921 / 250000)
  | .inr (.inl (true, .inl (7, true))) => (-258921 / 250000)
  | .inr (.inl (true, .inl (8, false))) => (-258921 / 250000)
  | .inr (.inl (true, .inl (8, true))) => (-258921 / 250000)
  | .inr (.inl (true, .inl (9, false))) => (-258921 / 250000)
  | .inr (.inl (true, .inl (9, true))) => (-258921 / 250000)
  | .inr (.inl (true, .inl (10, false))) => (-258921 / 250000)
  | .inr (.inl (true, .inl (10, true))) => (-258921 / 250000)
  | .inr (.inl (true, .inl (11, false))) => (-258921 / 250000)
  | .inr (.inl (true, .inl (11, true))) => (-258921 / 250000)
  | .inr (.inl (true, .inl (12, false))) => (-258921 / 250000)
  | .inr (.inl (true, .inr (0, false))) => (-4869 / 250000)
  | .inr (.inl (true, .inr (1, false))) => (-4869 / 250000)
  | .inr (.inl (true, .inr (2, false))) => (-4869 / 250000)
  | .inr (.inl (true, .inr (3, false))) => (-4869 / 250000)
  | .inr (.inl (true, .inr (4, false))) => (-4869 / 250000)
  | .inr (.inl (true, .inr (5, false))) => (-4869 / 250000)
  | _ => 0

def certificate : UpperCertificate Row ℚ where
  multiplier := multipliers
  rowCap i := ((data.linearProblem.rows i).support (multipliers i)).getD 0
  residualBound := (1 / 1000000000000)

def bound : ℚ := (280002995871734580171 / 9352146522125000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : data.verifyTransportUpper certificate bound = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem payoff_pieces : ∀ h, (payout h).verifyPieces firstGrid.cell lastGrid.cell = true := by
  decide +kernel

theorem witness_gap :
    0 ≤ bound - (DufetelleMath.Examples.ArchivedSPXPrimal.September1530.Fixings03Autocall.pairLeft.price DufetelleMath.Examples.ArchivedSPXPrimal.September1530.Fixings03Autocall.contract - DufetelleMath.Examples.ArchivedSPXPrimal.September1530.Fixings03Autocall.pairRight.price DufetelleMath.Examples.ArchivedSPXPrimal.September1530.Fixings03Autocall.contract) ∧ bound - (DufetelleMath.Examples.ArchivedSPXPrimal.September1530.Fixings03Autocall.pairLeft.price DufetelleMath.Examples.ArchivedSPXPrimal.September1530.Fixings03Autocall.contract - DufetelleMath.Examples.ArchivedSPXPrimal.September1530.Fixings03Autocall.pairRight.price DufetelleMath.Examples.ArchivedSPXPrimal.September1530.Fixings03Autocall.contract) ≤ (1 / 100000 : ℚ) := by
  rw [DufetelleMath.Examples.ArchivedSPXPrimal.September1530.Fixings03Autocall.price_gap]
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
  | .inl ((), .inl false) => (2051451 / 2000000)
  | .inl ((), .inr (.inl (⟨2, _⟩, false))) => (2713471649 / 25000000000)
  | .inl ((), .inr (.inl (⟨4, _⟩, false))) => (20453303399 / 500000000000)
  | .inl ((), .inr (.inl (⟨5, _⟩, true))) => (102266517 / 12500000000)
  | .inl ((), .inr (.inr (.inl ⟨0, _⟩))) => (-138666202529 / 1000000000000)
  | .inl ((), .inr (.inr (.inl ⟨1, _⟩))) => (2713471649 / 25000000000)
  | .inl ((), .inr (.inr (.inl ⟨2, _⟩))) => (-656026350071 / 1000000000000)
  | .inl ((), .inr (.inr (.inl ⟨3, _⟩))) => (-24543964079 / 500000000000)
  | .inl ((), .inr (.inr (.inl ⟨4, _⟩))) => (102266517 / 12500000000)
  | .inl ((), .inr (.inr (.inl ⟨5, _⟩))) => (-340347584607 / 1000000000000)
  | .inl ((), .inr (.inr (.inr ⟨0, _⟩))) => (1472929235803 / 1000000000000)
  | .inl ((), .inr (.inr (.inr ⟨1, _⟩))) => (-1269293774287 / 500000000000)
  | .inl ((), .inr (.inr (.inr ⟨2, _⟩))) => (585848619541 / 250000000000)
  | .inl ((), .inr (.inr (.inr ⟨3, _⟩))) => (-3883401 / 2000000)
  | .inl ((), .inr (.inr (.inr ⟨4, _⟩))) => (1294467 / 4000000)
  | .inl ((), .inr (.inr (.inr ⟨7, _⟩))) => (340347584607 / 1000000000000)
  | .inr (.inl ((), .inl (1, true))) => (4002100253 / 200000000000)
  | .inr (.inl ((), .inl (2, false))) => (4002100253 / 200000000000)
  | .inr (.inl ((), .inl (2, true))) => (33350835441 / 1000000000000)
  | .inr (.inl ((), .inl (3, false))) => (33350835441 / 1000000000000)
  | .inr (.inl ((), .inl (3, true))) => (9221641613 / 1000000000000)
  | .inr (.inl ((), .inl (4, false))) => (9221641613 / 1000000000000)
  | .inr (.inl ((), .inl (4, true))) => (6473315791 / 200000000000)
  | .inr (.inl ((), .inl (5, false))) => (6473315791 / 200000000000)
  | .inr (.inl ((), .inl (5, true))) => (38152813291 / 1000000000000)
  | .inr (.inl ((), .inl (6, false))) => (38152813291 / 1000000000000)
  | .inr (.inl ((), .inl (6, true))) => (2889873121 / 125000000000)
  | .inr (.inl ((), .inl (7, false))) => (2889873121 / 125000000000)
  | .inr (.inl ((), .inl (7, true))) => (3082531329 / 200000000000)
  | .inr (.inl ((), .inl (8, false))) => (3082531329 / 200000000000)
  | .inr (.inl ((), .inl (8, true))) => (7706328323 / 1000000000000)
  | .inr (.inl ((), .inl (9, false))) => (7706328323 / 1000000000000)
  | .inr (.inl ((), .inr (0, true))) => (213460315447 / 200000000000)
  | .inr (.inl ((), .inr (1, false))) => (124238897159 / 1000000000000)
  | .inr (.inl ((), .inr (1, true))) => (232185418879 / 250000000000)
  | .inr (.inl ((), .inr (2, false))) => (124238897159 / 1000000000000)
  | .inr (.inl ((), .inr (2, true))) => (232185418879 / 250000000000)
  | .inr (.inl ((), .inr (3, false))) => (80301566547 / 125000000000)
  | .inr (.inl ((), .inr (3, true))) => (76250838281 / 200000000000)
  | .inr (.inl ((), .inr (4, false))) => (681694397159 / 1000000000000)
  | .inr (.inl ((), .inr (4, true))) => (340347584607 / 1000000000000)
  | .inr (.inl ((), .inr (5, false))) => (681694397159 / 1000000000000)
  | .inr (.inl ((), .inr (5, true))) => (340347584607 / 1000000000000)
  | .inr (.inl ((), .inr (6, false))) => (681694397159 / 1000000000000)
  | .inr (.inl ((), .inr (6, true))) => (340347584607 / 1000000000000)
  | .inr (.inl ((), .inr (7, false))) => (2051451 / 2000000)
  | .inr (.inl ((), .inr (8, false))) => (2051451 / 2000000)
  | .inr (.inl ((), .inr (9, false))) => (2051451 / 2000000)
  | .inr (.inl ((), .inr (10, false))) => (2051451 / 2000000)
  | .inr (.inl ((), .inr (11, false))) => (2051451 / 2000000)
  | .inr (.inl ((), .inr (12, false))) => (2051451 / 2000000)
  | _ => 0

def certificate : UpperCertificate Row ℚ where
  multiplier := multipliers
  rowCap i := ((data.linearProblem.rows i).support (multipliers i)).getD 0
  residualBound := (57061 / 78815000000000000)

def bound : ℚ := (23966966774171269317019 / 23380366305312500000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : data.verifyTransportUpper certificate bound = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem payoff_pieces : ∀ h, (payout h).verifyPieces firstGrid.cell lastGrid.cell = true := by
  decide +kernel

theorem witness_gap :
    0 ≤ bound - (DufetelleMath.Examples.ArchivedSPXPrimal.September1530.Fixings03Memory.highLaw.price DufetelleMath.Examples.ArchivedSPXPrimal.September1530.Fixings03Memory.contract) ∧ bound - (DufetelleMath.Examples.ArchivedSPXPrimal.September1530.Fixings03Memory.highLaw.price DufetelleMath.Examples.ArchivedSPXPrimal.September1530.Fixings03Memory.contract) ≤ (1 / 100000 : ℚ) := by
  rw [DufetelleMath.Examples.ArchivedSPXPrimal.September1530.Fixings03Memory.high_price]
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
  | .inl ((), .inl false) => (-132756742313 / 100000000000)
  | .inl ((), .inl true) => (68716085151 / 250000000000)
  | .inl ((), .inr (.inl (⟨5, _⟩, true))) => (444324814561 / 500000000000)
  | .inl ((), .inr (.inr (.inl ⟨0, _⟩))) => (-137265956959 / 1000000000000)
  | .inl ((), .inr (.inr (.inl ⟨3, _⟩))) => (-375691836081 / 500000000000)
  | .inl ((), .inr (.inr (.inl ⟨4, _⟩))) => (444324814561 / 500000000000)
  | .inl ((), .inr (.inr (.inl ⟨5, _⟩))) => (27519676729 / 200000000000)
  | .inl ((), .inr (.inr (.inr ⟨0, _⟩))) => (1389001527 / 200000000000)
  | .inl ((), .inr (.inr (.inr ⟨1, _⟩))) => (-2759521125491 / 1000000000000)
  | .inl ((), .inr (.inr (.inr ⟨2, _⟩))) => (3870498892997 / 1000000000000)
  | .inl ((), .inr (.inr (.inr ⟨3, _⟩))) => (-1077346340019 / 1000000000000)
  | .inl ((), .inr (.inr (.inr ⟨4, _⟩))) => (160496399883 / 200000000000)
  | .inl ((), .inr (.inr (.inr ⟨9, _⟩))) => (27519676729 / 200000000000)
  | .inl ((), .inr (.inr (.inr ⟨10, _⟩))) => (137265956959 / 1000000000000)
  | .inr (.inl ((), .inl (0, false))) => (1158604337921 / 1000000000000)
  | .inr (.inl ((), .inl (0, true))) => (171413204399 / 1000000000000)
  | .inr (.inl ((), .inl (1, false))) => (171413204399 / 1000000000000)
  | .inr (.inl ((), .inl (1, true))) => (977 / 6250)
  | .inr (.inl ((), .inl (2, false))) => (2931 / 50000)
  | .inr (.inl ((), .inl (2, true))) => (2931 / 50000)
  | .inr (.inl ((), .inl (3, false))) => (2931 / 50000)
  | .inr (.inl ((), .inl (3, true))) => (2931 / 50000)
  | .inr (.inl ((), .inl (4, false))) => (2931 / 50000)
  | .inr (.inl ((), .inl (4, true))) => (2931 / 50000)
  | .inr (.inl ((), .inl (5, false))) => (41694506621 / 1000000000000)
  | .inr (.inl ((), .inl (5, true))) => (2022489107 / 50000000000)
  | .inr (.inl ((), .inl (6, false))) => (2022489107 / 50000000000)
  | .inr (.inl ((), .inl (6, true))) => (6845231947 / 200000000000)
  | .inr (.inl ((), .inl (7, false))) => (6845231947 / 200000000000)
  | .inr (.inl ((), .inl (7, true))) => (28002537331 / 1000000000000)
  | .inr (.inl ((), .inl (8, false))) => (28002537331 / 1000000000000)
  | .inr (.inl ((), .inl (8, true))) => (10889457463 / 500000000000)
  | .inr (.inl ((), .inl (9, false))) => (10889457463 / 500000000000)
  | .inr (.inl ((), .inl (9, true))) => (7777646261 / 500000000000)
  | .inr (.inl ((), .inl (10, false))) => (7777646261 / 500000000000)
  | .inr (.inl ((), .inl (10, true))) => (9331670117 / 1000000000000)
  | .inr (.inl ((), .inl (11, false))) => (9331670117 / 1000000000000)
  | .inr (.inl ((), .inl (11, true))) => (3108047713 / 1000000000000)
  | .inr (.inl ((), .inl (12, false))) => (3108047713 / 1000000000000)
  | .inr (.inl ((), .inr (0, false))) => (-1158604337921 / 1000000000000)
  | .inr (.inl ((), .inr (0, true))) => (137265956959 / 1000000000000)
  | .inr (.inl ((), .inr (1, false))) => (-51781 / 50000)
  | .inr (.inl ((), .inr (2, false))) => (-51781 / 50000)
  | .inr (.inl ((), .inr (3, false))) => (-51781 / 50000)
  | .inr (.inl ((), .inr (4, false))) => (-51781 / 50000)
  | .inr (.inl ((), .inr (5, false))) => (-1188479837921 / 1000000000000)
  | .inr (.inl ((), .inr (5, true))) => (137265956959 / 1000000000000)
  | .inr (.inl ((), .inr (6, false))) => (-1188479837921 / 1000000000000)
  | .inr (.inl ((), .inr (6, true))) => (137265956959 / 1000000000000)
  | .inr (.inl ((), .inr (7, false))) => (-132756742313 / 100000000000)
  | .inr (.inl ((), .inr (7, true))) => (68716085151 / 250000000000)
  | .inr (.inl ((), .inr (8, false))) => (-132756742313 / 100000000000)
  | .inr (.inl ((), .inr (8, true))) => (68716085151 / 250000000000)
  | .inr (.inl ((), .inr (9, false))) => (-132756742313 / 100000000000)
  | .inr (.inl ((), .inr (9, true))) => (68716085151 / 250000000000)
  | .inr (.inl ((), .inr (10, false))) => (-132756742313 / 100000000000)
  | .inr (.inl ((), .inr (10, true))) => (68716085151 / 250000000000)
  | .inr (.inl ((), .inr (11, false))) => (-132756742313 / 100000000000)
  | .inr (.inl ((), .inr (11, true))) => (68716085151 / 250000000000)
  | .inr (.inl ((), .inr (12, false))) => (-132756742313 / 100000000000)
  | .inr (.inl ((), .inr (12, true))) => (68716085151 / 250000000000)
  | _ => 0

def certificate : UpperCertificate Row ℚ where
  multiplier := multipliers
  rowCap i := ((data.linearProblem.rows i).support (multipliers i)).getD 0
  residualBound := (1 / 1000000000000)

def bound : ℚ := (-9225123295055712528973 / 9352146522125000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : data.verifyTransportUpper certificate bound = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem payoff_pieces : ∀ h, (payout h).verifyPieces firstGrid.cell lastGrid.cell = true := by
  decide +kernel

theorem witness_gap :
    0 ≤ bound - (-DufetelleMath.Examples.ArchivedSPXPrimal.September1530.Fixings03Memory.lowLaw.price DufetelleMath.Examples.ArchivedSPXPrimal.September1530.Fixings03Memory.contract) ∧ bound - (-DufetelleMath.Examples.ArchivedSPXPrimal.September1530.Fixings03Memory.lowLaw.price DufetelleMath.Examples.ArchivedSPXPrimal.September1530.Fixings03Memory.contract) ≤ (1 / 100000 : ℚ) := by
  rw [DufetelleMath.Examples.ArchivedSPXPrimal.September1530.Fixings03Memory.low_price]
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
  | .inl ((), .inl false) => (-143619 / 1000000)
  | .inl ((), .inl true) => (1294467 / 10000000)
  | .inl ((), .inr (.inl (⟨1, _⟩, true))) => (9084606411 / 125000000000)
  | .inl ((), .inr (.inl (⟨4, _⟩, false))) => (17188945259 / 250000000000)
  | .inl ((), .inr (.inl (⟨5, _⟩, true))) => (17137282447 / 31250000000)
  | .inl ((), .inr (.inl (⟨6, _⟩, false))) => (123454286497 / 125000000000)
  | .inl ((), .inr (.inr (.inl ⟨0, _⟩))) => (-25265443911 / 125000000000)
  | .inl ((), .inr (.inr (.inl ⟨1, _⟩))) => (9084606411 / 125000000000)
  | .inl ((), .inr (.inr (.inl ⟨3, _⟩))) => (-133053050201 / 250000000000)
  | .inl ((), .inr (.inr (.inl ⟨4, _⟩))) => (38400683257 / 25000000000)
  | .inl ((), .inr (.inr (.inl ⟨5, _⟩))) => (-1875547285463 / 1000000000000)
  | .inl ((), .inr (.inr (.inr ⟨0, _⟩))) => (1294467 / 10000000)
  | .inl ((), .inr (.inr (.inr ⟨2, _⟩))) => (18548764939 / 200000000000)
  | .inl ((), .inr (.inr (.inr ⟨3, _⟩))) => (-11650203 / 40000000)
  | .inl ((), .inr (.inr (.inr ⟨4, _⟩))) => (3883401 / 80000000)
  | .inl ((), .inr (.inr (.inr ⟨6, _⟩))) => (79098343847 / 250000000000)
  | .inl ((), .inr (.inr (.inr ⟨7, _⟩))) => (684785480599 / 1000000000000)
  | .inl ((), .inr (.inr (.inr ⟨10, _⟩))) => (1294467 / 10000000)
  | .inr (.inl (false, .inl (0, false))) => (2338689 / 2000000)
  | .inr (.inl (false, .inl (0, true))) => (2110071 / 2000000)
  | .inr (.inl (false, .inl (1, false))) => (2110071 / 2000000)
  | .inr (.inl (false, .inl (1, true))) => (10532769 / 10000000)
  | .inr (.inl (false, .inl (2, false))) => (143504620503 / 125000000000)
  | .inr (.inl (false, .inl (2, true))) => (22776454551 / 20000000000)
  | .inr (.inl (false, .inl (3, false))) => (22776454551 / 20000000000)
  | .inr (.inl (false, .inl (3, true))) => (278946784091 / 250000000000)
  | .inr (.inl (false, .inl (4, false))) => (278946784091 / 250000000000)
  | .inr (.inl (false, .inl (4, true))) => (219471732683 / 200000000000)
  | .inr (.inl (false, .inl (5, false))) => (226975092683 / 200000000000)
  | .inr (.inl (false, .inl (5, true))) => (1129755420177 / 1000000000000)
  | .inr (.inl (false, .inl (6, false))) => (1129755420177 / 1000000000000)
  | .inr (.inl (false, .inl (6, true))) => (1104155203991 / 1000000000000)
  | .inr (.inl (false, .inl (7, false))) => (1104155203991 / 1000000000000)
  | .inr (.inl (false, .inl (7, true))) => (215710997561 / 200000000000)
  | .inr (.inl (false, .inl (8, false))) => (215710997561 / 200000000000)
  | .inr (.inl (false, .inl (8, true))) => (1052954771619 / 1000000000000)
  | .inr (.inl (false, .inl (9, false))) => (1052954771619 / 1000000000000)
  | .inr (.inl (false, .inl (9, true))) => (2069037 / 2000000)
  | .inr (.inl (false, .inl (10, false))) => (2069037 / 2000000)
  | .inr (.inl (false, .inl (10, true))) => (82527 / 80000)
  | .inr (.inl (false, .inl (11, false))) => (82527 / 80000)
  | .inr (.inl (false, .inl (11, true))) => (2057313 / 2000000)
  | .inr (.inl (false, .inl (12, false))) => (2057313 / 2000000)
  | .inr (.inl (false, .inl (12, true))) => (2051451 / 2000000)
  | .inr (.inl (false, .inl (13, false))) => (2051451 / 2000000)
  | .inr (.inl (false, .inl (13, true))) => (-1294467 / 10000000)
  | .inr (.inl (false, .inr (0, false))) => (-2338689 / 2000000)
  | .inr (.inl (false, .inr (0, true))) => (1130625555987 / 1000000000000)
  | .inr (.inl (false, .inr (1, false))) => (-2338689 / 2000000)
  | .inr (.inl (false, .inr (1, true))) => (1130625555987 / 1000000000000)
  | .inr (.inl (false, .inr (2, false))) => (-2338689 / 2000000)
  | .inr (.inl (false, .inr (2, true))) => (1130625555987 / 1000000000000)
  | .inr (.inl (false, .inr (3, false))) => (-2338689 / 2000000)
  | .inr (.inl (false, .inr (3, true))) => (1130625555987 / 1000000000000)
  | .inr (.inl (false, .inr (4, false))) => (-8426967 / 8000000)
  | .inr (.inl (false, .inr (4, true))) => (1017359693487 / 1000000000000)
  | .inr (.inl (false, .inr (5, false))) => (-8426967 / 8000000)
  | .inr (.inl (false, .inr (5, true))) => (1017359693487 / 1000000000000)
  | .inr (.inl (false, .inr (6, false))) => (-8426967 / 8000000)
  | .inr (.inl (false, .inr (6, true))) => (1017359693487 / 1000000000000)
  | .inr (.inl (false, .inr (7, false))) => (-143619 / 1000000)
  | .inr (.inl (false, .inr (7, true))) => (1294467 / 10000000)
  | .inr (.inl (false, .inr (8, false))) => (-143619 / 1000000)
  | .inr (.inl (false, .inr (8, true))) => (1294467 / 10000000)
  | .inr (.inl (false, .inr (9, false))) => (-143619 / 1000000)
  | .inr (.inl (false, .inr (9, true))) => (1294467 / 10000000)
  | .inr (.inl (false, .inr (10, false))) => (-143619 / 1000000)
  | .inr (.inl (false, .inr (10, true))) => (1294467 / 10000000)
  | .inr (.inl (false, .inr (11, false))) => (-143619 / 1000000)
  | .inr (.inl (false, .inr (11, true))) => (1294467 / 10000000)
  | .inr (.inl (false, .inr (12, false))) => (-143619 / 1000000)
  | .inr (.inl (false, .inr (12, true))) => (1294467 / 10000000)
  | .inr (.inl (true, .inl (0, false))) => (-38831 / 2000000)
  | .inr (.inl (true, .inl (0, true))) => (-885392772727 / 1000000000000)
  | .inr (.inl (true, .inl (1, false))) => (-885392772727 / 1000000000000)
  | .inr (.inl (true, .inl (1, true))) => (-8969569 / 10000000)
  | .inr (.inl (true, .inl (2, false))) => (-123964620503 / 125000000000)
  | .inr (.inl (true, .inl (2, true))) => (-247846136433 / 250000000000)
  | .inr (.inl (true, .inl (3, false))) => (-247846136433 / 250000000000)
  | .inr (.inl (true, .inl (3, true))) => (-1981107 / 2000000)
  | .inr (.inl (true, .inl (4, false))) => (-1981107 / 2000000)
  | .inr (.inl (true, .inl (4, true))) => (-9882087 / 10000000)
  | .inr (.inl (true, .inl (5, false))) => (-2051451 / 2000000)
  | .inr (.inl (true, .inl (5, true))) => (-2051451 / 2000000)
  | .inr (.inl (true, .inl (6, false))) => (-2051451 / 2000000)
  | .inr (.inl (true, .inl (6, true))) => (-2051451 / 2000000)
  | .inr (.inl (true, .inl (7, false))) => (-2051451 / 2000000)
  | .inr (.inl (true, .inl (7, true))) => (-2051451 / 2000000)
  | .inr (.inl (true, .inl (8, false))) => (-2051451 / 2000000)
  | .inr (.inl (true, .inl (8, true))) => (-2051451 / 2000000)
  | .inr (.inl (true, .inl (9, false))) => (-2051451 / 2000000)
  | .inr (.inl (true, .inl (9, true))) => (-2051451 / 2000000)
  | .inr (.inl (true, .inl (10, false))) => (-2051451 / 2000000)
  | .inr (.inl (true, .inl (10, true))) => (-2051451 / 2000000)
  | .inr (.inl (true, .inl (11, false))) => (-2051451 / 2000000)
  | .inr (.inl (true, .inl (11, true))) => (-2051451 / 2000000)
  | .inr (.inl (true, .inl (12, false))) => (-2051451 / 2000000)
  | .inr (.inl (true, .inl (12, true))) => (-2051451 / 2000000)
  | .inr (.inl (true, .inl (13, false))) => (-2051451 / 2000000)
  | .inr (.inl (true, .inl (13, true))) => (1294467 / 10000000)
  | .inr (.inl (true, .inr (0, false))) => (38831 / 2000000)
  | .inr (.inl (true, .inr (1, false))) => (267449 / 2000000)
  | .inr (.inl (true, .inr (1, true))) => (-1294467 / 10000000)
  | .inr (.inl (true, .inr (2, false))) => (267449 / 2000000)
  | .inr (.inl (true, .inr (2, true))) => (-1294467 / 10000000)
  | .inr (.inl (true, .inr (3, false))) => (267449 / 2000000)
  | .inr (.inl (true, .inr (3, true))) => (-1294467 / 10000000)
  | .inr (.inl (true, .inr (4, false))) => (83775791391 / 1000000000000)
  | .inr (.inl (true, .inr (4, true))) => (-10617077317 / 125000000000)
  | .inr (.inl (true, .inr (5, false))) => (-523 / 50000)
  | .inr (.inl (true, .inr (6, false))) => (-523 / 50000)
  | _ => 0

def certificate : UpperCertificate Row ℚ where
  multiplier := multipliers
  rowCap i := ((data.linearProblem.rows i).support (multipliers i)).getD 0
  residualBound := (228081 / 431489000000000000)

def bound : ℚ := (528740274744711581227 / 18704293044250000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : data.verifyTransportUpper certificate bound = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem payoff_pieces : ∀ h, (payout h).verifyPieces firstGrid.cell lastGrid.cell = true := by
  decide +kernel

theorem witness_gap :
    0 ≤ bound - (DufetelleMath.Examples.ArchivedSPXPrimal.September1530.Fixings03Memory.pairLeft.price DufetelleMath.Examples.ArchivedSPXPrimal.September1530.Fixings03Memory.contract - DufetelleMath.Examples.ArchivedSPXPrimal.September1530.Fixings03Memory.pairRight.price DufetelleMath.Examples.ArchivedSPXPrimal.September1530.Fixings03Memory.contract) ∧ bound - (DufetelleMath.Examples.ArchivedSPXPrimal.September1530.Fixings03Memory.pairLeft.price DufetelleMath.Examples.ArchivedSPXPrimal.September1530.Fixings03Memory.contract - DufetelleMath.Examples.ArchivedSPXPrimal.September1530.Fixings03Memory.pairRight.price DufetelleMath.Examples.ArchivedSPXPrimal.September1530.Fixings03Memory.contract) ≤ (1 / 100000 : ℚ) := by
  rw [DufetelleMath.Examples.ArchivedSPXPrimal.September1530.Fixings03Memory.price_gap]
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
  | .inl ((), .inl false) => (128973 / 125000)
  | .inl ((), .inr (.inl (⟨6, _⟩, true))) => (72727375567 / 200000000000)
  | .inl ((), .inr (.inr (.inl ⟨5, _⟩))) => (-440238901277 / 250000000000)
  | .inl ((), .inr (.inr (.inl ⟨6, _⟩))) => (72727375567 / 200000000000)
  | .inl ((), .inr (.inr (.inr ⟨0, _⟩))) => (324729 / 25000)
  | .inl ((), .inr (.inr (.inr ⟨1, _⟩))) => (-9781231090909 / 500000000000)
  | .inl ((), .inr (.inr (.inr ⟨2, _⟩))) => (5589274909091 / 1000000000000)
  | .inl ((), .inr (.inr (.inr ⟨6, _⟩))) => (1397318727273 / 1000000000000)
  | .inr (.inl ((), .inl (0, false))) => (184014409091 / 500000000000)
  | .inr (.inl ((), .inl (2, false))) => (86143009091 / 500000000000)
  | .inr (.inl ((), .inl (2, true))) => (159524090909 / 1000000000000)
  | .inr (.inl ((), .inl (3, false))) => (159524090909 / 1000000000000)
  | .inr (.inl ((), .inl (3, true))) => (127619272727 / 1000000000000)
  | .inr (.inl ((), .inl (4, false))) => (127619272727 / 1000000000000)
  | .inr (.inl ((), .inl (4, true))) => (19142890909 / 200000000000)
  | .inr (.inl ((), .inl (5, false))) => (19142890909 / 200000000000)
  | .inr (.inl ((), .inl (5, true))) => (15952409091 / 250000000000)
  | .inr (.inl ((), .inl (6, false))) => (15952409091 / 250000000000)
  | .inr (.inl ((), .inl (6, true))) => (15952409091 / 500000000000)
  | .inr (.inl ((), .inl (7, false))) => (15952409091 / 500000000000)
  | .inr (.inl ((), .inr (0, false))) => (-184014409091 / 500000000000)
  | .inr (.inl ((), .inr (0, true))) => (1397318727273 / 1000000000000)
  | .inr (.inl ((), .inr (1, false))) => (-184014409091 / 500000000000)
  | .inr (.inl ((), .inr (1, true))) => (1397318727273 / 1000000000000)
  | .inr (.inl ((), .inr (2, false))) => (-184014409091 / 500000000000)
  | .inr (.inl ((), .inr (2, true))) => (1397318727273 / 1000000000000)
  | .inr (.inl ((), .inr (3, false))) => (-184014409091 / 500000000000)
  | .inr (.inl ((), .inr (3, true))) => (1397318727273 / 1000000000000)
  | .inr (.inl ((), .inr (4, false))) => (-184014409091 / 500000000000)
  | .inr (.inl ((), .inr (4, true))) => (1397318727273 / 1000000000000)
  | .inr (.inl ((), .inr (5, false))) => (-184014409091 / 500000000000)
  | .inr (.inl ((), .inr (5, true))) => (1397318727273 / 1000000000000)
  | .inr (.inl ((), .inr (6, false))) => (128973 / 125000)
  | .inr (.inl ((), .inr (7, false))) => (128973 / 125000)
  | .inr (.inl ((), .inr (8, false))) => (128973 / 125000)
  | .inr (.inl ((), .inr (9, false))) => (128973 / 125000)
  | .inr (.inl ((), .inr (10, false))) => (128973 / 125000)
  | .inr (.inl ((), .inr (11, false))) => (128973 / 125000)
  | _ => 0

def certificate : UpperCertificate Row ℚ where
  multiplier := multipliers
  rowCap i := ((data.linearProblem.rows i).support (multipliers i)).getD 0
  residualBound := (1127 / 3006750000000000)

def bound : ℚ := (32559030579389537282497 / 31258341378000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : data.verifyTransportUpper certificate bound = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem payoff_pieces : ∀ h, (payout h).verifyPieces firstGrid.cell lastGrid.cell = true := by
  decide +kernel

theorem witness_gap :
    0 ≤ bound - (DufetelleMath.Examples.ArchivedSPXPrimal.September1530.Fixings12Autocall.highLaw.price DufetelleMath.Examples.ArchivedSPXPrimal.September1530.Fixings12Autocall.contract) ∧ bound - (DufetelleMath.Examples.ArchivedSPXPrimal.September1530.Fixings12Autocall.highLaw.price DufetelleMath.Examples.ArchivedSPXPrimal.September1530.Fixings12Autocall.contract) ≤ (1 / 100000 : ℚ) := by
  rw [DufetelleMath.Examples.ArchivedSPXPrimal.September1530.Fixings12Autocall.high_price]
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
  | .inl ((), .inl false) => (-128973 / 125000)
  | .inl ((), .inr (.inl (⟨5, _⟩, false))) => (1567634288479 / 1000000000000)
  | .inl ((), .inr (.inr (.inl ⟨4, _⟩))) => (1567634288479 / 1000000000000)
  | .inl ((), .inr (.inr (.inl ⟨5, _⟩))) => (-1567634288479 / 1000000000000)
  | .inl ((), .inr (.inr (.inr ⟨1, _⟩))) => (-3207928909091 / 500000000000)
  | .inl ((), .inr (.inr (.inr ⟨2, _⟩))) => (7399885090909 / 1000000000000)
  | .inr (.inl ((), .inl (0, false))) => (133461 / 125000)
  | .inr (.inl ((), .inl (0, true))) => (191428909091 / 1000000000000)
  | .inr (.inl ((), .inl (1, false))) => (191428909091 / 1000000000000)
  | .inr (.inl ((), .inl (1, true))) => (44487 / 250000)
  | .inr (.inl ((), .inr (0, false))) => (-133461 / 125000)
  | .inr (.inl ((), .inr (1, false))) => (-133461 / 125000)
  | .inr (.inl ((), .inr (2, false))) => (-133461 / 125000)
  | .inr (.inl ((), .inr (3, false))) => (-133461 / 125000)
  | .inr (.inl ((), .inr (4, false))) => (-133461 / 125000)
  | .inr (.inl ((), .inr (5, false))) => (-133461 / 125000)
  | .inr (.inl ((), .inr (6, false))) => (-128973 / 125000)
  | .inr (.inl ((), .inr (7, false))) => (-128973 / 125000)
  | .inr (.inl ((), .inr (8, false))) => (-128973 / 125000)
  | .inr (.inl ((), .inr (9, false))) => (-128973 / 125000)
  | .inr (.inl ((), .inr (10, false))) => (-128973 / 125000)
  | .inr (.inl ((), .inr (11, false))) => (-128973 / 125000)
  | _ => 0

def certificate : UpperCertificate Row ℚ where
  multiplier := multipliers
  rowCap i := ((data.linearProblem.rows i).support (multipliers i)).getD 0
  residualBound := (54373 / 216486000000000000)

def bound : ℚ := (-24921921425927082793 / 24574167750000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : data.verifyTransportUpper certificate bound = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem payoff_pieces : ∀ h, (payout h).verifyPieces firstGrid.cell lastGrid.cell = true := by
  decide +kernel

theorem witness_gap :
    0 ≤ bound - (-DufetelleMath.Examples.ArchivedSPXPrimal.September1530.Fixings12Autocall.lowLaw.price DufetelleMath.Examples.ArchivedSPXPrimal.September1530.Fixings12Autocall.contract) ∧ bound - (-DufetelleMath.Examples.ArchivedSPXPrimal.September1530.Fixings12Autocall.lowLaw.price DufetelleMath.Examples.ArchivedSPXPrimal.September1530.Fixings12Autocall.contract) ≤ (1 / 100000 : ℚ) := by
  rw [DufetelleMath.Examples.ArchivedSPXPrimal.September1530.Fixings12Autocall.low_price]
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
  | .inl ((), .inr (.inr (.inl ⟨5, _⟩))) => (-13423895663 / 7812500000)
  | .inl ((), .inr (.inr (.inr ⟨5, _⟩))) => (742550341133 / 500000000000)
  | .inl ((), .inr (.inr (.inr ⟨6, _⟩))) => (116578981299 / 500000000000)
  | .inr (.inl (false, .inl (0, false))) => (1695662978917 / 1000000000000)
  | .inr (.inl (false, .inl (0, true))) => (130230346551 / 125000000000)
  | .inr (.inl (false, .inl (1, false))) => (130230346551 / 125000000000)
  | .inr (.inl (false, .inl (1, true))) => (128973 / 125000)
  | .inr (.inl (false, .inl (2, false))) => (302433 / 250000)
  | .inr (.inl (false, .inl (2, true))) => (1194038879001 / 1000000000000)
  | .inr (.inl (false, .inl (3, false))) => (1194038879001 / 1000000000000)
  | .inr (.inl (false, .inl (3, true))) => (1154806076503 / 1000000000000)
  | .inr (.inl (false, .inl (4, false))) => (1154806076503 / 1000000000000)
  | .inr (.inl (false, .inl (4, true))) => (223114654801 / 200000000000)
  | .inr (.inl (false, .inl (5, false))) => (223114654801 / 200000000000)
  | .inr (.inl (false, .inl (5, true))) => (1076340471507 / 1000000000000)
  | .inr (.inl (false, .inl (6, false))) => (1076340471507 / 1000000000000)
  | .inr (.inl (false, .inl (6, true))) => (1037107669009 / 1000000000000)
  | .inr (.inl (false, .inl (7, false))) => (1037107669009 / 1000000000000)
  | .inr (.inl (false, .inl (7, true))) => (128973 / 125000)
  | .inr (.inl (false, .inl (8, false))) => (128973 / 125000)
  | .inr (.inl (false, .inl (8, true))) => (128973 / 125000)
  | .inr (.inl (false, .inl (9, false))) => (128973 / 125000)
  | .inr (.inl (false, .inl (9, true))) => (128973 / 125000)
  | .inr (.inl (false, .inl (10, false))) => (128973 / 125000)
  | .inr (.inl (false, .inl (10, true))) => (128973 / 125000)
  | .inr (.inl (false, .inl (11, false))) => (128973 / 125000)
  | .inr (.inl (false, .inl (11, true))) => (128973 / 125000)
  | .inr (.inl (false, .inl (12, false))) => (128973 / 125000)
  | .inr (.inl (false, .inr (0, false))) => (-1695662978917 / 1000000000000)
  | .inr (.inl (false, .inr (0, true))) => (13423895663 / 7812500000)
  | .inr (.inl (false, .inr (1, false))) => (-1695662978917 / 1000000000000)
  | .inr (.inl (false, .inr (1, true))) => (13423895663 / 7812500000)
  | .inr (.inl (false, .inr (2, false))) => (-1695662978917 / 1000000000000)
  | .inr (.inl (false, .inr (2, true))) => (13423895663 / 7812500000)
  | .inr (.inl (false, .inr (3, false))) => (-1695662978917 / 1000000000000)
  | .inr (.inl (false, .inr (3, true))) => (13423895663 / 7812500000)
  | .inr (.inl (false, .inr (4, false))) => (-1695662978917 / 1000000000000)
  | .inr (.inl (false, .inr (4, true))) => (13423895663 / 7812500000)
  | .inr (.inl (false, .inr (5, false))) => (-1695662978917 / 1000000000000)
  | .inr (.inl (false, .inr (5, true))) => (13423895663 / 7812500000)
  | .inr (.inl (true, .inl (0, false))) => (561 / 15625)
  | .inr (.inl (true, .inl (0, true))) => (-840355090909 / 1000000000000)
  | .inr (.inl (true, .inl (1, false))) => (-840355090909 / 1000000000000)
  | .inr (.inl (true, .inl (1, true))) => (-213459 / 250000)
  | .inr (.inl (true, .inl (2, false))) => (-128973 / 125000)
  | .inr (.inl (true, .inl (2, true))) => (-128973 / 125000)
  | .inr (.inl (true, .inl (3, false))) => (-128973 / 125000)
  | .inr (.inl (true, .inl (3, true))) => (-128973 / 125000)
  | .inr (.inl (true, .inl (4, false))) => (-128973 / 125000)
  | .inr (.inl (true, .inl (4, true))) => (-128973 / 125000)
  | .inr (.inl (true, .inl (5, false))) => (-128973 / 125000)
  | .inr (.inl (true, .inl (5, true))) => (-128973 / 125000)
  | .inr (.inl (true, .inl (6, false))) => (-128973 / 125000)
  | .inr (.inl (true, .inl (6, true))) => (-128973 / 125000)
  | .inr (.inl (true, .inl (7, false))) => (-128973 / 125000)
  | .inr (.inl (true, .inl (7, true))) => (-128973 / 125000)
  | .inr (.inl (true, .inl (8, false))) => (-128973 / 125000)
  | .inr (.inl (true, .inl (8, true))) => (-128973 / 125000)
  | .inr (.inl (true, .inl (9, false))) => (-128973 / 125000)
  | .inr (.inl (true, .inl (9, true))) => (-128973 / 125000)
  | .inr (.inl (true, .inl (10, false))) => (-128973 / 125000)
  | .inr (.inl (true, .inl (10, true))) => (-128973 / 125000)
  | .inr (.inl (true, .inl (11, false))) => (-128973 / 125000)
  | .inr (.inl (true, .inl (11, true))) => (-128973 / 125000)
  | .inr (.inl (true, .inl (12, false))) => (-128973 / 125000)
  | .inr (.inl (true, .inr (0, false))) => (-561 / 15625)
  | .inr (.inl (true, .inr (1, false))) => (-561 / 15625)
  | .inr (.inl (true, .inr (2, false))) => (-561 / 15625)
  | .inr (.inl (true, .inr (3, false))) => (-561 / 15625)
  | .inr (.inl (true, .inr (4, false))) => (-561 / 15625)
  | .inr (.inl (true, .inr (5, false))) => (-561 / 15625)
  | _ => 0

def certificate : UpperCertificate Row ℚ where
  multiplier := multipliers
  rowCap i := ((data.linearProblem.rows i).support (multipliers i)).getD 0
  residualBound := (10433 / 39379000000000000)

def bound : ℚ := (439204222880559033727 / 46887512067000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : data.verifyTransportUpper certificate bound = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem payoff_pieces : ∀ h, (payout h).verifyPieces firstGrid.cell lastGrid.cell = true := by
  decide +kernel

theorem witness_gap :
    0 ≤ bound - (DufetelleMath.Examples.ArchivedSPXPrimal.September1530.Fixings12Autocall.pairLeft.price DufetelleMath.Examples.ArchivedSPXPrimal.September1530.Fixings12Autocall.contract - DufetelleMath.Examples.ArchivedSPXPrimal.September1530.Fixings12Autocall.pairRight.price DufetelleMath.Examples.ArchivedSPXPrimal.September1530.Fixings12Autocall.contract) ∧ bound - (DufetelleMath.Examples.ArchivedSPXPrimal.September1530.Fixings12Autocall.pairLeft.price DufetelleMath.Examples.ArchivedSPXPrimal.September1530.Fixings12Autocall.contract - DufetelleMath.Examples.ArchivedSPXPrimal.September1530.Fixings12Autocall.pairRight.price DufetelleMath.Examples.ArchivedSPXPrimal.September1530.Fixings12Autocall.contract) ≤ (1 / 100000 : ℚ) := by
  rw [DufetelleMath.Examples.ArchivedSPXPrimal.September1530.Fixings12Autocall.price_gap]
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
  | .inl ((), .inl false) => (1021863 / 1000000)
  | .inl ((), .inr (.inl (⟨4, _⟩, false))) => (139927567461 / 250000000000)
  | .inl ((), .inr (.inl (⟨5, _⟩, true))) => (111942053969 / 1000000000000)
  | .inl ((), .inr (.inl (⟨7, _⟩, true))) => (11889095697 / 40000000000)
  | .inl ((), .inr (.inr (.inl ⟨3, _⟩))) => (-671652323813 / 1000000000000)
  | .inl ((), .inr (.inr (.inl ⟨4, _⟩))) => (111942053969 / 1000000000000)
  | .inl ((), .inr (.inr (.inl ⟨5, _⟩))) => (-1277765092713 / 1000000000000)
  | .inl ((), .inr (.inr (.inl ⟨6, _⟩))) => (11889095697 / 40000000000)
  | .inl ((), .inr (.inr (.inr ⟨0, _⟩))) => (36081 / 5000)
  | .inl ((), .inr (.inr (.inr ⟨1, _⟩))) => (-2674180951009 / 250000000000)
  | .inl ((), .inr (.inr (.inr ⟨2, _⟩))) => (4764293559081 / 1000000000000)
  | .inl ((), .inr (.inr (.inr ⟨3, _⟩))) => (-132328594741 / 62500000000)
  | .inl ((), .inr (.inr (.inr ⟨4, _⟩))) => (51146344741 / 125000000000)
  | .inl ((), .inr (.inr (.inr ⟨6, _⟩))) => (15320901567 / 15625000000)
  | .inr (.inl ((), .inl (0, false))) => (495304811321 / 1000000000000)
  | .inr (.inl ((), .inl (1, true))) => (4561996299 / 50000000000)
  | .inr (.inl ((), .inl (2, false))) => (4561996299 / 50000000000)
  | .inr (.inl ((), .inl (2, true))) => (152066543299 / 1000000000000)
  | .inr (.inl ((), .inl (3, false))) => (16456904811 / 200000000000)
  | .inr (.inl ((), .inl (3, true))) => (14974004811 / 250000000000)
  | .inr (.inl ((), .inl (4, false))) => (14974004811 / 250000000000)
  | .inr (.inl ((), .inl (4, true))) => (18296413643 / 250000000000)
  | .inr (.inl ((), .inl (5, false))) => (18296413643 / 250000000000)
  | .inr (.inl ((), .inl (5, true))) => (19127015851 / 250000000000)
  | .inr (.inl ((), .inl (6, false))) => (19127015851 / 250000000000)
  | .inr (.inl ((), .inl (6, true))) => (22388504811 / 500000000000)
  | .inr (.inl ((), .inl (7, false))) => (22388504811 / 500000000000)
  | .inr (.inl ((), .inl (7, true))) => (22388504811 / 1000000000000)
  | .inr (.inl ((), .inl (8, false))) => (22388504811 / 1000000000000)
  | .inr (.inl ((), .inr (0, false))) => (-495304811321 / 1000000000000)
  | .inr (.inl ((), .inr (0, true))) => (1540247970133 / 1000000000000)
  | .inr (.inl ((), .inr (1, false))) => (-495304811321 / 1000000000000)
  | .inr (.inl ((), .inr (1, true))) => (1540247970133 / 1000000000000)
  | .inr (.inl ((), .inr (2, false))) => (-495304811321 / 1000000000000)
  | .inr (.inl ((), .inr (2, true))) => (1540247970133 / 1000000000000)
  | .inr (.inl ((), .inr (3, false))) => (-495304811321 / 1000000000000)
  | .inr (.inl ((), .inr (3, true))) => (1540247970133 / 1000000000000)
  | .inr (.inl ((), .inr (4, false))) => (40538283503 / 1000000000000)
  | .inr (.inl ((), .inr (4, true))) => (15320901567 / 15625000000)
  | .inr (.inl ((), .inr (5, false))) => (40538283503 / 1000000000000)
  | .inr (.inl ((), .inr (5, true))) => (15320901567 / 15625000000)
  | .inr (.inl ((), .inr (6, false))) => (40538283503 / 1000000000000)
  | .inr (.inl ((), .inr (6, true))) => (15320901567 / 15625000000)
  | .inr (.inl ((), .inr (7, false))) => (1021863 / 1000000)
  | .inr (.inl ((), .inr (8, false))) => (1021863 / 1000000)
  | .inr (.inl ((), .inr (9, false))) => (1021863 / 1000000)
  | .inr (.inl ((), .inr (10, false))) => (1021863 / 1000000)
  | .inr (.inl ((), .inr (11, false))) => (1021863 / 1000000)
  | .inr (.inl ((), .inr (12, false))) => (1021863 / 1000000)
  | _ => 0

def certificate : UpperCertificate Row ℚ where
  multiplier := multipliers
  rowCap i := ((data.linearProblem.rows i).support (multipliers i)).getD 0
  residualBound := (1 / 1000000000000)

def bound : ℚ := (2179160693891537979551 / 2131250548500000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : data.verifyTransportUpper certificate bound = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem payoff_pieces : ∀ h, (payout h).verifyPieces firstGrid.cell lastGrid.cell = true := by
  decide +kernel

theorem witness_gap :
    0 ≤ bound - (DufetelleMath.Examples.ArchivedSPXPrimal.September1530.Fixings12Memory.highLaw.price DufetelleMath.Examples.ArchivedSPXPrimal.September1530.Fixings12Memory.contract) ∧ bound - (DufetelleMath.Examples.ArchivedSPXPrimal.September1530.Fixings12Memory.highLaw.price DufetelleMath.Examples.ArchivedSPXPrimal.September1530.Fixings12Memory.contract) ≤ (1 / 100000 : ℚ) := by
  rw [DufetelleMath.Examples.ArchivedSPXPrimal.September1530.Fixings12Memory.high_price]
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
  | .inl ((), .inl false) => (-1168956358357 / 1000000000000)
  | .inl ((), .inl true) => (32868220961 / 250000000000)
  | .inl ((), .inr (.inl (⟨5, _⟩, true))) => (905088348467 / 1000000000000)
  | .inl ((), .inr (.inl (⟨6, _⟩, false))) => (1142106108457 / 1000000000000)
  | .inl ((), .inr (.inr (.inl ⟨0, _⟩))) => (-32868220961 / 250000000000)
  | .inl ((), .inr (.inr (.inl ⟨3, _⟩))) => (-773615464623 / 1000000000000)
  | .inl ((), .inr (.inr (.inl ⟨4, _⟩))) => (511798614231 / 250000000000)
  | .inl ((), .inr (.inr (.inl ⟨5, _⟩))) => (-1142106108457 / 1000000000000)
  | .inl ((), .inr (.inr (.inr ⟨0, _⟩))) => (21023630621 / 200000000000)
  | .inl ((), .inr (.inr (.inr ⟨1, _⟩))) => (-2915185195147 / 1000000000000)
  | .inl ((), .inr (.inr (.inr ⟨2, _⟩))) => (1962783599307 / 500000000000)
  | .inl ((), .inr (.inr (.inr ⟨3, _⟩))) => (-904497348467 / 500000000000)
  | .inl ((), .inr (.inr (.inr ⟨4, _⟩))) => (167752181309 / 100000000000)
  | .inl ((), .inr (.inr (.inr ⟨10, _⟩))) => (32868220961 / 250000000000)
  | .inr (.inl ((), .inl (0, false))) => (1165351358357 / 1000000000000)
  | .inr (.inl ((), .inl (0, true))) => (172017961817 / 1000000000000)
  | .inr (.inl ((), .inl (1, false))) => (172017961817 / 1000000000000)
  | .inr (.inl ((), .inl (1, true))) => (4943 / 31250)
  | .inr (.inl ((), .inl (2, false))) => (14829 / 250000)
  | .inr (.inl ((), .inl (2, true))) => (14829 / 250000)
  | .inr (.inl ((), .inl (3, false))) => (14829 / 250000)
  | .inr (.inl ((), .inl (3, true))) => (14829 / 250000)
  | .inr (.inl ((), .inl (4, false))) => (14829 / 250000)
  | .inr (.inl ((), .inl (4, true))) => (14829 / 250000)
  | .inr (.inl ((), .inl (5, false))) => (14829 / 250000)
  | .inr (.inl ((), .inl (5, true))) => (5253334227 / 250000000000)
  | .inr (.inl ((), .inl (6, false))) => (5253334227 / 250000000000)
  | .inr (.inl ((), .inl (6, true))) => (4502857909 / 250000000000)
  | .inr (.inl ((), .inl (7, false))) => (4502857909 / 250000000000)
  | .inr (.inl ((), .inl (7, true))) => (15009526363 / 1000000000000)
  | .inr (.inl ((), .inl (8, false))) => (15009526363 / 1000000000000)
  | .inr (.inl ((), .inl (8, true))) => (1200762109 / 100000000000)
  | .inr (.inl ((), .inl (9, false))) => (1200762109 / 100000000000)
  | .inr (.inl ((), .inl (9, true))) => (4502857909 / 500000000000)
  | .inr (.inl ((), .inl (10, false))) => (4502857909 / 500000000000)
  | .inr (.inl ((), .inl (10, true))) => (1200762109 / 200000000000)
  | .inr (.inl ((), .inl (11, false))) => (1200762109 / 200000000000)
  | .inr (.inl ((), .inl (11, true))) => (3001905273 / 1000000000000)
  | .inr (.inl ((), .inl (12, false))) => (3001905273 / 1000000000000)
  | .inr (.inl ((), .inr (0, false))) => (-1165351358357 / 1000000000000)
  | .inr (.inl ((), .inr (0, true))) => (32868220961 / 250000000000)
  | .inr (.inl ((), .inr (1, false))) => (-261979 / 250000)
  | .inr (.inl ((), .inr (2, false))) => (-261979 / 250000)
  | .inr (.inl ((), .inr (3, false))) => (-261979 / 250000)
  | .inr (.inl ((), .inr (4, false))) => (-261979 / 250000)
  | .inr (.inl ((), .inr (5, false))) => (-1195114358357 / 1000000000000)
  | .inr (.inl ((), .inr (5, true))) => (32868220961 / 250000000000)
  | .inr (.inl ((), .inr (6, false))) => (-1195114358357 / 1000000000000)
  | .inr (.inl ((), .inr (6, true))) => (32868220961 / 250000000000)
  | .inr (.inl ((), .inr (7, false))) => (-1168956358357 / 1000000000000)
  | .inr (.inl ((), .inr (7, true))) => (32868220961 / 250000000000)
  | .inr (.inl ((), .inr (8, false))) => (-1168956358357 / 1000000000000)
  | .inr (.inl ((), .inr (8, true))) => (32868220961 / 250000000000)
  | .inr (.inl ((), .inr (9, false))) => (-1168956358357 / 1000000000000)
  | .inr (.inl ((), .inr (9, true))) => (32868220961 / 250000000000)
  | .inr (.inl ((), .inr (10, false))) => (-1168956358357 / 1000000000000)
  | .inr (.inl ((), .inr (10, true))) => (32868220961 / 250000000000)
  | .inr (.inl ((), .inr (11, false))) => (-1168956358357 / 1000000000000)
  | .inr (.inl ((), .inr (11, true))) => (32868220961 / 250000000000)
  | .inr (.inl ((), .inr (12, false))) => (-1168956358357 / 1000000000000)
  | .inr (.inl ((), .inr (12, true))) => (32868220961 / 250000000000)
  | _ => 0

def certificate : UpperCertificate Row ℚ where
  multiplier := multipliers
  rowCap i := ((data.linearProblem.rows i).support (multipliers i)).getD 0
  residualBound := (7979 / 12027000000000000)

def bound : ℚ := (-1761683244877477531373 / 1769340078000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : data.verifyTransportUpper certificate bound = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem payoff_pieces : ∀ h, (payout h).verifyPieces firstGrid.cell lastGrid.cell = true := by
  decide +kernel

theorem witness_gap :
    0 ≤ bound - (-DufetelleMath.Examples.ArchivedSPXPrimal.September1530.Fixings12Memory.lowLaw.price DufetelleMath.Examples.ArchivedSPXPrimal.September1530.Fixings12Memory.contract) ∧ bound - (-DufetelleMath.Examples.ArchivedSPXPrimal.September1530.Fixings12Memory.lowLaw.price DufetelleMath.Examples.ArchivedSPXPrimal.September1530.Fixings12Memory.contract) ≤ (1 / 100000 : ℚ) := by
  rw [DufetelleMath.Examples.ArchivedSPXPrimal.September1530.Fixings12Memory.low_price]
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
  | .inl ((), .inl false) => (-96100403117 / 1000000000000)
  | .inl ((), .inl true) => (85895089197 / 1000000000000)
  | .inl ((), .inr (.inl (⟨4, _⟩, false))) => (240582187809 / 500000000000)
  | .inl ((), .inr (.inl (⟨5, _⟩, true))) => (24058218781 / 250000000000)
  | .inl ((), .inr (.inl (⟨12, _⟩, false))) => (84536089321 / 1000000000000)
  | .inl ((), .inr (.inr (.inl ⟨0, _⟩))) => (-9298066687 / 125000000000)
  | .inl ((), .inr (.inr (.inl ⟨3, _⟩))) => (-288698625371 / 500000000000)
  | .inl ((), .inr (.inr (.inl ⟨4, _⟩))) => (24058218781 / 250000000000)
  | .inl ((), .inr (.inr (.inl ⟨5, _⟩))) => (-550739404589 / 500000000000)
  | .inl ((), .inr (.inr (.inr ⟨0, _⟩))) => (32718984591 / 500000000000)
  | .inl ((), .inr (.inr (.inr ⟨1, _⟩))) => (173743634683 / 1000000000000)
  | .inl ((), .inr (.inr (.inr ⟨2, _⟩))) => (402262394447 / 1000000000000)
  | .inl ((), .inr (.inr (.inr ⟨3, _⟩))) => (-48971591551 / 62500000000)
  | .inl ((), .inr (.inr (.inr ⟨4, _⟩))) => (348825187809 / 500000000000)
  | .inl ((), .inr (.inr (.inr ⟨5, _⟩))) => (952014375659 / 1000000000000)
  | .inl ((), .inr (.inr (.inr ⟨6, _⟩))) => (74732216759 / 500000000000)
  | .inl ((), .inr (.inr (.inr ⟨10, _⟩))) => (85895089197 / 1000000000000)
  | .inr (.inl (false, .inl (0, false))) => (328140798287 / 200000000000)
  | .inr (.inl (false, .inl (0, true))) => (1031158906343 / 1000000000000)
  | .inr (.inl (false, .inl (1, false))) => (1031158906343 / 1000000000000)
  | .inr (.inl (false, .inl (1, true))) => (1021863 / 1000000)
  | .inr (.inl (false, .inl (2, false))) => (1120641289649 / 1000000000000)
  | .inr (.inl (false, .inl (2, true))) => (55270113623 / 50000000000)
  | .inr (.inl (false, .inl (3, false))) => (55270113623 / 50000000000)
  | .inr (.inl (false, .inl (3, true))) => (214213504417 / 200000000000)
  | .inr (.inl (false, .inl (4, false))) => (214213504417 / 200000000000)
  | .inr (.inl (false, .inl (4, true))) => (525473785333 / 500000000000)
  | .inr (.inl (false, .inl (5, false))) => (548071347553 / 500000000000)
  | .inr (.inl (false, .inl (5, true))) => (1088523186511 / 1000000000000)
  | .inr (.inl (false, .inl (6, false))) => (1088523186511 / 1000000000000)
  | .inr (.inl (false, .inl (6, true))) => (1050425643537 / 1000000000000)
  | .inr (.inl (false, .inl (7, false))) => (1050425643537 / 1000000000000)
  | .inr (.inl (false, .inl (7, true))) => (512637852131 / 500000000000)
  | .inr (.inl (false, .inl (8, false))) => (512637852131 / 500000000000)
  | .inr (.inl (false, .inl (8, true))) => (1021863 / 1000000)
  | .inr (.inl (false, .inl (9, false))) => (1021863 / 1000000)
  | .inr (.inl (false, .inl (9, true))) => (1021863 / 1000000)
  | .inr (.inl (false, .inl (10, false))) => (1021863 / 1000000)
  | .inr (.inl (false, .inl (10, true))) => (1021863 / 1000000)
  | .inr (.inl (false, .inl (11, false))) => (1021863 / 1000000)
  | .inr (.inl (false, .inl (11, true))) => (1021863 / 1000000)
  | .inr (.inl (false, .inl (12, false))) => (1021863 / 1000000)
  | .inr (.inl (false, .inl (12, true))) => (1021863 / 1000000)
  | .inr (.inl (false, .inl (13, false))) => (1021863 / 1000000)
  | .inr (.inl (false, .inr (0, false))) => (-328140798287 / 200000000000)
  | .inr (.inl (false, .inr (0, true))) => (834269136997 / 500000000000)
  | .inr (.inl (false, .inr (1, false))) => (-328140798287 / 200000000000)
  | .inr (.inl (false, .inr (1, true))) => (834269136997 / 500000000000)
  | .inr (.inl (false, .inr (2, false))) => (-328140798287 / 200000000000)
  | .inr (.inl (false, .inr (2, true))) => (834269136997 / 500000000000)
  | .inr (.inl (false, .inr (3, false))) => (-328140798287 / 200000000000)
  | .inr (.inl (false, .inr (3, true))) => (834269136997 / 500000000000)
  | .inr (.inl (false, .inr (4, false))) => (-1083852032337 / 1000000000000)
  | .inr (.inl (false, .inr (4, true))) => (550739404589 / 500000000000)
  | .inr (.inl (false, .inr (5, false))) => (-1083852032337 / 1000000000000)
  | .inr (.inl (false, .inr (5, true))) => (550739404589 / 500000000000)
  | .inr (.inl (false, .inr (6, false))) => (-1083852032337 / 1000000000000)
  | .inr (.inl (false, .inr (6, true))) => (550739404589 / 500000000000)
  | .inr (.inl (false, .inr (12, false))) => (-49151343 / 40000000000)
  | .inr (.inl (false, .inr (12, true))) => (1358999877 / 1000000000000)
  | .inr (.inl (true, .inl (0, false))) => (92495403117 / 1000000000000)
  | .inr (.inl (true, .inl (0, true))) => (-850001815033 / 1000000000000)
  | .inr (.inl (true, .inl (1, false))) => (-850001815033 / 1000000000000)
  | .inr (.inl (true, .inl (1, true))) => (-863687 / 1000000)
  | .inr (.inl (true, .inl (2, false))) => (-962465289649 / 1000000000000)
  | .inr (.inl (true, .inl (2, true))) => (-962547 / 1000000)
  | .inr (.inl (true, .inl (3, false))) => (-962547 / 1000000)
  | .inr (.inl (true, .inl (3, true))) => (-962547 / 1000000)
  | .inr (.inl (true, .inl (4, false))) => (-962547 / 1000000)
  | .inr (.inl (true, .inl (4, true))) => (-962547 / 1000000)
  | .inr (.inl (true, .inl (5, false))) => (-25193553111 / 25000000000)
  | .inr (.inl (true, .inl (5, true))) => (-1008134370983 / 1000000000000)
  | .inr (.inl (true, .inl (6, false))) => (-1008134370983 / 1000000000000)
  | .inr (.inl (true, .inl (6, true))) => (-10100956037 / 10000000000)
  | .inr (.inl (true, .inl (7, false))) => (-10100956037 / 10000000000)
  | .inr (.inl (true, .inl (7, true))) => (-1012056836417 / 1000000000000)
  | .inr (.inl (true, .inl (8, false))) => (-1012056836417 / 1000000000000)
  | .inr (.inl (true, .inl (8, true))) => (-1014018069133 / 1000000000000)
  | .inr (.inl (true, .inl (9, false))) => (-1014018069133 / 1000000000000)
  | .inr (.inl (true, .inl (9, true))) => (-20319586037 / 20000000000)
  | .inr (.inl (true, .inl (10, false))) => (-20319586037 / 20000000000)
  | .inr (.inl (true, .inl (10, true))) => (-1017940534567 / 1000000000000)
  | .inr (.inl (true, .inl (11, false))) => (-1017940534567 / 1000000000000)
  | .inr (.inl (true, .inl (11, true))) => (-1019901767283 / 1000000000000)
  | .inr (.inl (true, .inl (12, false))) => (-1019901767283 / 1000000000000)
  | .inr (.inl (true, .inl (12, true))) => (-1021863 / 1000000)
  | .inr (.inl (true, .inl (13, false))) => (-1021863 / 1000000)
  | .inr (.inl (true, .inr (0, false))) => (-92495403117 / 1000000000000)
  | .inr (.inl (true, .inr (0, true))) => (9298066687 / 125000000000)
  | .inr (.inl (true, .inr (1, false))) => (-26053 / 1000000)
  | .inr (.inl (true, .inr (2, false))) => (-26053 / 1000000)
  | .inr (.inl (true, .inr (3, false))) => (-26053 / 1000000)
  | .inr (.inl (true, .inr (4, false))) => (-122258403117 / 1000000000000)
  | .inr (.inl (true, .inr (4, true))) => (85895089197 / 1000000000000)
  | .inr (.inl (true, .inr (5, false))) => (-122258403117 / 1000000000000)
  | .inr (.inl (true, .inr (5, true))) => (85895089197 / 1000000000000)
  | .inr (.inl (true, .inr (6, false))) => (-122258403117 / 1000000000000)
  | .inr (.inl (true, .inr (6, true))) => (85895089197 / 1000000000000)
  | .inr (.inl (true, .inr (7, false))) => (-96100403117 / 1000000000000)
  | .inr (.inl (true, .inr (7, true))) => (85895089197 / 1000000000000)
  | .inr (.inl (true, .inr (8, false))) => (-96100403117 / 1000000000000)
  | .inr (.inl (true, .inr (8, true))) => (85895089197 / 1000000000000)
  | .inr (.inl (true, .inr (9, false))) => (-96100403117 / 1000000000000)
  | .inr (.inl (true, .inr (9, true))) => (85895089197 / 1000000000000)
  | .inr (.inl (true, .inr (10, false))) => (-96100403117 / 1000000000000)
  | .inr (.inl (true, .inr (10, true))) => (85895089197 / 1000000000000)
  | .inr (.inl (true, .inr (11, false))) => (-96100403117 / 1000000000000)
  | .inr (.inl (true, .inr (11, true))) => (85895089197 / 1000000000000)
  | _ => 0

def certificate : UpperCertificate Row ℚ where
  multiplier := multipliers
  rowCap i := ((data.linearProblem.rows i).support (multipliers i)).getD 0
  residualBound := (78269 / 36081000000000000)

def bound : ℚ := (240897653724326715827 / 23443756033500000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : data.verifyTransportUpper certificate bound = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem payoff_pieces : ∀ h, (payout h).verifyPieces firstGrid.cell lastGrid.cell = true := by
  decide +kernel

theorem witness_gap :
    0 ≤ bound - (DufetelleMath.Examples.ArchivedSPXPrimal.September1530.Fixings12Memory.pairLeft.price DufetelleMath.Examples.ArchivedSPXPrimal.September1530.Fixings12Memory.contract - DufetelleMath.Examples.ArchivedSPXPrimal.September1530.Fixings12Memory.pairRight.price DufetelleMath.Examples.ArchivedSPXPrimal.September1530.Fixings12Memory.contract) ∧ bound - (DufetelleMath.Examples.ArchivedSPXPrimal.September1530.Fixings12Memory.pairLeft.price DufetelleMath.Examples.ArchivedSPXPrimal.September1530.Fixings12Memory.contract - DufetelleMath.Examples.ArchivedSPXPrimal.September1530.Fixings12Memory.pairRight.price DufetelleMath.Examples.ArchivedSPXPrimal.September1530.Fixings12Memory.contract) ≤ (1 / 100000 : ℚ) := by
  rw [DufetelleMath.Examples.ArchivedSPXPrimal.September1530.Fixings12Memory.price_gap]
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
  | .inl ((), .inl false) => (128973 / 125000)
  | .inl ((), .inr (.inr (.inl ⟨5, _⟩))) => (-511927 / 500000)
  | .inl ((), .inr (.inr (.inr ⟨0, _⟩))) => (1261707 / 125000)
  | .inl ((), .inr (.inr (.inr ⟨1, _⟩))) => (-7782257 / 500000)
  | .inl ((), .inr (.inr (.inr ⟨2, _⟩))) => (1111751 / 250000)
  | .inl ((), .inr (.inr (.inr ⟨6, _⟩))) => (62059 / 125000)
  | .inl ((), .inr (.inr (.inr ⟨7, _⟩))) => (263691 / 500000)
  | .inr (.inl ((), .inl (2, false))) => (342818771 / 2500000000)
  | .inr (.inl ((), .inl (2, true))) => (127854452929 / 1000000000000)
  | .inr (.inl ((), .inl (3, false))) => (127854452929 / 1000000000000)
  | .inr (.inl ((), .inl (3, true))) => (104671814253 / 1000000000000)
  | .inr (.inl ((), .inl (4, false))) => (104671814253 / 1000000000000)
  | .inr (.inl ((), .inl (4, true))) => (10186146947 / 125000000000)
  | .inr (.inl ((), .inl (5, false))) => (10186146947 / 125000000000)
  | .inr (.inl ((), .inl (5, true))) => (58306536899 / 1000000000000)
  | .inr (.inl ((), .inl (6, false))) => (58306536899 / 1000000000000)
  | .inr (.inl ((), .inl (6, true))) => (17561949111 / 500000000000)
  | .inr (.inl ((), .inl (7, false))) => (17561949111 / 500000000000)
  | .inr (.inl ((), .inl (7, true))) => (2388251909 / 200000000000)
  | .inr (.inl ((), .inl (8, false))) => (2388251909 / 200000000000)
  | .inr (.inl ((), .inr (0, true))) => (511927 / 500000)
  | .inr (.inl ((), .inr (1, true))) => (511927 / 500000)
  | .inr (.inl ((), .inr (2, true))) => (511927 / 500000)
  | .inr (.inl ((), .inr (3, true))) => (511927 / 500000)
  | .inr (.inl ((), .inr (4, true))) => (511927 / 500000)
  | .inr (.inl ((), .inr (5, true))) => (511927 / 500000)
  | .inr (.inl ((), .inr (6, false))) => (128973 / 125000)
  | .inr (.inl ((), .inr (7, false))) => (128973 / 125000)
  | .inr (.inl ((), .inr (8, false))) => (128973 / 125000)
  | .inr (.inl ((), .inr (9, false))) => (128973 / 125000)
  | .inr (.inl ((), .inr (10, false))) => (128973 / 125000)
  | .inr (.inl ((), .inr (11, false))) => (128973 / 125000)
  | _ => 0

def certificate : UpperCertificate Row ℚ where
  multiplier := multipliers
  rowCap i := ((data.linearProblem.rows i).support (multipliers i)).getD 0
  residualBound := (212717 / 431489000000000000)

def bound : ℚ := (2457015881345019661 / 2373189500000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : data.verifyTransportUpper certificate bound = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem payoff_pieces : ∀ h, (payout h).verifyPieces firstGrid.cell lastGrid.cell = true := by
  decide +kernel

theorem witness_gap :
    0 ≤ bound - (DufetelleMath.Examples.ArchivedSPXPrimal.September1530.Fixings13Autocall.highLaw.price DufetelleMath.Examples.ArchivedSPXPrimal.September1530.Fixings13Autocall.contract) ∧ bound - (DufetelleMath.Examples.ArchivedSPXPrimal.September1530.Fixings13Autocall.highLaw.price DufetelleMath.Examples.ArchivedSPXPrimal.September1530.Fixings13Autocall.contract) ≤ (1 / 100000 : ℚ) := by
  rw [DufetelleMath.Examples.ArchivedSPXPrimal.September1530.Fixings13Autocall.high_price]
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
  | .inl ((), .inl false) => (-128973 / 125000)
  | .inl ((), .inr (.inl (⟨5, _⟩, false))) => (255159725431 / 250000000000)
  | .inl ((), .inr (.inr (.inl ⟨4, _⟩))) => (255159725431 / 250000000000)
  | .inl ((), .inr (.inr (.inl ⟨5, _⟩))) => (-255159725431 / 250000000000)
  | .inl ((), .inr (.inr (.inr ⟨1, _⟩))) => (-1278776490909 / 200000000000)
  | .inl ((), .inr (.inr (.inr ⟨2, _⟩))) => (7374539272727 / 1000000000000)
  | .inr (.inl ((), .inl (0, false))) => (26379 / 25000)
  | .inr (.inl ((), .inl (0, true))) => (189182727273 / 1000000000000)
  | .inr (.inl ((), .inl (1, false))) => (189182727273 / 1000000000000)
  | .inr (.inl ((), .inl (1, true))) => (8793 / 50000)
  | .inr (.inl ((), .inr (0, false))) => (-26379 / 25000)
  | .inr (.inl ((), .inr (1, false))) => (-26379 / 25000)
  | .inr (.inl ((), .inr (2, false))) => (-26379 / 25000)
  | .inr (.inl ((), .inr (3, false))) => (-26379 / 25000)
  | .inr (.inl ((), .inr (4, false))) => (-26379 / 25000)
  | .inr (.inl ((), .inr (5, false))) => (-26379 / 25000)
  | .inr (.inl ((), .inr (6, false))) => (-128973 / 125000)
  | .inr (.inl ((), .inr (7, false))) => (-128973 / 125000)
  | .inr (.inl ((), .inr (8, false))) => (-128973 / 125000)
  | .inr (.inl ((), .inr (9, false))) => (-128973 / 125000)
  | .inr (.inl ((), .inr (10, false))) => (-128973 / 125000)
  | .inr (.inl ((), .inr (11, false))) => (-128973 / 125000)
  | _ => 0

def certificate : UpperCertificate Row ℚ where
  multiplier := multipliers
  rowCap i := ((data.linearProblem.rows i).support (multipliers i)).getD 0
  residualBound := (118567 / 431489000000000000)

def bound : ℚ := (-93302691374992423263671 / 93453829320500000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : data.verifyTransportUpper certificate bound = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem payoff_pieces : ∀ h, (payout h).verifyPieces firstGrid.cell lastGrid.cell = true := by
  decide +kernel

theorem witness_gap :
    0 ≤ bound - (-DufetelleMath.Examples.ArchivedSPXPrimal.September1530.Fixings13Autocall.lowLaw.price DufetelleMath.Examples.ArchivedSPXPrimal.September1530.Fixings13Autocall.contract) ∧ bound - (-DufetelleMath.Examples.ArchivedSPXPrimal.September1530.Fixings13Autocall.lowLaw.price DufetelleMath.Examples.ArchivedSPXPrimal.September1530.Fixings13Autocall.contract) ≤ (1 / 100000 : ℚ) := by
  rw [DufetelleMath.Examples.ArchivedSPXPrimal.September1530.Fixings13Autocall.low_price]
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
  | .inl ((), .inr (.inl (⟨5, _⟩, false))) => (169760092909 / 250000000000)
  | .inl ((), .inr (.inr (.inl ⟨4, _⟩))) => (169760092909 / 250000000000)
  | .inl ((), .inr (.inr (.inl ⟨5, _⟩))) => (-1035786526727 / 500000000000)
  | .inl ((), .inr (.inr (.inr ⟨0, _⟩))) => (102968965909 / 250000000000)
  | .inl ((), .inr (.inr (.inr ⟨1, _⟩))) => (-823751727273 / 1000000000000)
  | .inl ((), .inr (.inr (.inr ⟨2, _⟩))) => (102968965909 / 250000000000)
  | .inl ((), .inr (.inr (.inr ⟨6, _⟩))) => (696266340909 / 500000000000)
  | .inr (.inl (false, .inl (0, false))) => (279098890909 / 200000000000)
  | .inr (.inl (false, .inl (0, true))) => (128973 / 125000)
  | .inr (.inl (false, .inl (1, false))) => (128973 / 125000)
  | .inr (.inl (false, .inl (1, true))) => (128973 / 125000)
  | .inr (.inl (false, .inl (2, false))) => (240409690909 / 200000000000)
  | .inr (.inl (false, .inl (2, true))) => (1189436272727 / 1000000000000)
  | .inr (.inl (false, .inl (3, false))) => (1189436272727 / 1000000000000)
  | .inr (.inl (false, .inl (3, true))) => (578952909091 / 500000000000)
  | .inr (.inl (false, .inl (4, false))) => (578952909091 / 500000000000)
  | .inr (.inl (false, .inl (4, true))) => (281593840909 / 250000000000)
  | .inr (.inl (false, .inl (5, false))) => (281593840909 / 250000000000)
  | .inr (.inl (false, .inl (5, true))) => (1094844909091 / 1000000000000)
  | .inr (.inl (false, .inl (6, false))) => (1094844909091 / 1000000000000)
  | .inr (.inl (false, .inl (6, true))) => (212662890909 / 200000000000)
  | .inr (.inl (false, .inl (7, false))) => (212662890909 / 200000000000)
  | .inr (.inl (false, .inl (7, true))) => (128973 / 125000)
  | .inr (.inl (false, .inl (8, false))) => (128973 / 125000)
  | .inr (.inl (false, .inl (8, true))) => (128973 / 125000)
  | .inr (.inl (false, .inl (9, false))) => (128973 / 125000)
  | .inr (.inl (false, .inl (9, true))) => (128973 / 125000)
  | .inr (.inl (false, .inl (10, false))) => (128973 / 125000)
  | .inr (.inl (false, .inl (10, true))) => (128973 / 125000)
  | .inr (.inl (false, .inl (11, false))) => (128973 / 125000)
  | .inr (.inl (false, .inl (11, true))) => (128973 / 125000)
  | .inr (.inl (false, .inl (12, false))) => (128973 / 125000)
  | .inr (.inl (false, .inr (0, false))) => (-279098890909 / 200000000000)
  | .inr (.inl (false, .inr (0, true))) => (696266340909 / 500000000000)
  | .inr (.inl (false, .inr (1, false))) => (-279098890909 / 200000000000)
  | .inr (.inl (false, .inr (1, true))) => (696266340909 / 500000000000)
  | .inr (.inl (false, .inr (2, false))) => (-279098890909 / 200000000000)
  | .inr (.inl (false, .inr (2, true))) => (696266340909 / 500000000000)
  | .inr (.inl (false, .inr (3, false))) => (-279098890909 / 200000000000)
  | .inr (.inl (false, .inr (3, true))) => (696266340909 / 500000000000)
  | .inr (.inl (false, .inr (4, false))) => (-279098890909 / 200000000000)
  | .inr (.inl (false, .inr (4, true))) => (696266340909 / 500000000000)
  | .inr (.inl (false, .inr (5, false))) => (-279098890909 / 200000000000)
  | .inr (.inl (false, .inr (5, true))) => (696266340909 / 500000000000)
  | .inr (.inl (true, .inl (0, false))) => (1461 / 62500)
  | .inr (.inl (true, .inl (0, true))) => (-842601272727 / 1000000000000)
  | .inr (.inl (true, .inl (1, false))) => (-842601272727 / 1000000000000)
  | .inr (.inl (true, .inl (1, true))) => (-213981 / 250000)
  | .inr (.inl (true, .inl (2, false))) => (-205237690909 / 200000000000)
  | .inr (.inl (true, .inl (2, true))) => (-1022458090909 / 1000000000000)
  | .inr (.inl (true, .inl (3, false))) => (-1022458090909 / 1000000000000)
  | .inr (.inl (true, .inl (3, true))) => (-128973 / 125000)
  | .inr (.inl (true, .inl (4, false))) => (-128973 / 125000)
  | .inr (.inl (true, .inl (4, true))) => (-128973 / 125000)
  | .inr (.inl (true, .inl (5, false))) => (-128973 / 125000)
  | .inr (.inl (true, .inl (5, true))) => (-128973 / 125000)
  | .inr (.inl (true, .inl (6, false))) => (-128973 / 125000)
  | .inr (.inl (true, .inl (6, true))) => (-128973 / 125000)
  | .inr (.inl (true, .inl (7, false))) => (-128973 / 125000)
  | .inr (.inl (true, .inl (7, true))) => (-128973 / 125000)
  | .inr (.inl (true, .inl (8, false))) => (-128973 / 125000)
  | .inr (.inl (true, .inl (8, true))) => (-128973 / 125000)
  | .inr (.inl (true, .inl (9, false))) => (-128973 / 125000)
  | .inr (.inl (true, .inl (9, true))) => (-128973 / 125000)
  | .inr (.inl (true, .inl (10, false))) => (-128973 / 125000)
  | .inr (.inl (true, .inl (10, true))) => (-128973 / 125000)
  | .inr (.inl (true, .inl (11, false))) => (-128973 / 125000)
  | .inr (.inl (true, .inl (11, true))) => (-128973 / 125000)
  | .inr (.inl (true, .inl (12, false))) => (-128973 / 125000)
  | .inr (.inl (true, .inr (0, false))) => (-1461 / 62500)
  | .inr (.inl (true, .inr (1, false))) => (-1461 / 62500)
  | .inr (.inl (true, .inr (2, false))) => (-1461 / 62500)
  | .inr (.inl (true, .inr (3, false))) => (-1461 / 62500)
  | .inr (.inl (true, .inr (4, false))) => (-1461 / 62500)
  | .inr (.inl (true, .inr (5, false))) => (-1461 / 62500)
  | _ => 0

def certificate : UpperCertificate Row ℚ where
  multiplier := multipliers
  rowCap i := ((data.linearProblem.rows i).support (multipliers i)).getD 0
  residualBound := (54921 / 86297800000000000)

def bound : ℚ := (423655608212273355023 / 18690765864100000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : data.verifyTransportUpper certificate bound = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem payoff_pieces : ∀ h, (payout h).verifyPieces firstGrid.cell lastGrid.cell = true := by
  decide +kernel

theorem witness_gap :
    0 ≤ bound - (DufetelleMath.Examples.ArchivedSPXPrimal.September1530.Fixings13Autocall.pairLeft.price DufetelleMath.Examples.ArchivedSPXPrimal.September1530.Fixings13Autocall.contract - DufetelleMath.Examples.ArchivedSPXPrimal.September1530.Fixings13Autocall.pairRight.price DufetelleMath.Examples.ArchivedSPXPrimal.September1530.Fixings13Autocall.contract) ∧ bound - (DufetelleMath.Examples.ArchivedSPXPrimal.September1530.Fixings13Autocall.pairLeft.price DufetelleMath.Examples.ArchivedSPXPrimal.September1530.Fixings13Autocall.contract - DufetelleMath.Examples.ArchivedSPXPrimal.September1530.Fixings13Autocall.pairRight.price DufetelleMath.Examples.ArchivedSPXPrimal.September1530.Fixings13Autocall.contract) ≤ (1 / 100000 : ℚ) := by
  rw [DufetelleMath.Examples.ArchivedSPXPrimal.September1530.Fixings13Autocall.price_gap]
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
  | .inl ((), .inl false) => (1021863 / 1000000)
  | .inl ((), .inr (.inl (⟨4, _⟩, false))) => (490216135571 / 1000000000000)
  | .inl ((), .inr (.inl (⟨5, _⟩, true))) => (49021613557 / 500000000000)
  | .inl ((), .inr (.inr (.inl ⟨3, _⟩))) => (-117651872537 / 200000000000)
  | .inl ((), .inr (.inr (.inl ⟨4, _⟩))) => (49021613557 / 500000000000)
  | .inl ((), .inr (.inr (.inl ⟨5, _⟩))) => (-68537990151 / 125000000000)
  | .inl ((), .inr (.inr (.inr ⟨0, _⟩))) => (67450191719 / 20000000000)
  | .inl ((), .inr (.inr (.inr ⟨1, _⟩))) => (-274456945501 / 50000000000)
  | .inl ((), .inr (.inr (.inr ⟨2, _⟩))) => (3456398530043 / 1000000000000)
  | .inl ((), .inr (.inr (.inr ⟨3, _⟩))) => (-2481679254361 / 1000000000000)
  | .inl ((), .inr (.inr (.inr ⟨4, _⟩))) => (29680306359 / 50000000000)
  | .inl ((), .inr (.inr (.inr ⟨6, _⟩))) => (1194827151 / 6250000000)
  | .inl ((), .inr (.inr (.inr ⟨7, _⟩))) => (44641447131 / 125000000000)
  | .inr (.inl ((), .inl (1, true))) => (9163455473 / 200000000000)
  | .inr (.inl ((), .inl (2, false))) => (9163455473 / 200000000000)
  | .inr (.inl ((), .inl (2, true))) => (76362128941 / 1000000000000)
  | .inr (.inl ((), .inl (3, false))) => (76362128941 / 1000000000000)
  | .inr (.inl ((), .inl (3, true))) => (28436298859 / 1000000000000)
  | .inr (.inl ((), .inl (4, false))) => (28436298859 / 1000000000000)
  | .inr (.inl ((), .inl (4, true))) => (10540980777 / 200000000000)
  | .inr (.inl ((), .inl (5, false))) => (10540980777 / 200000000000)
  | .inr (.inl ((), .inl (5, true))) => (58772055141 / 1000000000000)
  | .inr (.inl ((), .inl (6, false))) => (58772055141 / 1000000000000)
  | .inr (.inl ((), .inl (6, true))) => (16458164783 / 500000000000)
  | .inr (.inl ((), .inl (7, false))) => (16458164783 / 500000000000)
  | .inr (.inl ((), .inl (7, true))) => (20501344919 / 1000000000000)
  | .inr (.inl ((), .inl (8, false))) => (20501344919 / 1000000000000)
  | .inr (.inl ((), .inl (8, true))) => (8086360273 / 1000000000000)
  | .inr (.inl ((), .inl (9, false))) => (8086360273 / 1000000000000)
  | .inr (.inl ((), .inr (0, true))) => (1038520056779 / 1000000000000)
  | .inr (.inl ((), .inr (1, true))) => (1038520056779 / 1000000000000)
  | .inr (.inl ((), .inr (2, true))) => (1038520056779 / 1000000000000)
  | .inr (.inl ((), .inr (3, true))) => (1038520056779 / 1000000000000)
  | .inr (.inl ((), .inr (4, false))) => (117328082657 / 250000000000)
  | .inr (.inl ((), .inr (4, true))) => (68537990151 / 125000000000)
  | .inr (.inl ((), .inr (5, false))) => (117328082657 / 250000000000)
  | .inr (.inl ((), .inr (5, true))) => (68537990151 / 125000000000)
  | .inr (.inl ((), .inr (6, false))) => (117328082657 / 250000000000)
  | .inr (.inl ((), .inr (6, true))) => (68537990151 / 125000000000)
  | .inr (.inl ((), .inr (7, false))) => (1021863 / 1000000)
  | .inr (.inl ((), .inr (8, false))) => (1021863 / 1000000)
  | .inr (.inl ((), .inr (9, false))) => (1021863 / 1000000)
  | .inr (.inl ((), .inr (10, false))) => (1021863 / 1000000)
  | .inr (.inl ((), .inr (11, false))) => (1021863 / 1000000)
  | .inr (.inl ((), .inr (12, false))) => (1021863 / 1000000)
  | _ => 0

def certificate : UpperCertificate Row ℚ where
  multiplier := multipliers
  rowCap i := ((data.linearProblem.rows i).support (multipliers i)).getD 0
  residualBound := (1015541 / 2165845000000000000)

def bound : ℚ := (237692223882554295025961 / 233634573301250000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : data.verifyTransportUpper certificate bound = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem payoff_pieces : ∀ h, (payout h).verifyPieces firstGrid.cell lastGrid.cell = true := by
  decide +kernel

theorem witness_gap :
    0 ≤ bound - (DufetelleMath.Examples.ArchivedSPXPrimal.September1530.Fixings13Memory.highLaw.price DufetelleMath.Examples.ArchivedSPXPrimal.September1530.Fixings13Memory.contract) ∧ bound - (DufetelleMath.Examples.ArchivedSPXPrimal.September1530.Fixings13Memory.highLaw.price DufetelleMath.Examples.ArchivedSPXPrimal.September1530.Fixings13Memory.contract) ≤ (1 / 100000 : ℚ) := by
  rw [DufetelleMath.Examples.ArchivedSPXPrimal.September1530.Fixings13Memory.high_price]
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
  | .inl ((), .inl false) => (-73264768367 / 62500000000)
  | .inl ((), .inl true) => (135534481231 / 1000000000000)
  | .inl ((), .inr (.inl (⟨5, _⟩, true))) => (892903556307 / 1000000000000)
  | .inl ((), .inr (.inl (⟨6, _⟩, false))) => (620434582199 / 1000000000000)
  | .inl ((), .inr (.inr (.inl ⟨0, _⟩))) => (-135534481231 / 1000000000000)
  | .inl ((), .inr (.inr (.inl ⟨3, _⟩))) => (-189342268769 / 250000000000)
  | .inl ((), .inr (.inr (.inl ⟨4, _⟩))) => (1513338138507 / 1000000000000)
  | .inl ((), .inr (.inr (.inl ⟨5, _⟩))) => (-620434582199 / 1000000000000)
  | .inl ((), .inr (.inr (.inr ⟨0, _⟩))) => (6814292143 / 200000000000)
  | .inl ((), .inr (.inr (.inr ⟨1, _⟩))) => (-2799922225823 / 1000000000000)
  | .inl ((), .inr (.inr (.inr ⟨2, _⟩))) => (3882042064521 / 1000000000000)
  | .inl ((), .inr (.inr (.inr ⟨3, _⟩))) => (-887863556307 / 500000000000)
  | .inl ((), .inr (.inr (.inr ⟨4, _⟩))) => (1640192631383 / 1000000000000)
  | .inl ((), .inr (.inr (.inr ⟨10, _⟩))) => (135534481231 / 1000000000000)
  | .inr (.inl ((), .inl (0, false))) => (72292705867 / 62500000000)
  | .inr (.inl ((), .inl (0, true))) => (85510577297 / 500000000000)
  | .inr (.inl ((), .inl (1, false))) => (85510577297 / 500000000000)
  | .inr (.inl ((), .inl (1, true))) => (977 / 6250)
  | .inr (.inl ((), .inl (2, false))) => (2931 / 50000)
  | .inr (.inl ((), .inl (2, true))) => (2931 / 50000)
  | .inr (.inl ((), .inl (3, false))) => (2931 / 50000)
  | .inr (.inl ((), .inl (3, true))) => (2931 / 50000)
  | .inr (.inl ((), .inl (4, false))) => (2931 / 50000)
  | .inr (.inl ((), .inl (4, true))) => (2931 / 50000)
  | .inr (.inl ((), .inl (5, false))) => (22095667671 / 1000000000000)
  | .inr (.inl ((), .inl (5, true))) => (171855193 / 8000000000)
  | .inr (.inl ((), .inl (6, false))) => (171855193 / 8000000000)
  | .inr (.inl ((), .inl (6, true))) => (18413056393 / 1000000000000)
  | .inr (.inl ((), .inl (7, false))) => (18413056393 / 1000000000000)
  | .inr (.inl ((), .inl (7, true))) => (767210683 / 50000000000)
  | .inr (.inl ((), .inl (8, false))) => (767210683 / 50000000000)
  | .inr (.inl ((), .inl (8, true))) => (767210683 / 62500000000)
  | .inr (.inl ((), .inl (9, false))) => (767210683 / 62500000000)
  | .inr (.inl ((), .inl (9, true))) => (2301632049 / 250000000000)
  | .inr (.inl ((), .inl (10, false))) => (2301632049 / 250000000000)
  | .inr (.inl ((), .inl (10, true))) => (767210683 / 125000000000)
  | .inr (.inl ((), .inl (11, false))) => (767210683 / 125000000000)
  | .inr (.inl ((), .inl (11, true))) => (767210683 / 250000000000)
  | .inr (.inl ((), .inl (12, false))) => (767210683 / 250000000000)
  | .inr (.inl ((), .inr (0, false))) => (-72292705867 / 62500000000)
  | .inr (.inl ((), .inr (0, true))) => (135534481231 / 1000000000000)
  | .inr (.inl ((), .inr (1, false))) => (-51781 / 50000)
  | .inr (.inl ((), .inr (2, false))) => (-51781 / 50000)
  | .inr (.inl ((), .inr (3, false))) => (-51781 / 50000)
  | .inr (.inl ((), .inr (4, false))) => (-51781 / 50000)
  | .inr (.inl ((), .inr (5, false))) => (-74152893367 / 62500000000)
  | .inr (.inl ((), .inr (5, true))) => (135534481231 / 1000000000000)
  | .inr (.inl ((), .inr (6, false))) => (-74152893367 / 62500000000)
  | .inr (.inl ((), .inr (6, true))) => (135534481231 / 1000000000000)
  | .inr (.inl ((), .inr (7, false))) => (-73264768367 / 62500000000)
  | .inr (.inl ((), .inr (7, true))) => (135534481231 / 1000000000000)
  | .inr (.inl ((), .inr (8, false))) => (-73264768367 / 62500000000)
  | .inr (.inl ((), .inr (8, true))) => (135534481231 / 1000000000000)
  | .inr (.inl ((), .inr (9, false))) => (-73264768367 / 62500000000)
  | .inr (.inl ((), .inr (9, true))) => (135534481231 / 1000000000000)
  | .inr (.inl ((), .inr (10, false))) => (-73264768367 / 62500000000)
  | .inr (.inl ((), .inr (10, true))) => (135534481231 / 1000000000000)
  | .inr (.inl ((), .inr (11, false))) => (-73264768367 / 62500000000)
  | .inr (.inl ((), .inr (11, true))) => (135534481231 / 1000000000000)
  | .inr (.inl ((), .inr (12, false))) => (-73264768367 / 62500000000)
  | .inr (.inl ((), .inr (12, true))) => (135534481231 / 1000000000000)
  | _ => 0

def certificate : UpperCertificate Row ℚ where
  multiplier := multipliers
  rowCap i := ((data.linearProblem.rows i).support (multipliers i)).getD 0
  residualBound := (1 / 1000000000000)

def bound : ℚ := (-138595083011777667417 / 141062383880000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : data.verifyTransportUpper certificate bound = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem payoff_pieces : ∀ h, (payout h).verifyPieces firstGrid.cell lastGrid.cell = true := by
  decide +kernel

theorem witness_gap :
    0 ≤ bound - (-DufetelleMath.Examples.ArchivedSPXPrimal.September1530.Fixings13Memory.lowLaw.price DufetelleMath.Examples.ArchivedSPXPrimal.September1530.Fixings13Memory.contract) ∧ bound - (-DufetelleMath.Examples.ArchivedSPXPrimal.September1530.Fixings13Memory.lowLaw.price DufetelleMath.Examples.ArchivedSPXPrimal.September1530.Fixings13Memory.contract) ≤ (1 / 100000 : ℚ) := by
  rw [DufetelleMath.Examples.ArchivedSPXPrimal.September1530.Fixings13Memory.low_price]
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
  | .inl ((), .inl false) => (-5922330791 / 62500000000)
  | .inl ((), .inl true) => (85406658139 / 1000000000000)
  | .inl ((), .inr (.inl (⟨4, _⟩, false))) => (13421046279 / 100000000000)
  | .inl ((), .inr (.inl (⟨5, _⟩, true))) => (13421046279 / 500000000000)
  | .inl ((), .inr (.inl (⟨6, _⟩, false))) => (503701308537 / 1000000000000)
  | .inl ((), .inr (.inl (⟨12, _⟩, false))) => (20211073151 / 250000000000)
  | .inl ((), .inr (.inr (.inl ⟨0, _⟩))) => (-73270473439 / 1000000000000)
  | .inl ((), .inr (.inr (.inl ⟨3, _⟩))) => (-40263138837 / 250000000000)
  | .inl ((), .inr (.inr (.inl ⟨4, _⟩))) => (106108680219 / 200000000000)
  | .inl ((), .inr (.inr (.inl ⟨5, _⟩))) => (-1536659823689 / 1000000000000)
  | .inl ((), .inr (.inr (.inr ⟨0, _⟩))) => (290337983521 / 1000000000000)
  | .inl ((), .inr (.inr (.inr ⟨1, _⟩))) => (-6952890749 / 250000000000)
  | .inl ((), .inr (.inr (.inr ⟨2, _⟩))) => (30361173843 / 1000000000000)
  | .inl ((), .inr (.inr (.inr ⟨3, _⟩))) => (-366028534881 / 1000000000000)
  | .inl ((), .inr (.inr (.inr ⟨4, _⟩))) => (30502377907 / 500000000000)
  | .inl ((), .inr (.inr (.inr ⟨5, _⟩))) => (23235725573 / 1000000000000)
  | .inl ((), .inr (.inr (.inr ⟨6, _⟩))) => (307334977627 / 250000000000)
  | .inl ((), .inr (.inr (.inr ⟨10, _⟩))) => (85406658139 / 1000000000000)
  | .inr (.inl (false, .inl (0, false))) => (1261983205113 / 1000000000000)
  | .inr (.inl (false, .inl (0, true))) => (1021863 / 1000000)
  | .inr (.inl (false, .inl (1, false))) => (1021863 / 1000000)
  | .inr (.inl (false, .inl (1, true))) => (1021863 / 1000000)
  | .inr (.inl (false, .inl (2, false))) => (223770490909 / 200000000000)
  | .inr (.inl (false, .inl (2, true))) => (554748469697 / 500000000000)
  | .inr (.inl (false, .inl (3, false))) => (554748469697 / 500000000000)
  | .inr (.inl (false, .inl (3, true))) => (217221630303 / 200000000000)
  | .inr (.inl (false, .inl (4, false))) => (217221630303 / 200000000000)
  | .inr (.inl (false, .inl (4, true))) => (266849280303 / 250000000000)
  | .inr (.inl (false, .inl (5, false))) => (1112093600659 / 1000000000000)
  | .inr (.inl (false, .inl (5, true))) => (11064213059 / 10000000000)
  | .inr (.inl (false, .inl (6, false))) => (11064213059 / 10000000000)
  | .inr (.inl (false, .inl (6, true))) => (107805983211 / 100000000000)
  | .inr (.inl (false, .inl (7, false))) => (107805983211 / 100000000000)
  | .inr (.inl (false, .inl (7, true))) => (1049698358319 / 1000000000000)
  | .inr (.inl (false, .inl (8, false))) => (1049698358319 / 1000000000000)
  | .inr (.inl (false, .inl (8, true))) => (1021863 / 1000000)
  | .inr (.inl (false, .inl (9, false))) => (1021863 / 1000000)
  | .inr (.inl (false, .inl (9, true))) => (1021863 / 1000000)
  | .inr (.inl (false, .inl (10, false))) => (1021863 / 1000000)
  | .inr (.inl (false, .inl (10, true))) => (1021863 / 1000000)
  | .inr (.inl (false, .inl (11, false))) => (1021863 / 1000000)
  | .inr (.inl (false, .inl (11, true))) => (1021863 / 1000000)
  | .inr (.inl (false, .inl (12, false))) => (1021863 / 1000000)
  | .inr (.inl (false, .inl (12, true))) => (1021863 / 1000000)
  | .inr (.inl (false, .inl (13, false))) => (1021863 / 1000000)
  | .inr (.inl (false, .inr (0, false))) => (-1261983205113 / 1000000000000)
  | .inr (.inl (false, .inr (0, true))) => (15657195451 / 12500000000)
  | .inr (.inl (false, .inr (1, false))) => (-1261983205113 / 1000000000000)
  | .inr (.inl (false, .inr (1, true))) => (15657195451 / 12500000000)
  | .inr (.inl (false, .inr (2, false))) => (-1261983205113 / 1000000000000)
  | .inr (.inl (false, .inr (2, true))) => (15657195451 / 12500000000)
  | .inr (.inl (false, .inr (3, false))) => (-1261983205113 / 1000000000000)
  | .inr (.inl (false, .inr (3, true))) => (15657195451 / 12500000000)
  | .inr (.inl (false, .inr (4, false))) => (-207657090909 / 200000000000)
  | .inr (.inl (false, .inr (4, true))) => (64559907197 / 62500000000)
  | .inr (.inl (false, .inr (5, false))) => (-207657090909 / 200000000000)
  | .inr (.inl (false, .inr (5, true))) => (1032958515151 / 1000000000000)
  | .inr (.inl (false, .inr (6, false))) => (-207657090909 / 200000000000)
  | .inr (.inl (false, .inr (6, true))) => (64559907197 / 62500000000)
  | .inr (.inl (false, .inr (12, false))) => (-2014417679 / 500000000000)
  | .inr (.inl (false, .inr (12, true))) => (2281182767 / 500000000000)
  | .inr (.inl (true, .inl (0, false))) => (4950268291 / 62500000000)
  | .inr (.inl (true, .inl (0, true))) => (-425737544749 / 500000000000)
  | .inr (.inl (true, .inl (1, false))) => (-425737544749 / 500000000000)
  | .inr (.inl (true, .inl (1, true))) => (-865543 / 1000000)
  | .inr (.inl (true, .inl (2, false))) => (-192506490909 / 200000000000)
  | .inr (.inl (true, .inl (2, true))) => (-192511109279 / 200000000000)
  | .inr (.inl (true, .inl (3, false))) => (-192511109279 / 200000000000)
  | .inr (.inl (true, .inl (3, true))) => (-963243 / 1000000)
  | .inr (.inl (true, .inl (4, false))) => (-963243 / 1000000)
  | .inr (.inl (true, .inl (4, true))) => (-963243 / 1000000)
  | .inr (.inl (true, .inl (5, false))) => (-503969739723 / 500000000000)
  | .inr (.inl (true, .inl (5, true))) => (-125868117783 / 125000000000)
  | .inr (.inl (true, .inl (6, false))) => (-504163121953 / 500000000000)
  | .inr (.inl (true, .inl (6, true))) => (-202052013241 / 200000000000)
  | .inr (.inl (true, .inl (7, false))) => (-202052013241 / 200000000000)
  | .inr (.inl (true, .inl (7, true))) => (-126524236063 / 125000000000)
  | .inr (.inl (true, .inl (8, false))) => (-126524236063 / 125000000000)
  | .inr (.inl (true, .inl (8, true))) => (-253531927701 / 250000000000)
  | .inr (.inl (true, .inl (9, false))) => (-253531927701 / 250000000000)
  | .inr (.inl (true, .inl (9, true))) => (-1016061533103 / 1000000000000)
  | .inr (.inl (true, .inl (10, false))) => (-1016061533103 / 1000000000000)
  | .inr (.inl (true, .inl (10, true))) => (-508997677701 / 500000000000)
  | .inr (.inl (true, .inl (11, false))) => (-508997677701 / 500000000000)
  | .inr (.inl (true, .inl (11, true))) => (-1019929177701 / 1000000000000)
  | .inr (.inl (true, .inl (12, false))) => (-1019929177701 / 1000000000000)
  | .inr (.inl (true, .inl (12, true))) => (-1021863 / 1000000)
  | .inr (.inl (true, .inl (13, false))) => (-1021863 / 1000000)
  | .inr (.inl (true, .inr (0, false))) => (-4950268291 / 62500000000)
  | .inr (.inl (true, .inr (0, true))) => (73270473439 / 1000000000000)
  | .inr (.inl (true, .inr (1, false))) => (-13757 / 1000000)
  | .inr (.inl (true, .inr (2, false))) => (-13757 / 1000000)
  | .inr (.inl (true, .inr (3, false))) => (-13757 / 1000000)
  | .inr (.inl (true, .inr (4, false))) => (-6810455791 / 62500000000)
  | .inr (.inl (true, .inr (4, true))) => (85406658139 / 1000000000000)
  | .inr (.inl (true, .inr (5, false))) => (-6810455791 / 62500000000)
  | .inr (.inl (true, .inr (5, true))) => (85406658139 / 1000000000000)
  | .inr (.inl (true, .inr (6, false))) => (-6810455791 / 62500000000)
  | .inr (.inl (true, .inr (6, true))) => (85406658139 / 1000000000000)
  | .inr (.inl (true, .inr (7, false))) => (-5922330791 / 62500000000)
  | .inr (.inl (true, .inr (7, true))) => (85406658139 / 1000000000000)
  | .inr (.inl (true, .inr (8, false))) => (-5922330791 / 62500000000)
  | .inr (.inl (true, .inr (8, true))) => (85406658139 / 1000000000000)
  | .inr (.inl (true, .inr (9, false))) => (-5922330791 / 62500000000)
  | .inr (.inl (true, .inr (9, true))) => (85406658139 / 1000000000000)
  | .inr (.inl (true, .inr (10, false))) => (-5922330791 / 62500000000)
  | .inr (.inl (true, .inr (10, true))) => (85406658139 / 1000000000000)
  | .inr (.inl (true, .inr (11, false))) => (-5922330791 / 62500000000)
  | .inr (.inl (true, .inr (11, true))) => (85406658139 / 1000000000000)
  | _ => 0

def certificate : UpperCertificate Row ℚ where
  multiplier := multipliers
  rowCap i := ((data.linearProblem.rows i).support (multipliers i)).getD 0
  residualBound := (14547 / 13919000000000000)

def bound : ℚ := (4121343843149535545277 / 186907658641000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : data.verifyTransportUpper certificate bound = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem payoff_pieces : ∀ h, (payout h).verifyPieces firstGrid.cell lastGrid.cell = true := by
  decide +kernel

theorem witness_gap :
    0 ≤ bound - (DufetelleMath.Examples.ArchivedSPXPrimal.September1530.Fixings13Memory.pairLeft.price DufetelleMath.Examples.ArchivedSPXPrimal.September1530.Fixings13Memory.contract - DufetelleMath.Examples.ArchivedSPXPrimal.September1530.Fixings13Memory.pairRight.price DufetelleMath.Examples.ArchivedSPXPrimal.September1530.Fixings13Memory.contract) ∧ bound - (DufetelleMath.Examples.ArchivedSPXPrimal.September1530.Fixings13Memory.pairLeft.price DufetelleMath.Examples.ArchivedSPXPrimal.September1530.Fixings13Memory.contract - DufetelleMath.Examples.ArchivedSPXPrimal.September1530.Fixings13Memory.pairRight.price DufetelleMath.Examples.ArchivedSPXPrimal.September1530.Fixings13Memory.contract) ≤ (1 / 100000 : ℚ) := by
  rw [DufetelleMath.Examples.ArchivedSPXPrimal.September1530.Fixings13Memory.price_gap]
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
  | .inl ((), .inl false) => (64259 / 62500)
  | .inl ((), .inr (.inr (.inl ⟨5, _⟩))) => (-255847090909 / 250000000000)
  | .inl ((), .inr (.inr (.inr ⟨0, _⟩))) => (2531097 / 250000)
  | .inl ((), .inr (.inr (.inr ⟨1, _⟩))) => (-15606886909091 / 1000000000000)
  | .inl ((), .inr (.inr (.inr ⟨2, _⟩))) => (891822109091 / 200000000000)
  | .inl ((), .inr (.inr (.inr ⟨6, _⟩))) => (475052727273 / 1000000000000)
  | .inl ((), .inr (.inr (.inr ⟨7, _⟩))) => (137083909091 / 250000000000)
  | .inr (.inl ((), .inl (2, false))) => (137545018427 / 1000000000000)
  | .inr (.inl ((), .inl (2, true))) => (128276180229 / 1000000000000)
  | .inr (.inl ((), .inl (3, false))) => (128276180229 / 1000000000000)
  | .inr (.inl ((), .inl (3, true))) => (21020816947 / 200000000000)
  | .inr (.inl ((), .inl (4, false))) => (21020816947 / 200000000000)
  | .inr (.inl ((), .inl (4, true))) => (81931989241 / 1000000000000)
  | .inr (.inl ((), .inl (5, false))) => (81931989241 / 1000000000000)
  | .inr (.inl ((), .inl (5, true))) => (29379946873 / 500000000000)
  | .inr (.inl ((), .inl (6, false))) => (29379946873 / 500000000000)
  | .inr (.inl ((), .inl (6, true))) => (8896949563 / 250000000000)
  | .inr (.inl ((), .inl (7, false))) => (8896949563 / 250000000000)
  | .inr (.inl ((), .inl (7, true))) => (6207851379 / 500000000000)
  | .inr (.inl ((), .inl (8, false))) => (6207851379 / 500000000000)
  | .inr (.inl ((), .inr (0, true))) => (255847090909 / 250000000000)
  | .inr (.inl ((), .inr (1, true))) => (255847090909 / 250000000000)
  | .inr (.inl ((), .inr (2, true))) => (255847090909 / 250000000000)
  | .inr (.inl ((), .inr (3, true))) => (255847090909 / 250000000000)
  | .inr (.inl ((), .inr (4, true))) => (255847090909 / 250000000000)
  | .inr (.inl ((), .inr (5, true))) => (255847090909 / 250000000000)
  | .inr (.inl ((), .inr (6, false))) => (64259 / 62500)
  | .inr (.inl ((), .inr (7, false))) => (64259 / 62500)
  | .inr (.inl ((), .inr (8, false))) => (64259 / 62500)
  | .inr (.inl ((), .inr (9, false))) => (64259 / 62500)
  | .inr (.inl ((), .inr (10, false))) => (64259 / 62500)
  | .inr (.inl ((), .inr (11, false))) => (64259 / 62500)
  | _ => 0

def certificate : UpperCertificate Row ℚ where
  multiplier := multipliers
  rowCap i := ((data.linearProblem.rows i).support (multipliers i)).getD 0
  residualBound := (156123 / 215744500000000000)

def bound : ℚ := (12005552597925876249727 / 11676415956750000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : data.verifyTransportUpper certificate bound = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem payoff_pieces : ∀ h, (payout h).verifyPieces firstGrid.cell lastGrid.cell = true := by
  decide +kernel

theorem witness_gap :
    0 ≤ bound - (DufetelleMath.Examples.ArchivedSPXPrimal.September1530.Fixings23Autocall.highLaw.price DufetelleMath.Examples.ArchivedSPXPrimal.September1530.Fixings23Autocall.contract) ∧ bound - (DufetelleMath.Examples.ArchivedSPXPrimal.September1530.Fixings23Autocall.highLaw.price DufetelleMath.Examples.ArchivedSPXPrimal.September1530.Fixings23Autocall.contract) ≤ (1 / 100000 : ℚ) := by
  rw [DufetelleMath.Examples.ArchivedSPXPrimal.September1530.Fixings23Autocall.high_price]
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
  | .inl ((), .inl false) => (-64259 / 62500)
  | .inl ((), .inr (.inl (⟨5, _⟩, false))) => (591602850091 / 500000000000)
  | .inl ((), .inr (.inr (.inl ⟨4, _⟩))) => (591602850091 / 500000000000)
  | .inl ((), .inr (.inr (.inl ⟨5, _⟩))) => (-591602850091 / 500000000000)
  | .inl ((), .inr (.inr (.inr ⟨1, _⟩))) => (-1278776490909 / 200000000000)
  | .inl ((), .inr (.inr (.inr ⟨2, _⟩))) => (7374539272727 / 1000000000000)
  | .inr (.inl ((), .inl (0, false))) => (26379 / 25000)
  | .inr (.inl ((), .inl (0, true))) => (189182727273 / 1000000000000)
  | .inr (.inl ((), .inl (1, false))) => (189182727273 / 1000000000000)
  | .inr (.inl ((), .inl (1, true))) => (8793 / 50000)
  | .inr (.inl ((), .inr (0, false))) => (-26379 / 25000)
  | .inr (.inl ((), .inr (1, false))) => (-26379 / 25000)
  | .inr (.inl ((), .inr (2, false))) => (-26379 / 25000)
  | .inr (.inl ((), .inr (3, false))) => (-26379 / 25000)
  | .inr (.inl ((), .inr (4, false))) => (-26379 / 25000)
  | .inr (.inl ((), .inr (5, false))) => (-26379 / 25000)
  | .inr (.inl ((), .inr (6, false))) => (-64259 / 62500)
  | .inr (.inl ((), .inr (7, false))) => (-64259 / 62500)
  | .inr (.inl ((), .inr (8, false))) => (-64259 / 62500)
  | .inr (.inl ((), .inr (9, false))) => (-64259 / 62500)
  | .inr (.inl ((), .inr (10, false))) => (-64259 / 62500)
  | .inr (.inl ((), .inr (11, false))) => (-64259 / 62500)
  | _ => 0

def certificate : UpperCertificate Row ℚ where
  multiplier := multipliers
  rowCap i := ((data.linearProblem.rows i).support (multipliers i)).getD 0
  residualBound := (118567 / 431489000000000000)

def bound : ℚ := (-46501291790515821839969 / 46705663827000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : data.verifyTransportUpper certificate bound = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem payoff_pieces : ∀ h, (payout h).verifyPieces firstGrid.cell lastGrid.cell = true := by
  decide +kernel

theorem witness_gap :
    0 ≤ bound - (-DufetelleMath.Examples.ArchivedSPXPrimal.September1530.Fixings23Autocall.lowLaw.price DufetelleMath.Examples.ArchivedSPXPrimal.September1530.Fixings23Autocall.contract) ∧ bound - (-DufetelleMath.Examples.ArchivedSPXPrimal.September1530.Fixings23Autocall.lowLaw.price DufetelleMath.Examples.ArchivedSPXPrimal.September1530.Fixings23Autocall.contract) ≤ (1 / 100000 : ℚ) := by
  rw [DufetelleMath.Examples.ArchivedSPXPrimal.September1530.Fixings23Autocall.low_price]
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
  | .inl ((), .inr (.inl (⟨5, _⟩, false))) => (870093301381 / 1000000000000)
  | .inl ((), .inr (.inr (.inl ⟨4, _⟩))) => (870093301381 / 1000000000000)
  | .inl ((), .inr (.inr (.inl ⟨5, _⟩))) => (-2262625983199 / 1000000000000)
  | .inl ((), .inr (.inr (.inr ⟨0, _⟩))) => (102968965909 / 250000000000)
  | .inl ((), .inr (.inr (.inr ⟨1, _⟩))) => (-823751727273 / 1000000000000)
  | .inl ((), .inr (.inr (.inr ⟨2, _⟩))) => (102968965909 / 250000000000)
  | .inl ((), .inr (.inr (.inr ⟨6, _⟩))) => (696266340909 / 500000000000)
  | .inr (.inl (false, .inl (0, false))) => (278370890909 / 200000000000)
  | .inr (.inl (false, .inl (0, true))) => (64259 / 62500)
  | .inr (.inl (false, .inl (1, false))) => (64259 / 62500)
  | .inr (.inl (false, .inl (1, true))) => (64259 / 62500)
  | .inr (.inl (false, .inl (2, false))) => (239681690909 / 200000000000)
  | .inr (.inl (false, .inl (2, true))) => (1185796272727 / 1000000000000)
  | .inr (.inl (false, .inl (3, false))) => (1185796272727 / 1000000000000)
  | .inr (.inl (false, .inl (3, true))) => (577132909091 / 500000000000)
  | .inr (.inl (false, .inl (4, false))) => (577132909091 / 500000000000)
  | .inr (.inl (false, .inl (4, true))) => (280683840909 / 250000000000)
  | .inr (.inl (false, .inl (5, false))) => (280683840909 / 250000000000)
  | .inr (.inl (false, .inl (5, true))) => (1091204909091 / 1000000000000)
  | .inr (.inl (false, .inl (6, false))) => (1091204909091 / 1000000000000)
  | .inr (.inl (false, .inl (6, true))) => (211934890909 / 200000000000)
  | .inr (.inl (false, .inl (7, false))) => (211934890909 / 200000000000)
  | .inr (.inl (false, .inl (7, true))) => (64259 / 62500)
  | .inr (.inl (false, .inl (8, false))) => (64259 / 62500)
  | .inr (.inl (false, .inl (8, true))) => (64259 / 62500)
  | .inr (.inl (false, .inl (9, false))) => (64259 / 62500)
  | .inr (.inl (false, .inl (9, true))) => (64259 / 62500)
  | .inr (.inl (false, .inl (10, false))) => (64259 / 62500)
  | .inr (.inl (false, .inl (10, true))) => (64259 / 62500)
  | .inr (.inl (false, .inl (11, false))) => (64259 / 62500)
  | .inr (.inl (false, .inl (11, true))) => (64259 / 62500)
  | .inr (.inl (false, .inl (12, false))) => (64259 / 62500)
  | .inr (.inl (false, .inr (0, false))) => (-278370890909 / 200000000000)
  | .inr (.inl (false, .inr (0, true))) => (696266340909 / 500000000000)
  | .inr (.inl (false, .inr (1, false))) => (-278370890909 / 200000000000)
  | .inr (.inl (false, .inr (1, true))) => (696266340909 / 500000000000)
  | .inr (.inl (false, .inr (2, false))) => (-278370890909 / 200000000000)
  | .inr (.inl (false, .inr (2, true))) => (696266340909 / 500000000000)
  | .inr (.inl (false, .inr (3, false))) => (-278370890909 / 200000000000)
  | .inr (.inl (false, .inr (3, true))) => (696266340909 / 500000000000)
  | .inr (.inl (false, .inr (4, false))) => (-278370890909 / 200000000000)
  | .inr (.inl (false, .inr (4, true))) => (696266340909 / 500000000000)
  | .inr (.inl (false, .inr (5, false))) => (-278370890909 / 200000000000)
  | .inr (.inl (false, .inr (5, true))) => (696266340909 / 500000000000)
  | .inr (.inl (true, .inl (0, false))) => (3377 / 125000)
  | .inr (.inl (true, .inl (0, true))) => (-838961272727 / 1000000000000)
  | .inr (.inl (true, .inl (1, false))) => (-838961272727 / 1000000000000)
  | .inr (.inl (true, .inl (1, true))) => (-213071 / 250000)
  | .inr (.inl (true, .inl (2, false))) => (-204509690909 / 200000000000)
  | .inr (.inl (true, .inl (2, true))) => (-1018818090909 / 1000000000000)
  | .inr (.inl (true, .inl (3, false))) => (-1018818090909 / 1000000000000)
  | .inr (.inl (true, .inl (3, true))) => (-64259 / 62500)
  | .inr (.inl (true, .inl (4, false))) => (-64259 / 62500)
  | .inr (.inl (true, .inl (4, true))) => (-64259 / 62500)
  | .inr (.inl (true, .inl (5, false))) => (-64259 / 62500)
  | .inr (.inl (true, .inl (5, true))) => (-64259 / 62500)
  | .inr (.inl (true, .inl (6, false))) => (-64259 / 62500)
  | .inr (.inl (true, .inl (6, true))) => (-64259 / 62500)
  | .inr (.inl (true, .inl (7, false))) => (-64259 / 62500)
  | .inr (.inl (true, .inl (7, true))) => (-64259 / 62500)
  | .inr (.inl (true, .inl (8, false))) => (-64259 / 62500)
  | .inr (.inl (true, .inl (8, true))) => (-64259 / 62500)
  | .inr (.inl (true, .inl (9, false))) => (-64259 / 62500)
  | .inr (.inl (true, .inl (9, true))) => (-64259 / 62500)
  | .inr (.inl (true, .inl (10, false))) => (-64259 / 62500)
  | .inr (.inl (true, .inl (10, true))) => (-64259 / 62500)
  | .inr (.inl (true, .inl (11, false))) => (-64259 / 62500)
  | .inr (.inl (true, .inl (11, true))) => (-64259 / 62500)
  | .inr (.inl (true, .inl (12, false))) => (-64259 / 62500)
  | .inr (.inl (true, .inr (0, false))) => (-3377 / 125000)
  | .inr (.inl (true, .inr (1, false))) => (-3377 / 125000)
  | .inr (.inl (true, .inr (2, false))) => (-3377 / 125000)
  | .inr (.inl (true, .inr (3, false))) => (-3377 / 125000)
  | .inr (.inl (true, .inr (4, false))) => (-3377 / 125000)
  | .inr (.inl (true, .inr (5, false))) => (-3377 / 125000)
  | _ => 0

def certificate : UpperCertificate Row ℚ where
  multiplier := multipliers
  rowCap i := ((data.linearProblem.rows i).support (multipliers i)).getD 0
  residualBound := (54921 / 86297800000000000)

def bound : ℚ := (305237149688454426227 / 18682265530800000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : data.verifyTransportUpper certificate bound = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem payoff_pieces : ∀ h, (payout h).verifyPieces firstGrid.cell lastGrid.cell = true := by
  decide +kernel

theorem witness_gap :
    0 ≤ bound - (DufetelleMath.Examples.ArchivedSPXPrimal.September1530.Fixings23Autocall.pairLeft.price DufetelleMath.Examples.ArchivedSPXPrimal.September1530.Fixings23Autocall.contract - DufetelleMath.Examples.ArchivedSPXPrimal.September1530.Fixings23Autocall.pairRight.price DufetelleMath.Examples.ArchivedSPXPrimal.September1530.Fixings23Autocall.contract) ∧ bound - (DufetelleMath.Examples.ArchivedSPXPrimal.September1530.Fixings23Autocall.pairLeft.price DufetelleMath.Examples.ArchivedSPXPrimal.September1530.Fixings23Autocall.contract - DufetelleMath.Examples.ArchivedSPXPrimal.September1530.Fixings23Autocall.pairRight.price DufetelleMath.Examples.ArchivedSPXPrimal.September1530.Fixings23Autocall.contract) ≤ (1 / 100000 : ℚ) := by
  rw [DufetelleMath.Examples.ArchivedSPXPrimal.September1530.Fixings23Autocall.price_gap]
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
  | .inl ((), .inl false) => (509129 / 500000)
  | .inl ((), .inr (.inl (⟨3, _⟩, false))) => (419528261103 / 1000000000000)
  | .inl ((), .inr (.inl (⟨4, _⟩, false))) => (400126924669 / 500000000000)
  | .inl ((), .inr (.inl (⟨5, _⟩, true))) => (40012692467 / 250000000000)
  | .inl ((), .inr (.inr (.inl ⟨2, _⟩))) => (419528261103 / 1000000000000)
  | .inl ((), .inr (.inr (.inl ⟨3, _⟩))) => (-480152309603 / 500000000000)
  | .inl ((), .inr (.inr (.inl ⟨4, _⟩))) => (40012692467 / 250000000000)
  | .inl ((), .inr (.inr (.inl ⟨5, _⟩))) => (-2013221861 / 3125000000)
  | .inl ((), .inr (.inr (.inr ⟨0, _⟩))) => (4267698805481 / 1000000000000)
  | .inl ((), .inr (.inr (.inr ⟨1, _⟩))) => (-6876701721401 / 1000000000000)
  | .inl ((), .inr (.inr (.inr ⟨2, _⟩))) => (4153944052753 / 1000000000000)
  | .inl ((), .inr (.inr (.inr ⟨3, _⟩))) => (-1541938632353 / 500000000000)
  | .inl ((), .inr (.inr (.inr ⟨4, _⟩))) => (894705132353 / 1000000000000)
  | .inl ((), .inr (.inr (.inr ⟨6, _⟩))) => (6699802201 / 25000000000)
  | .inl ((), .inr (.inr (.inr ⟨7, _⟩))) => (9405972687 / 25000000000)
  | .inr (.inl ((), .inl (1, true))) => (1159577667 / 20000000000)
  | .inr (.inl ((), .inl (2, false))) => (1159577667 / 20000000000)
  | .inr (.inl ((), .inl (2, true))) => (386525889 / 4000000000)
  | .inr (.inl ((), .inl (3, false))) => (386525889 / 4000000000)
  | .inr (.inl ((), .inl (3, true))) => (37557061341 / 1000000000000)
  | .inr (.inl ((), .inl (4, false))) => (37557061341 / 1000000000000)
  | .inr (.inl ((), .inl (4, true))) => (65542154647 / 1000000000000)
  | .inr (.inl ((), .inl (5, false))) => (65542154647 / 1000000000000)
  | .inr (.inl ((), .inl (5, true))) => (36269213987 / 500000000000)
  | .inr (.inl ((), .inl (6, false))) => (36269213987 / 500000000000)
  | .inr (.inl ((), .inl (6, true))) => (376930299 / 10000000000)
  | .inr (.inl ((), .inl (7, false))) => (376930299 / 10000000000)
  | .inr (.inl ((), .inl (7, true))) => (1155300709 / 50000000000)
  | .inr (.inl ((), .inl (8, false))) => (1155300709 / 50000000000)
  | .inr (.inl ((), .inl (8, true))) => (8518998459 / 1000000000000)
  | .inr (.inl ((), .inl (9, false))) => (8518998459 / 1000000000000)
  | .inr (.inl ((), .inr (0, true))) => (204991316751 / 200000000000)
  | .inr (.inl ((), .inr (1, true))) => (204991316751 / 200000000000)
  | .inr (.inl ((), .inr (2, true))) => (204991316751 / 200000000000)
  | .inr (.inl ((), .inr (3, true))) => (204991316751 / 200000000000)
  | .inr (.inl ((), .inr (4, false))) => (185516647059 / 500000000000)
  | .inr (.inl ((), .inr (4, true))) => (2013221861 / 3125000000)
  | .inr (.inl ((), .inr (5, false))) => (185516647059 / 500000000000)
  | .inr (.inl ((), .inr (5, true))) => (2013221861 / 3125000000)
  | .inr (.inl ((), .inr (6, false))) => (185516647059 / 500000000000)
  | .inr (.inl ((), .inr (6, true))) => (2013221861 / 3125000000)
  | .inr (.inl ((), .inr (7, false))) => (509129 / 500000)
  | .inr (.inl ((), .inr (8, false))) => (509129 / 500000)
  | .inr (.inl ((), .inr (9, false))) => (509129 / 500000)
  | .inr (.inl ((), .inr (10, false))) => (509129 / 500000)
  | .inr (.inl ((), .inr (11, false))) => (509129 / 500000)
  | .inr (.inl ((), .inr (12, false))) => (509129 / 500000)
  | _ => 0

def certificate : UpperCertificate Row ℚ where
  multiplier := multipliers
  rowCap i := ((data.linearProblem.rows i).support (multipliers i)).getD 0
  residualBound := (53419 / 107872250000000000)

def bound : ℚ := (23595669811687946387189 / 23352831913500000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : data.verifyTransportUpper certificate bound = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem payoff_pieces : ∀ h, (payout h).verifyPieces firstGrid.cell lastGrid.cell = true := by
  decide +kernel

theorem witness_gap :
    0 ≤ bound - (DufetelleMath.Examples.ArchivedSPXPrimal.September1530.Fixings23Memory.highLaw.price DufetelleMath.Examples.ArchivedSPXPrimal.September1530.Fixings23Memory.contract) ∧ bound - (DufetelleMath.Examples.ArchivedSPXPrimal.September1530.Fixings23Memory.highLaw.price DufetelleMath.Examples.ArchivedSPXPrimal.September1530.Fixings23Memory.contract) ≤ (1 / 100000 : ℚ) := by
  rw [DufetelleMath.Examples.ArchivedSPXPrimal.September1530.Fixings23Memory.high_price]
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
  | .inl ((), .inl false) => (-509129 / 500000)
  | .inl ((), .inr (.inl (⟨5, _⟩, true))) => (324729 / 250000)
  | .inl ((), .inr (.inl (⟨6, _⟩, false))) => (775635658507 / 1000000000000)
  | .inl ((), .inr (.inr (.inl ⟨3, _⟩))) => (-324729 / 250000)
  | .inl ((), .inr (.inr (.inl ⟨4, _⟩))) => (2074551658507 / 1000000000000)
  | .inl ((), .inr (.inr (.inl ⟨5, _⟩))) => (-775635658507 / 1000000000000)
  | .inl ((), .inr (.inr (.inr ⟨1, _⟩))) => (-588394090909 / 200000000000)
  | .inl ((), .inr (.inr (.inr ⟨2, _⟩))) => (3922627272727 / 1000000000000)
  | .inl ((), .inr (.inr (.inr ⟨3, _⟩))) => (-1294467 / 1000000)
  | .inl ((), .inr (.inr (.inr ⟨4, _⟩))) => (1294467 / 1000000)
  | .inr (.inl ((), .inl (0, false))) => (100631 / 100000)
  | .inr (.inl ((), .inl (0, true))) => (140332727273 / 1000000000000)
  | .inr (.inl ((), .inl (1, false))) => (140332727273 / 1000000000000)
  | .inr (.inl ((), .inl (1, true))) => (12701 / 100000)
  | .inr (.inl ((), .inl (2, false))) => (2931 / 100000)
  | .inr (.inl ((), .inl (2, true))) => (2931 / 100000)
  | .inr (.inl ((), .inl (3, false))) => (2931 / 100000)
  | .inr (.inl ((), .inl (3, true))) => (2931 / 100000)
  | .inr (.inl ((), .inl (4, false))) => (2931 / 100000)
  | .inr (.inl ((), .inl (4, true))) => (2931 / 100000)
  | .inr (.inl ((), .inr (0, false))) => (-100631 / 100000)
  | .inr (.inl ((), .inr (1, false))) => (-100631 / 100000)
  | .inr (.inl ((), .inr (2, false))) => (-100631 / 100000)
  | .inr (.inl ((), .inr (3, false))) => (-100631 / 100000)
  | .inr (.inl ((), .inr (4, false))) => (-100631 / 100000)
  | .inr (.inl ((), .inr (5, false))) => (-16187 / 15625)
  | .inr (.inl ((), .inr (6, false))) => (-16187 / 15625)
  | .inr (.inl ((), .inr (7, false))) => (-509129 / 500000)
  | .inr (.inl ((), .inr (8, false))) => (-509129 / 500000)
  | .inr (.inl ((), .inr (9, false))) => (-509129 / 500000)
  | .inr (.inl ((), .inr (10, false))) => (-509129 / 500000)
  | .inr (.inl ((), .inr (11, false))) => (-509129 / 500000)
  | .inr (.inl ((), .inr (12, false))) => (-509129 / 500000)
  | _ => 0

def certificate : UpperCertificate Row ℚ where
  multiplier := multipliers
  rowCap i := ((data.linearProblem.rows i).support (multipliers i)).getD 0
  residualBound := (118567 / 431489000000000000)

def bound : ℚ := (-91509973406400402987563 / 93411327654000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : data.verifyTransportUpper certificate bound = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem payoff_pieces : ∀ h, (payout h).verifyPieces firstGrid.cell lastGrid.cell = true := by
  decide +kernel

theorem witness_gap :
    0 ≤ bound - (-DufetelleMath.Examples.ArchivedSPXPrimal.September1530.Fixings23Memory.lowLaw.price DufetelleMath.Examples.ArchivedSPXPrimal.September1530.Fixings23Memory.contract) ∧ bound - (-DufetelleMath.Examples.ArchivedSPXPrimal.September1530.Fixings23Memory.lowLaw.price DufetelleMath.Examples.ArchivedSPXPrimal.September1530.Fixings23Memory.contract) ≤ (1 / 100000 : ℚ) := by
  rw [DufetelleMath.Examples.ArchivedSPXPrimal.September1530.Fixings23Memory.low_price]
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
  | .inl ((), .inl false) => (-18585589471 / 1000000000000)
  | .inl ((), .inl true) => (4187891617 / 250000000000)
  | .inl ((), .inr (.inl (⟨4, _⟩, false))) => (301528196419 / 1000000000000)
  | .inl ((), .inr (.inl (⟨5, _⟩, true))) => (15076409821 / 250000000000)
  | .inl ((), .inr (.inl (⟨6, _⟩, false))) => (307249720369 / 500000000000)
  | .inl ((), .inr (.inl (⟨12, _⟩, false))) => (4187891617 / 250000000000)
  | .inl ((), .inr (.inr (.inl ⟨3, _⟩))) => (-361833835703 / 1000000000000)
  | .inl ((), .inr (.inr (.inl ⟨4, _⟩))) => (337402540011 / 500000000000)
  | .inl ((), .inr (.inr (.inl ⟨5, _⟩))) => (-31959386403 / 20000000000)
  | .inl ((), .inr (.inr (.inr ⟨0, _⟩))) => (160546412059 / 500000000000)
  | .inl ((), .inr (.inr (.inr ⟨1, _⟩))) => (-1181866941 / 3906250000)
  | .inl ((), .inr (.inr (.inr ⟨2, _⟩))) => (149872437833 / 500000000000)
  | .inl ((), .inr (.inr (.inr ⟨3, _⟩))) => (-201018797613 / 500000000000)
  | .inl ((), .inr (.inr (.inr ⟨4, _⟩))) => (67006265871 / 1000000000000)
  | .inl ((), .inr (.inr (.inr ⟨5, _⟩))) => (318279762887 / 1000000000000)
  | .inl ((), .inr (.inr (.inr ⟨6, _⟩))) => (245867469853 / 250000000000)
  | .inl ((), .inr (.inr (.inr ⟨10, _⟩))) => (4187891617 / 250000000000)
  | .inr (.inl (false, .inl (0, false))) => (81352842017 / 62500000000)
  | .inr (.inl (false, .inl (0, true))) => (203620349261 / 200000000000)
  | .inr (.inl (false, .inl (1, false))) => (203620349261 / 200000000000)
  | .inr (.inl (false, .inl (1, true))) => (203620349261 / 200000000000)
  | .inr (.inl (false, .inl (2, false))) => (1111439535137 / 1000000000000)
  | .inr (.inl (false, .inl (2, true))) => (1100132947609 / 1000000000000)
  | .inr (.inl (false, .inl (3, false))) => (1100132947609 / 1000000000000)
  | .inr (.inl (false, .inl (3, true))) => (269466176837 / 250000000000)
  | .inr (.inl (false, .inl (4, false))) => (269466176837 / 250000000000)
  | .inr (.inl (false, .inl (4, true))) => (53002505757 / 50000000000)
  | .inr (.inl (false, .inl (5, false))) => (1105214760851 / 1000000000000)
  | .inr (.inl (false, .inl (5, true))) => (1099319781371 / 1000000000000)
  | .inr (.inl (false, .inl (6, false))) => (1099319781371 / 1000000000000)
  | .inr (.inl (false, .inl (6, true))) => (1069844883969 / 1000000000000)
  | .inr (.inl (false, .inl (7, false))) => (1069844883969 / 1000000000000)
  | .inr (.inl (false, .inl (7, true))) => (520184993283 / 500000000000)
  | .inr (.inl (false, .inl (8, false))) => (520184993283 / 500000000000)
  | .inr (.inl (false, .inl (8, true))) => (203620349261 / 200000000000)
  | .inr (.inl (false, .inl (9, false))) => (203620349261 / 200000000000)
  | .inr (.inl (false, .inl (9, true))) => (203620349261 / 200000000000)
  | .inr (.inl (false, .inl (10, false))) => (203620349261 / 200000000000)
  | .inr (.inl (false, .inl (10, true))) => (203620349261 / 200000000000)
  | .inr (.inl (false, .inl (11, false))) => (203620349261 / 200000000000)
  | .inr (.inl (false, .inl (11, true))) => (203620349261 / 200000000000)
  | .inr (.inl (false, .inl (12, false))) => (203620349261 / 200000000000)
  | .inr (.inl (false, .inl (12, true))) => (203620349261 / 200000000000)
  | .inr (.inl (false, .inl (13, false))) => (203620349261 / 200000000000)
  | .inr (.inl (false, .inr (0, false))) => (-81352842017 / 62500000000)
  | .inr (.inl (false, .inr (0, true))) => (1301749642299 / 1000000000000)
  | .inr (.inl (false, .inr (1, false))) => (-81352842017 / 62500000000)
  | .inr (.inl (false, .inr (1, true))) => (1301749642299 / 1000000000000)
  | .inr (.inl (false, .inr (2, false))) => (-81352842017 / 62500000000)
  | .inr (.inl (false, .inr (2, true))) => (1301749642299 / 1000000000000)
  | .inr (.inl (false, .inr (3, false))) => (-81352842017 / 62500000000)
  | .inr (.inl (false, .inr (3, true))) => (1301749642299 / 1000000000000)
  | .inr (.inl (false, .inr (4, false))) => (-492102279019 / 500000000000)
  | .inr (.inl (false, .inr (4, true))) => (245867469853 / 250000000000)
  | .inr (.inl (false, .inr (5, false))) => (-492102279019 / 500000000000)
  | .inr (.inl (false, .inr (5, true))) => (245867469853 / 250000000000)
  | .inr (.inl (false, .inr (6, false))) => (-492102279019 / 500000000000)
  | .inr (.inl (false, .inr (6, true))) => (245867469853 / 250000000000)
  | .inr (.inl (false, .inr (7, false))) => (31250739 / 200000000000)
  | .inr (.inl (false, .inr (8, false))) => (31250739 / 200000000000)
  | .inr (.inl (false, .inr (9, false))) => (31250739 / 200000000000)
  | .inr (.inl (false, .inr (10, false))) => (31250739 / 200000000000)
  | .inr (.inl (false, .inr (11, false))) => (31250739 / 200000000000)
  | .inr (.inl (false, .inr (12, false))) => (31250739 / 200000000000)
  | .inr (.inl (true, .inl (0, false))) => (1358768633 / 200000000000)
  | .inr (.inl (true, .inl (0, true))) => (-429591714781 / 500000000000)
  | .inr (.inl (true, .inl (1, false))) => (-429591714781 / 500000000000)
  | .inr (.inl (true, .inl (1, true))) => (-174501231367 / 200000000000)
  | .inr (.inl (true, .inl (2, false))) => (-482921972833 / 500000000000)
  | .inr (.inl (true, .inl (2, true))) => (-1505342463 / 1562500000)
  | .inr (.inl (true, .inl (3, false))) => (-1505342463 / 1562500000)
  | .inr (.inl (true, .inl (3, true))) => (-194041231367 / 200000000000)
  | .inr (.inl (true, .inl (4, false))) => (-194041231367 / 200000000000)
  | .inr (.inl (true, .inl (4, true))) => (-194041231367 / 200000000000)
  | .inr (.inl (true, .inl (5, false))) => (-1015370802547 / 1000000000000)
  | .inr (.inl (true, .inl (5, true))) => (-203089332419 / 200000000000)
  | .inr (.inl (true, .inl (6, false))) => (-506964735559 / 500000000000)
  | .inr (.inl (true, .inl (6, true))) => (-6348912249 / 6250000000)
  | .inr (.inl (true, .inl (7, false))) => (-6348912249 / 6250000000)
  | .inr (.inl (true, .inl (7, true))) => (-63512828599 / 62500000000)
  | .inr (.inl (true, .inl (8, false))) => (-63512828599 / 62500000000)
  | .inr (.inl (true, .inl (8, true))) => (-15884133677 / 15625000000)
  | .inr (.inl (true, .inl (9, false))) => (-15884133677 / 15625000000)
  | .inr (.inl (true, .inl (9, true))) => (-1016963853073 / 1000000000000)
  | .inr (.inl (true, .inl (10, false))) => (-1016963853073 / 1000000000000)
  | .inr (.inl (true, .inl (10, true))) => (-1017343150817 / 1000000000000)
  | .inr (.inl (true, .inl (11, false))) => (-1017343150817 / 1000000000000)
  | .inr (.inl (true, .inl (11, true))) => (-1017722448561 / 1000000000000)
  | .inr (.inl (true, .inl (12, false))) => (-1017722448561 / 1000000000000)
  | .inr (.inl (true, .inl (12, true))) => (-203620349261 / 200000000000)
  | .inr (.inl (true, .inl (13, false))) => (-203620349261 / 200000000000)
  | .inr (.inl (true, .inr (0, false))) => (-1358768633 / 200000000000)
  | .inr (.inl (true, .inr (1, false))) => (-1358768633 / 200000000000)
  | .inr (.inl (true, .inr (2, false))) => (-1358768633 / 200000000000)
  | .inr (.inl (true, .inr (3, false))) => (-1358768633 / 200000000000)
  | .inr (.inl (true, .inr (4, false))) => (-7290368633 / 200000000000)
  | .inr (.inl (true, .inr (4, true))) => (4187891617 / 250000000000)
  | .inr (.inl (true, .inr (5, false))) => (-7290368633 / 200000000000)
  | .inr (.inl (true, .inr (5, true))) => (4187891617 / 250000000000)
  | .inr (.inl (true, .inr (6, false))) => (-7290368633 / 200000000000)
  | .inr (.inl (true, .inr (6, true))) => (4187891617 / 250000000000)
  | .inr (.inl (true, .inr (7, false))) => (-3748368633 / 200000000000)
  | .inr (.inl (true, .inr (7, true))) => (4187891617 / 250000000000)
  | .inr (.inl (true, .inr (8, false))) => (-3748368633 / 200000000000)
  | .inr (.inl (true, .inr (8, true))) => (4187891617 / 250000000000)
  | .inr (.inl (true, .inr (9, false))) => (-3748368633 / 200000000000)
  | .inr (.inl (true, .inr (9, true))) => (4187891617 / 250000000000)
  | .inr (.inl (true, .inr (10, false))) => (-3748368633 / 200000000000)
  | .inr (.inl (true, .inr (10, true))) => (4187891617 / 250000000000)
  | .inr (.inl (true, .inr (11, false))) => (-3748368633 / 200000000000)
  | .inr (.inl (true, .inr (11, true))) => (4187891617 / 250000000000)
  | _ => 0

def certificate : UpperCertificate Row ℚ where
  multiplier := multipliers
  rowCap i := ((data.linearProblem.rows i).support (multipliers i)).getD 0
  residualBound := (1 / 1000000000000)

def bound : ℚ := (75906896956704889871 / 4670566382700000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : data.verifyTransportUpper certificate bound = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem payoff_pieces : ∀ h, (payout h).verifyPieces firstGrid.cell lastGrid.cell = true := by
  decide +kernel

theorem witness_gap :
    0 ≤ bound - (DufetelleMath.Examples.ArchivedSPXPrimal.September1530.Fixings23Memory.pairLeft.price DufetelleMath.Examples.ArchivedSPXPrimal.September1530.Fixings23Memory.contract - DufetelleMath.Examples.ArchivedSPXPrimal.September1530.Fixings23Memory.pairRight.price DufetelleMath.Examples.ArchivedSPXPrimal.September1530.Fixings23Memory.contract) ∧ bound - (DufetelleMath.Examples.ArchivedSPXPrimal.September1530.Fixings23Memory.pairLeft.price DufetelleMath.Examples.ArchivedSPXPrimal.September1530.Fixings23Memory.contract - DufetelleMath.Examples.ArchivedSPXPrimal.September1530.Fixings23Memory.pairRight.price DufetelleMath.Examples.ArchivedSPXPrimal.September1530.Fixings23Memory.contract) ≤ (1 / 100000 : ℚ) := by
  rw [DufetelleMath.Examples.ArchivedSPXPrimal.September1530.Fixings23Memory.price_gap]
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

end DufetelleMath.Examples.ArchivedSPXDual.September1530
