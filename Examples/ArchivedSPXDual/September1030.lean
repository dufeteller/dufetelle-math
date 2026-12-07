import Examples.ArchivedSPXDual.Common
import Examples.ArchivedSPXPrimal.September1030

/-! SPX continuous upper certificates. Regenerate with `scripts/import_v13_spx_duals.py`. -/

namespace DufetelleMath.Examples.ArchivedSPXDual.September1030

open DufetelleMath.MeasureTheory DufetelleMath.MathematicalFinance DufetelleMath.Optimization

open DufetelleMath.Examples.ArchivedSPXPrimal

open DufetelleMath.Examples.ArchivedSPXPrimal.September1030

namespace Fixings01Autocall

def firstGrid : RationalCutGrid 11 where
  cut := ![
    0,
    (776451 / 871694),
    (398180 / 435847),
    (816269 / 871694),
    (418089 / 435847),
    (856087 / 871694),
    (437998 / 435847),
    (895905 / 871694),
    (457907 / 435847),
    (935723 / 871694),
    (477816 / 435847),
    (975541 / 871694)]
  zero := by decide +kernel
  increasing := by unfold StrictMono; decide +kernel

def lastGrid : RationalCutGrid 12 where
  cut := ![
    0,
    (257699 / 290192),
    (654159 / 725480),
    (99115 / 108822),
    (812743 / 870576),
    (19823 / 20728),
    (852389 / 870576),
    (218053 / 217644),
    (297345 / 290192),
    (455929 / 435288),
    (931681 / 870576),
    (19823 / 18137),
    (138761 / 124368)]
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
  | .inl ((), .inl false) => (258817 / 250000)
  | .inl ((), .inr (.inl (⟨6, _⟩, true))) => (398953 / 625000)
  | .inl ((), .inr (.inr (.inl ⟨5, _⟩))) => (-210377 / 125000)
  | .inl ((), .inr (.inr (.inl ⟨6, _⟩))) => (398953 / 625000)
  | .inl ((), .inr (.inr (.inr ⟨0, _⟩))) => (1469097 / 156250)
  | .inl ((), .inr (.inr (.inr ⟨1, _⟩))) => (-1142631 / 78125)
  | .inl ((), .inr (.inr (.inr ⟨2, _⟩))) => (326466 / 78125)
  | .inl ((), .inr (.inr (.inr ⟨6, _⟩))) => (163233 / 156250)
  | .inr (.inl ((), .inl (2, false))) => (1605663 / 12500000)
  | .inr (.inl ((), .inl (2, true))) => (59469 / 500000)
  | .inr (.inl ((), .inl (3, false))) => (59469 / 500000)
  | .inr (.inl ((), .inl (3, true))) => (59469 / 625000)
  | .inr (.inl ((), .inl (4, false))) => (59469 / 625000)
  | .inr (.inl ((), .inl (4, true))) => (178407 / 2500000)
  | .inr (.inl ((), .inl (5, false))) => (178407 / 2500000)
  | .inr (.inl ((), .inl (5, true))) => (59469 / 1250000)
  | .inr (.inl ((), .inl (6, false))) => (59469 / 1250000)
  | .inr (.inl ((), .inl (6, true))) => (59469 / 2500000)
  | .inr (.inl ((), .inl (7, false))) => (59469 / 2500000)
  | .inr (.inl ((), .inr (0, true))) => (163233 / 156250)
  | .inr (.inl ((), .inr (1, true))) => (163233 / 156250)
  | .inr (.inl ((), .inr (2, true))) => (163233 / 156250)
  | .inr (.inl ((), .inr (3, true))) => (163233 / 156250)
  | .inr (.inl ((), .inr (4, true))) => (163233 / 156250)
  | .inr (.inl ((), .inr (5, true))) => (163233 / 156250)
  | .inr (.inl ((), .inr (6, false))) => (258817 / 250000)
  | .inr (.inl ((), .inr (7, false))) => (258817 / 250000)
  | .inr (.inl ((), .inr (8, false))) => (258817 / 250000)
  | .inr (.inl ((), .inr (9, false))) => (258817 / 250000)
  | .inr (.inl ((), .inr (10, false))) => (258817 / 250000)
  | .inr (.inl ((), .inr (11, false))) => (258817 / 250000)
  | _ => 0

def certificate : UpperCertificate Row ℚ where
  multiplier := multipliers
  rowCap i := ((data.linearProblem.rows i).support (multipliers i)).getD 0
  residualBound := 0

def bound : ℚ := (114938977311 / 108961750000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : data.verifyTransportUpper certificate bound = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem payoff_pieces : ∀ h, (payout h).verifyPieces firstGrid.cell lastGrid.cell = true := by
  decide +kernel

theorem witness_gap :
    0 ≤ bound - (DufetelleMath.Examples.ArchivedSPXPrimal.September1030.Fixings01Autocall.highLaw.price DufetelleMath.Examples.ArchivedSPXPrimal.September1030.Fixings01Autocall.contract) ∧ bound - (DufetelleMath.Examples.ArchivedSPXPrimal.September1030.Fixings01Autocall.highLaw.price DufetelleMath.Examples.ArchivedSPXPrimal.September1030.Fixings01Autocall.contract) ≤ (1 / 100000 : ℚ) := by
  rw [DufetelleMath.Examples.ArchivedSPXPrimal.September1030.Fixings01Autocall.high_price]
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
  | .inl ((), .inl false) => (-258817 / 250000)
  | .inl ((), .inr (.inl (⟨5, _⟩, false))) => (1540055490281 / 1000000000000)
  | .inl ((), .inr (.inr (.inl ⟨4, _⟩))) => (1540055490281 / 1000000000000)
  | .inl ((), .inr (.inr (.inl ⟨5, _⟩))) => (-1540055490281 / 1000000000000)
  | .inl ((), .inr (.inr (.inr ⟨1, _⟩))) => (-6450176727273 / 1000000000000)
  | .inl ((), .inr (.inr (.inr ⟨2, _⟩))) => (1859866909091 / 250000000000)
  | .inr (.inl ((), .inl (0, false))) => (535221 / 500000)
  | .inr (.inl ((), .inl (0, true))) => (95961340909 / 500000000000)
  | .inr (.inl ((), .inl (1, false))) => (95961340909 / 500000000000)
  | .inr (.inl ((), .inl (1, true))) => (178407 / 1000000)
  | .inr (.inl ((), .inr (0, false))) => (-535221 / 500000)
  | .inr (.inl ((), .inr (1, false))) => (-535221 / 500000)
  | .inr (.inl ((), .inr (2, false))) => (-535221 / 500000)
  | .inr (.inl ((), .inr (3, false))) => (-535221 / 500000)
  | .inr (.inl ((), .inr (4, false))) => (-535221 / 500000)
  | .inr (.inl ((), .inr (5, false))) => (-535221 / 500000)
  | .inr (.inl ((), .inr (6, false))) => (-258817 / 250000)
  | .inr (.inl ((), .inr (7, false))) => (-258817 / 250000)
  | .inr (.inl ((), .inr (8, false))) => (-258817 / 250000)
  | .inr (.inl ((), .inr (9, false))) => (-258817 / 250000)
  | .inr (.inl ((), .inr (10, false))) => (-258817 / 250000)
  | .inr (.inl ((), .inr (11, false))) => (-258817 / 250000)
  | _ => 0

def certificate : UpperCertificate Row ℚ where
  multiplier := multipliers
  rowCap i := ((data.linearProblem.rows i).support (multipliers i)).getD 0
  residualBound := (1 / 5500000000000)

def bound : ℚ := (-357050726245637765990623 / 347818109716000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : data.verifyTransportUpper certificate bound = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem payoff_pieces : ∀ h, (payout h).verifyPieces firstGrid.cell lastGrid.cell = true := by
  decide +kernel

theorem witness_gap :
    0 ≤ bound - (-DufetelleMath.Examples.ArchivedSPXPrimal.September1030.Fixings01Autocall.lowLaw.price DufetelleMath.Examples.ArchivedSPXPrimal.September1030.Fixings01Autocall.contract) ∧ bound - (-DufetelleMath.Examples.ArchivedSPXPrimal.September1030.Fixings01Autocall.lowLaw.price DufetelleMath.Examples.ArchivedSPXPrimal.September1030.Fixings01Autocall.contract) ≤ (1 / 100000 : ℚ) := by
  rw [DufetelleMath.Examples.ArchivedSPXPrimal.September1030.Fixings01Autocall.low_price]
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
  | .inl ((), .inr (.inr (.inl ⟨5, _⟩))) => (-432003630327 / 250000000000)
  | .inl ((), .inr (.inr (.inr ⟨5, _⟩))) => (748047207531 / 500000000000)
  | .inl ((), .inr (.inr (.inr ⟨6, _⟩))) => (115960053123 / 500000000000)
  | .inr (.inl (false, .inl (0, false))) => (850684324919 / 500000000000)
  | .inr (.inl (false, .inl (0, true))) => (130670054261 / 125000000000)
  | .inr (.inl (false, .inl (1, false))) => (130670054261 / 125000000000)
  | .inr (.inl (false, .inl (1, true))) => (258817 / 250000)
  | .inr (.inl (false, .inl (2, false))) => (48547 / 40000)
  | .inr (.inl (false, .inl (2, true))) => (598968128031 / 500000000000)
  | .inr (.inl (false, .inl (3, false))) => (598968128031 / 500000000000)
  | .inr (.inl (false, .inl (3, true))) => (579294698109 / 500000000000)
  | .inr (.inl (false, .inl (4, false))) => (579294698109 / 500000000000)
  | .inr (.inl (false, .inl (4, true))) => (1119242536373 / 1000000000000)
  | .inr (.inl (false, .inl (5, false))) => (1119242536373 / 1000000000000)
  | .inr (.inl (false, .inl (5, true))) => (1079895676529 / 1000000000000)
  | .inr (.inl (false, .inl (6, false))) => (1079895676529 / 1000000000000)
  | .inr (.inl (false, .inl (6, true))) => (208109763337 / 200000000000)
  | .inr (.inl (false, .inl (7, false))) => (208109763337 / 200000000000)
  | .inr (.inl (false, .inl (7, true))) => (258817 / 250000)
  | .inr (.inl (false, .inl (8, false))) => (258817 / 250000)
  | .inr (.inl (false, .inl (8, true))) => (258817 / 250000)
  | .inr (.inl (false, .inl (9, false))) => (258817 / 250000)
  | .inr (.inl (false, .inl (9, true))) => (258817 / 250000)
  | .inr (.inl (false, .inl (10, false))) => (258817 / 250000)
  | .inr (.inl (false, .inl (10, true))) => (258817 / 250000)
  | .inr (.inl (false, .inl (11, false))) => (258817 / 250000)
  | .inr (.inl (false, .inl (11, true))) => (258817 / 250000)
  | .inr (.inl (false, .inl (12, false))) => (258817 / 250000)
  | .inr (.inl (false, .inr (0, false))) => (-850684324919 / 500000000000)
  | .inr (.inl (false, .inr (0, true))) => (432003630327 / 250000000000)
  | .inr (.inl (false, .inr (1, false))) => (-850684324919 / 500000000000)
  | .inr (.inl (false, .inr (1, true))) => (432003630327 / 250000000000)
  | .inr (.inl (false, .inr (2, false))) => (-850684324919 / 500000000000)
  | .inr (.inl (false, .inr (2, true))) => (432003630327 / 250000000000)
  | .inr (.inl (false, .inr (3, false))) => (-850684324919 / 500000000000)
  | .inr (.inl (false, .inr (3, true))) => (432003630327 / 250000000000)
  | .inr (.inl (false, .inr (4, false))) => (-850684324919 / 500000000000)
  | .inr (.inl (false, .inr (4, true))) => (432003630327 / 250000000000)
  | .inr (.inl (false, .inr (5, false))) => (-850684324919 / 500000000000)
  | .inr (.inl (false, .inr (5, true))) => (432003630327 / 250000000000)
  | .inr (.inl (true, .inl (0, false))) => (17587 / 500000)
  | .inr (.inl (true, .inl (0, true))) => (-421672659091 / 500000000000)
  | .inr (.inl (true, .inl (1, false))) => (-421672659091 / 500000000000)
  | .inr (.inl (true, .inl (1, true))) => (-856861 / 1000000)
  | .inr (.inl (true, .inl (2, false))) => (-258817 / 250000)
  | .inr (.inl (true, .inl (2, true))) => (-258817 / 250000)
  | .inr (.inl (true, .inl (3, false))) => (-258817 / 250000)
  | .inr (.inl (true, .inl (3, true))) => (-258817 / 250000)
  | .inr (.inl (true, .inl (4, false))) => (-258817 / 250000)
  | .inr (.inl (true, .inl (4, true))) => (-258817 / 250000)
  | .inr (.inl (true, .inl (5, false))) => (-258817 / 250000)
  | .inr (.inl (true, .inl (5, true))) => (-258817 / 250000)
  | .inr (.inl (true, .inl (6, false))) => (-258817 / 250000)
  | .inr (.inl (true, .inl (6, true))) => (-258817 / 250000)
  | .inr (.inl (true, .inl (7, false))) => (-258817 / 250000)
  | .inr (.inl (true, .inl (7, true))) => (-258817 / 250000)
  | .inr (.inl (true, .inl (8, false))) => (-258817 / 250000)
  | .inr (.inl (true, .inl (8, true))) => (-258817 / 250000)
  | .inr (.inl (true, .inl (9, false))) => (-258817 / 250000)
  | .inr (.inl (true, .inl (9, true))) => (-258817 / 250000)
  | .inr (.inl (true, .inl (10, false))) => (-258817 / 250000)
  | .inr (.inl (true, .inl (10, true))) => (-258817 / 250000)
  | .inr (.inl (true, .inl (11, false))) => (-258817 / 250000)
  | .inr (.inl (true, .inl (11, true))) => (-258817 / 250000)
  | .inr (.inl (true, .inl (12, false))) => (-258817 / 250000)
  | .inr (.inl (true, .inr (0, false))) => (-17587 / 500000)
  | .inr (.inl (true, .inr (1, false))) => (-17587 / 500000)
  | .inr (.inl (true, .inr (2, false))) => (-17587 / 500000)
  | .inr (.inl (true, .inr (3, false))) => (-17587 / 500000)
  | .inr (.inl (true, .inr (4, false))) => (-17587 / 500000)
  | .inr (.inl (true, .inr (5, false))) => (-17587 / 500000)
  | _ => 0

def certificate : UpperCertificate Row ℚ where
  multiplier := multipliers
  rowCap i := ((data.linearProblem.rows i).support (multipliers i)).getD 0
  residualBound := (3509 / 5182000000000000)

def bound : ℚ := (190244572289091915993 / 15809914078000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : data.verifyTransportUpper certificate bound = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem payoff_pieces : ∀ h, (payout h).verifyPieces firstGrid.cell lastGrid.cell = true := by
  decide +kernel

theorem witness_gap :
    0 ≤ bound - (DufetelleMath.Examples.ArchivedSPXPrimal.September1030.Fixings01Autocall.pairLeft.price DufetelleMath.Examples.ArchivedSPXPrimal.September1030.Fixings01Autocall.contract - DufetelleMath.Examples.ArchivedSPXPrimal.September1030.Fixings01Autocall.pairRight.price DufetelleMath.Examples.ArchivedSPXPrimal.September1030.Fixings01Autocall.contract) ∧ bound - (DufetelleMath.Examples.ArchivedSPXPrimal.September1030.Fixings01Autocall.pairLeft.price DufetelleMath.Examples.ArchivedSPXPrimal.September1030.Fixings01Autocall.contract - DufetelleMath.Examples.ArchivedSPXPrimal.September1030.Fixings01Autocall.pairRight.price DufetelleMath.Examples.ArchivedSPXPrimal.September1030.Fixings01Autocall.contract) ≤ (1 / 100000 : ℚ) := by
  rw [DufetelleMath.Examples.ArchivedSPXPrimal.September1030.Fixings01Autocall.price_gap]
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
    (776451 / 871694),
    (398180 / 435847),
    (816269 / 871694),
    (4160981 / 4358470),
    (418089 / 435847),
    (856087 / 871694),
    (437998 / 435847),
    (895905 / 871694),
    (457907 / 435847),
    (935723 / 871694),
    (477816 / 435847),
    (975541 / 871694)]
  zero := by decide +kernel
  increasing := by unfold StrictMono; decide +kernel

def lastGrid : RationalCutGrid 13 where
  cut := ![
    0,
    (257699 / 290192),
    (654159 / 725480),
    (99115 / 108822),
    (812743 / 870576),
    (4143007 / 4352880),
    (19823 / 20728),
    (852389 / 870576),
    (218053 / 217644),
    (297345 / 290192),
    (455929 / 435288),
    (931681 / 870576),
    (19823 / 18137),
    (138761 / 124368)]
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
  | .inl ((), .inl false) => (2050627 / 2000000)
  | .inl ((), .inr (.inl (⟨4, _⟩, false))) => (70436553171 / 125000000000)
  | .inl ((), .inr (.inl (⟨5, _⟩, true))) => (56349242537 / 500000000000)
  | .inl ((), .inr (.inl (⟨7, _⟩, true))) => (170413450867 / 250000000000)
  | .inl ((), .inr (.inr (.inl ⟨3, _⟩))) => (-338095455221 / 500000000000)
  | .inl ((), .inr (.inr (.inl ⟨4, _⟩))) => (56349242537 / 500000000000)
  | .inl ((), .inr (.inr (.inl ⟨5, _⟩))) => (-1182106335811 / 1000000000000)
  | .inl ((), .inr (.inr (.inl ⟨6, _⟩))) => (170413450867 / 250000000000)
  | .inl ((), .inr (.inr (.inr ⟨0, _⟩))) => (2327632791081 / 1000000000000)
  | .inl ((), .inr (.inr (.inr ⟨1, _⟩))) => (-494914931599 / 125000000000)
  | .inl ((), .inr (.inr (.inr ⟨2, _⟩))) => (1423144979803 / 500000000000)
  | .inl ((), .inr (.inr (.inr ⟨3, _⟩))) => (-2124247660473 / 1000000000000)
  | .inl ((), .inr (.inr (.inr ⟨4, _⟩))) => (409191830237 / 1000000000000)
  | .inl ((), .inr (.inr (.inr ⟨6, _⟩))) => (250226266171 / 500000000000)
  | .inr (.inl ((), .inl (2, false))) => (6360018859 / 200000000000)
  | .inr (.inl ((), .inl (2, true))) => (26500078579 / 500000000000)
  | .inr (.inl ((), .inl (3, false))) => (27241976199 / 1000000000000)
  | .inr (.inl ((), .inl (3, true))) => (15846680959 / 1000000000000)
  | .inr (.inl ((), .inl (4, false))) => (15846680959 / 1000000000000)
  | .inr (.inl ((), .inl (4, true))) => (37971877311 / 1000000000000)
  | .inr (.inl ((), .inl (5, false))) => (37971877311 / 1000000000000)
  | .inr (.inl ((), .inl (5, true))) => (43503176399 / 1000000000000)
  | .inr (.inl ((), .inl (6, false))) => (43503176399 / 1000000000000)
  | .inr (.inl ((), .inl (6, true))) => (22790590479 / 1000000000000)
  | .inr (.inl ((), .inl (7, false))) => (22790590479 / 1000000000000)
  | .inr (.inl ((), .inl (7, true))) => (284882381 / 25000000000)
  | .inr (.inl ((), .inl (8, false))) => (284882381 / 25000000000)
  | .inr (.inl ((), .inr (0, true))) => (1063944957711 / 1000000000000)
  | .inr (.inl ((), .inr (1, true))) => (1063944957711 / 1000000000000)
  | .inr (.inl ((), .inr (2, true))) => (1063944957711 / 1000000000000)
  | .inr (.inl ((), .inr (3, true))) => (1063944957711 / 1000000000000)
  | .inr (.inl ((), .inr (4, false))) => (134489928553 / 250000000000)
  | .inr (.inl ((), .inr (4, true))) => (250226266171 / 500000000000)
  | .inr (.inl ((), .inr (5, false))) => (134489928553 / 250000000000)
  | .inr (.inl ((), .inr (5, true))) => (250226266171 / 500000000000)
  | .inr (.inl ((), .inr (6, false))) => (134489928553 / 250000000000)
  | .inr (.inl ((), .inr (6, true))) => (250226266171 / 500000000000)
  | .inr (.inl ((), .inr (7, false))) => (2050627 / 2000000)
  | .inr (.inl ((), .inr (8, false))) => (2050627 / 2000000)
  | .inr (.inl ((), .inr (9, false))) => (2050627 / 2000000)
  | .inr (.inl ((), .inr (10, false))) => (2050627 / 2000000)
  | .inr (.inl ((), .inr (11, false))) => (2050627 / 2000000)
  | .inr (.inl ((), .inr (12, false))) => (2050627 / 2000000)
  | _ => 0

def certificate : UpperCertificate Row ℚ where
  multiplier := multipliers
  rowCap i := ((data.linearProblem.rows i).support (multipliers i)).getD 0
  residualBound := (61639 / 62184000000000000)

def bound : ℚ := (24547113118768072592537 / 23714871117000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : data.verifyTransportUpper certificate bound = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem payoff_pieces : ∀ h, (payout h).verifyPieces firstGrid.cell lastGrid.cell = true := by
  decide +kernel

theorem witness_gap :
    0 ≤ bound - (DufetelleMath.Examples.ArchivedSPXPrimal.September1030.Fixings01Memory.highLaw.price DufetelleMath.Examples.ArchivedSPXPrimal.September1030.Fixings01Memory.contract) ∧ bound - (DufetelleMath.Examples.ArchivedSPXPrimal.September1030.Fixings01Memory.highLaw.price DufetelleMath.Examples.ArchivedSPXPrimal.September1030.Fixings01Memory.contract) ≤ (1 / 100000 : ℚ) := by
  rw [DufetelleMath.Examples.ArchivedSPXPrimal.September1030.Fixings01Memory.high_price]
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
  | .inl ((), .inl false) => (-590156244681 / 500000000000)
  | .inl ((), .inl true) => (8682606383 / 62500000000)
  | .inl ((), .inr (.inl (⟨5, _⟩, true))) => (119674936693 / 125000000000)
  | .inl ((), .inr (.inl (⟨6, _⟩, false))) => (1113622032397 / 1000000000000)
  | .inl ((), .inr (.inr (.inl ⟨0, _⟩))) => (-70314999781 / 500000000000)
  | .inl ((), .inr (.inr (.inl ⟨3, _⟩))) => (-102309723927 / 125000000000)
  | .inl ((), .inr (.inr (.inl ⟨4, _⟩))) => (2071021525941 / 1000000000000)
  | .inl ((), .inr (.inr (.inl ⟨5, _⟩))) => (-1113622032397 / 1000000000000)
  | .inl ((), .inr (.inr (.inr ⟨1, _⟩))) => (-1386691172147 / 500000000000)
  | .inl ((), .inr (.inr (.inr ⟨2, _⟩))) => (3901594955513 / 1000000000000)
  | .inl ((), .inr (.inr (.inr ⟨3, _⟩))) => (-889098893617 / 500000000000)
  | .inl ((), .inr (.inr (.inr ⟨4, _⟩))) => (819638042553 / 500000000000)
  | .inl ((), .inr (.inr (.inr ⟨10, _⟩))) => (8682606383 / 62500000000)
  | .inr (.inl ((), .inl (0, false))) => (587941744681 / 500000000000)
  | .inr (.inl ((), .inl (0, true))) => (173997628627 / 1000000000000)
  | .inr (.inl ((), .inl (1, false))) => (173997628627 / 1000000000000)
  | .inr (.inl ((), .inl (1, true))) => (19823 / 125000)
  | .inr (.inl ((), .inl (2, false))) => (59469 / 1000000)
  | .inr (.inl ((), .inl (2, true))) => (59469 / 1000000)
  | .inr (.inl ((), .inl (3, false))) => (59469 / 1000000)
  | .inr (.inl ((), .inl (3, true))) => (59469 / 1000000)
  | .inr (.inl ((), .inl (4, false))) => (59469 / 1000000)
  | .inr (.inl ((), .inl (4, true))) => (59469 / 1000000)
  | .inr (.inl ((), .inl (5, false))) => (59469 / 1000000)
  | .inr (.inl ((), .inl (5, true))) => (11071356383 / 500000000000)
  | .inr (.inl ((), .inl (6, false))) => (11071356383 / 500000000000)
  | .inr (.inl ((), .inl (6, true))) => (3795893617 / 200000000000)
  | .inr (.inl ((), .inl (7, false))) => (3795893617 / 200000000000)
  | .inr (.inl ((), .inl (7, true))) => (3954055851 / 250000000000)
  | .inr (.inl ((), .inl (8, false))) => (3954055851 / 250000000000)
  | .inr (.inl ((), .inl (8, true))) => (12652978723 / 1000000000000)
  | .inr (.inl ((), .inl (9, false))) => (12652978723 / 1000000000000)
  | .inr (.inl ((), .inl (9, true))) => (9489734043 / 1000000000000)
  | .inr (.inl ((), .inl (10, false))) => (9489734043 / 1000000000000)
  | .inr (.inl ((), .inl (10, true))) => (3163244681 / 500000000000)
  | .inr (.inl ((), .inl (11, false))) => (3163244681 / 500000000000)
  | .inr (.inl ((), .inl (11, true))) => (3163244681 / 1000000000000)
  | .inr (.inl ((), .inl (12, false))) => (3163244681 / 1000000000000)
  | .inr (.inl ((), .inr (0, false))) => (-587941744681 / 500000000000)
  | .inr (.inl ((), .inr (0, true))) => (8682606383 / 62500000000)
  | .inr (.inl ((), .inr (1, false))) => (-1050619 / 1000000)
  | .inr (.inl ((), .inr (2, false))) => (-1050619 / 1000000)
  | .inr (.inl ((), .inr (3, false))) => (-1050619 / 1000000)
  | .inr (.inl ((), .inr (4, false))) => (-1050619 / 1000000)
  | .inr (.inl ((), .inr (5, false))) => (-602873494681 / 500000000000)
  | .inr (.inl ((), .inr (5, true))) => (8682606383 / 62500000000)
  | .inr (.inl ((), .inr (6, false))) => (-602873494681 / 500000000000)
  | .inr (.inl ((), .inr (6, true))) => (8682606383 / 62500000000)
  | .inr (.inl ((), .inr (7, false))) => (-590156244681 / 500000000000)
  | .inr (.inl ((), .inr (7, true))) => (8682606383 / 62500000000)
  | .inr (.inl ((), .inr (8, false))) => (-590156244681 / 500000000000)
  | .inr (.inl ((), .inr (8, true))) => (8682606383 / 62500000000)
  | .inr (.inl ((), .inr (9, false))) => (-590156244681 / 500000000000)
  | .inr (.inl ((), .inr (9, true))) => (8682606383 / 62500000000)
  | .inr (.inl ((), .inr (10, false))) => (-590156244681 / 500000000000)
  | .inr (.inl ((), .inr (10, true))) => (8682606383 / 62500000000)
  | .inr (.inl ((), .inr (11, false))) => (-590156244681 / 500000000000)
  | .inr (.inl ((), .inr (11, true))) => (8682606383 / 62500000000)
  | .inr (.inl ((), .inr (12, false))) => (-590156244681 / 500000000000)
  | .inr (.inl ((), .inr (12, true))) => (8682606383 / 62500000000)
  | _ => 0

def certificate : UpperCertificate Row ℚ where
  multiplier := multipliers
  rowCap i := ((data.linearProblem.rows i).support (multipliers i)).getD 0
  residualBound := (3841 / 9068500000000000)

def bound : ℚ := (-1138272715838406410691 / 1129279577000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : data.verifyTransportUpper certificate bound = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem payoff_pieces : ∀ h, (payout h).verifyPieces firstGrid.cell lastGrid.cell = true := by
  decide +kernel

theorem witness_gap :
    0 ≤ bound - (-DufetelleMath.Examples.ArchivedSPXPrimal.September1030.Fixings01Memory.lowLaw.price DufetelleMath.Examples.ArchivedSPXPrimal.September1030.Fixings01Memory.contract) ∧ bound - (-DufetelleMath.Examples.ArchivedSPXPrimal.September1030.Fixings01Memory.lowLaw.price DufetelleMath.Examples.ArchivedSPXPrimal.September1030.Fixings01Memory.contract) ≤ (1 / 100000 : ℚ) := by
  rw [DufetelleMath.Examples.ArchivedSPXPrimal.September1030.Fixings01Memory.low_price]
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
  | .inl ((), .inl false) => (-54918066233 / 500000000000)
  | .inl ((), .inl true) => (4019770841 / 40000000000)
  | .inl ((), .inr (.inl (⟨4, _⟩, false))) => (468505328679 / 1000000000000)
  | .inl ((), .inr (.inl (⟨5, _⟩, true))) => (11712633217 / 125000000000)
  | .inl ((), .inr (.inl (⟨11, _⟩, false))) => (3 / 1000000000000)
  | .inl ((), .inr (.inl (⟨12, _⟩, false))) => (88397835003 / 1000000000000)
  | .inl ((), .inr (.inr (.inl ⟨0, _⟩))) => (-143883619 / 1600000000)
  | .inl ((), .inr (.inr (.inl ⟨3, _⟩))) => (-112441278883 / 200000000000)
  | .inl ((), .inr (.inr (.inl ⟨4, _⟩))) => (11712633217 / 125000000000)
  | .inl ((), .inr (.inr (.inl ⟨5, _⟩))) => (-548293901673 / 500000000000)
  | .inl ((), .inr (.inr (.inr ⟨0, _⟩))) => (168510764143 / 1000000000000)
  | .inl ((), .inr (.inr (.inr ⟨2, _⟩))) => (490416097437 / 1000000000000)
  | .inl ((), .inr (.inr (.inr ⟨3, _⟩))) => (-6427141159 / 8000000000)
  | .inl ((), .inr (.inr (.inr ⟨4, _⟩))) => (14057967477 / 20000000000)
  | .inl ((), .inr (.inr (.inr ⟨5, _⟩))) => (949412674477 / 1000000000000)
  | .inl ((), .inr (.inr (.inr ⟨6, _⟩))) => (36793782217 / 250000000000)
  | .inl ((), .inr (.inr (.inr ⟨9, _⟩))) => (4019770841 / 40000000000)
  | .inr (.inl (false, .inl (0, false))) => (4084517413 / 2500000000)
  | .inr (.inl (false, .inl (0, true))) => (516617929937 / 500000000000)
  | .inr (.inl (false, .inl (1, false))) => (516617929937 / 500000000000)
  | .inr (.inl (false, .inl (1, true))) => (2050627 / 2000000)
  | .inr (.inl (false, .inl (2, false))) => (1123111304407 / 1000000000000)
  | .inr (.inl (false, .inl (2, true))) => (1107941146217 / 1000000000000)
  | .inr (.inl (false, .inl (3, false))) => (1107941146217 / 1000000000000)
  | .inr (.inl (false, .inl (3, true))) => (53691901463 / 50000000000)
  | .inr (.inl (false, .inl (4, false))) => (53691901463 / 50000000000)
  | .inr (.inl (false, .inl (4, true))) => (1053862601473 / 1000000000000)
  | .inr (.inl (false, .inl (5, false))) => (1099144434363 / 1000000000000)
  | .inr (.inl (false, .inl (5, true))) => (272889838817 / 250000000000)
  | .inr (.inl (false, .inl (6, false))) => (272889838817 / 250000000000)
  | .inr (.inl (false, .inl (6, true))) => (526816979897 / 500000000000)
  | .inr (.inl (false, .inl (7, false))) => (526816979897 / 500000000000)
  | .inr (.inl (false, .inl (7, true))) => (1028664675061 / 1000000000000)
  | .inr (.inl (false, .inl (8, false))) => (1028664675061 / 1000000000000)
  | .inr (.inl (false, .inl (8, true))) => (2050627 / 2000000)
  | .inr (.inl (false, .inl (9, false))) => (2050627 / 2000000)
  | .inr (.inl (false, .inl (9, true))) => (2050627 / 2000000)
  | .inr (.inl (false, .inl (10, false))) => (2050627 / 2000000)
  | .inr (.inl (false, .inl (10, true))) => (2050627 / 2000000)
  | .inr (.inl (false, .inl (11, false))) => (2050627 / 2000000)
  | .inr (.inl (false, .inl (11, true))) => (2050627 / 2000000)
  | .inr (.inl (false, .inl (12, false))) => (2050627 / 2000000)
  | .inr (.inl (false, .inl (12, true))) => (2050627 / 2000000)
  | .inr (.inl (false, .inl (13, false))) => (2050627 / 2000000)
  | .inr (.inl (false, .inr (0, false))) => (-4084517413 / 2500000000)
  | .inr (.inl (false, .inr (0, true))) => (33311748061 / 20000000000)
  | .inr (.inl (false, .inr (1, false))) => (-4084517413 / 2500000000)
  | .inr (.inl (false, .inr (1, true))) => (33311748061 / 20000000000)
  | .inr (.inl (false, .inr (2, false))) => (-4084517413 / 2500000000)
  | .inr (.inl (false, .inr (2, true))) => (33311748061 / 20000000000)
  | .inr (.inl (false, .inr (3, false))) => (-4084517413 / 2500000000)
  | .inr (.inl (false, .inr (3, true))) => (33311748061 / 20000000000)
  | .inr (.inl (false, .inr (4, false))) => (-1076565203313 / 1000000000000)
  | .inr (.inl (false, .inr (4, true))) => (548293901673 / 500000000000)
  | .inr (.inl (false, .inr (5, false))) => (-1076565203313 / 1000000000000)
  | .inr (.inl (false, .inr (5, true))) => (548293901673 / 500000000000)
  | .inr (.inl (false, .inr (6, false))) => (-1076565203313 / 1000000000000)
  | .inr (.inl (false, .inr (6, true))) => (548293901673 / 500000000000)
  | .inr (.inl (false, .inr (12, false))) => (-218145021 / 20000000000)
  | .inr (.inl (false, .inr (12, true))) => (6048218011 / 500000000000)
  | .inr (.inl (true, .inl (0, false))) => (52703566233 / 500000000000)
  | .inr (.inl (true, .inl (0, true))) => (-213242557389 / 250000000000)
  | .inr (.inl (true, .inl (1, false))) => (-213242557389 / 250000000000)
  | .inr (.inl (true, .inl (1, true))) => (-1733459 / 2000000)
  | .inr (.inl (true, .inl (2, false))) => (-964527304407 / 1000000000000)
  | .inr (.inl (true, .inl (2, true))) => (-963811566429 / 1000000000000)
  | .inr (.inl (true, .inl (3, false))) => (-963811566429 / 1000000000000)
  | .inr (.inl (true, .inl (3, true))) => (-1931689 / 2000000)
  | .inr (.inl (true, .inl (4, false))) => (-1931689 / 2000000)
  | .inr (.inl (true, .inl (4, true))) => (-1931689 / 2000000)
  | .inr (.inl (true, .inl (5, false))) => (-101112633289 / 100000000000)
  | .inr (.inl (true, .inl (5, true))) => (-505791991721 / 500000000000)
  | .inr (.inl (true, .inl (6, false))) => (-504267555371 / 500000000000)
  | .inr (.inl (true, .inl (6, true))) => (-1013872236201 / 1000000000000)
  | .inr (.inl (true, .inl (7, false))) => (-1013872236201 / 1000000000000)
  | .inr (.inl (true, .inl (7, true))) => (-1016160488961 / 1000000000000)
  | .inr (.inl (true, .inl (8, false))) => (-1016160488961 / 1000000000000)
  | .inr (.inl (true, .inl (8, true))) => (-1018448741721 / 1000000000000)
  | .inr (.inl (true, .inl (9, false))) => (-1018448741721 / 1000000000000)
  | .inr (.inl (true, .inl (9, true))) => (-1020736994481 / 1000000000000)
  | .inr (.inl (true, .inl (10, false))) => (-1020736994481 / 1000000000000)
  | .inr (.inl (true, .inl (10, true))) => (-25575631181 / 25000000000)
  | .inr (.inl (true, .inl (11, false))) => (-25575631181 / 25000000000)
  | .inr (.inl (true, .inl (11, true))) => (-2050627 / 2000000)
  | .inr (.inl (true, .inl (12, false))) => (-2050627 / 2000000)
  | .inr (.inl (true, .inl (12, true))) => (-2050627 / 2000000)
  | .inr (.inl (true, .inl (13, false))) => (-2050627 / 2000000)
  | .inr (.inl (true, .inr (0, false))) => (-52703566233 / 500000000000)
  | .inr (.inl (true, .inr (0, true))) => (143883619 / 1600000000)
  | .inr (.inl (true, .inr (1, false))) => (-50611 / 2000000)
  | .inr (.inl (true, .inr (2, false))) => (-50611 / 2000000)
  | .inr (.inl (true, .inr (3, false))) => (-50611 / 2000000)
  | .inr (.inl (true, .inr (4, false))) => (-67635316233 / 500000000000)
  | .inr (.inl (true, .inr (4, true))) => (4019770841 / 40000000000)
  | .inr (.inl (true, .inr (5, false))) => (-67635316233 / 500000000000)
  | .inr (.inl (true, .inr (5, true))) => (4019770841 / 40000000000)
  | .inr (.inl (true, .inr (6, false))) => (-67635316233 / 500000000000)
  | .inr (.inl (true, .inr (6, true))) => (4019770841 / 40000000000)
  | .inr (.inl (true, .inr (7, false))) => (-54918066233 / 500000000000)
  | .inr (.inl (true, .inr (7, true))) => (4019770841 / 40000000000)
  | .inr (.inl (true, .inr (8, false))) => (-54918066233 / 500000000000)
  | .inr (.inl (true, .inr (8, true))) => (4019770841 / 40000000000)
  | .inr (.inl (true, .inr (9, false))) => (-54918066233 / 500000000000)
  | .inr (.inl (true, .inr (9, true))) => (4019770841 / 40000000000)
  | .inr (.inl (true, .inr (10, false))) => (-54918066233 / 500000000000)
  | .inr (.inl (true, .inr (10, true))) => (4019770841 / 40000000000)
  | .inr (.inl (true, .inr (11, false))) => (-54918066231 / 500000000000)
  | .inr (.inl (true, .inr (11, true))) => (50247135511 / 500000000000)
  | _ => 0

def certificate : UpperCertificate Row ℚ where
  multiplier := multipliers
  rowCap i := ((data.linearProblem.rows i).support (multipliers i)).getD 0
  residualBound := (3073 / 2487360000000000)

def bound : ℚ := (144768213450816927689 / 11857435558500000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : data.verifyTransportUpper certificate bound = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem payoff_pieces : ∀ h, (payout h).verifyPieces firstGrid.cell lastGrid.cell = true := by
  decide +kernel

theorem witness_gap :
    0 ≤ bound - (DufetelleMath.Examples.ArchivedSPXPrimal.September1030.Fixings01Memory.pairLeft.price DufetelleMath.Examples.ArchivedSPXPrimal.September1030.Fixings01Memory.contract - DufetelleMath.Examples.ArchivedSPXPrimal.September1030.Fixings01Memory.pairRight.price DufetelleMath.Examples.ArchivedSPXPrimal.September1030.Fixings01Memory.contract) ∧ bound - (DufetelleMath.Examples.ArchivedSPXPrimal.September1030.Fixings01Memory.pairLeft.price DufetelleMath.Examples.ArchivedSPXPrimal.September1030.Fixings01Memory.contract - DufetelleMath.Examples.ArchivedSPXPrimal.September1030.Fixings01Memory.pairRight.price DufetelleMath.Examples.ArchivedSPXPrimal.September1030.Fixings01Memory.contract) ≤ (1 / 100000 : ℚ) := by
  rw [DufetelleMath.Examples.ArchivedSPXPrimal.September1030.Fixings01Memory.price_gap]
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
    (776451 / 871694),
    (398180 / 435847),
    (816269 / 871694),
    (418089 / 435847),
    (856087 / 871694),
    (437998 / 435847),
    (895905 / 871694),
    (457907 / 435847),
    (935723 / 871694),
    (477816 / 435847),
    (975541 / 871694)]
  zero := by decide +kernel
  increasing := by unfold StrictMono; decide +kernel

def lastGrid : RationalCutGrid 12 where
  cut := ![
    0,
    (128297 / 144934),
    (325677 / 362335),
    (197380 / 217401),
    (404629 / 434802),
    (69083 / 72467),
    (424367 / 434802),
    (217118 / 217401),
    (148035 / 144934),
    (226987 / 217401),
    (463843 / 434802),
    (78952 / 72467),
    (483581 / 434802)]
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
  | .inl ((), .inl false) => (258817 / 250000)
  | .inl ((), .inr (.inr (.inl ⟨5, _⟩))) => (-515091909091 / 500000000000)
  | .inl ((), .inr (.inr (.inr ⟨0, _⟩))) => (2568057 / 250000)
  | .inl ((), .inr (.inr (.inr ⟨1, _⟩))) => (-3164675309091 / 200000000000)
  | .inl ((), .inr (.inr (.inr ⟨2, _⟩))) => (4520964727273 / 1000000000000)
  | .inl ((), .inr (.inr (.inr ⟨6, _⟩))) => (107459909091 / 250000000000)
  | .inl ((), .inr (.inr (.inr ⟨7, _⟩))) => (300172090909 / 500000000000)
  | .inr (.inl ((), .inl (2, false))) => (34973373443 / 250000000000)
  | .inr (.inl ((), .inl (2, true))) => (32635094387 / 250000000000)
  | .inr (.inl ((), .inl (3, false))) => (32635094387 / 250000000000)
  | .inr (.inl ((), .inl (3, true))) => (107157586987 / 1000000000000)
  | .inr (.inl ((), .inl (4, false))) => (107157586987 / 1000000000000)
  | .inr (.inl ((), .inl (4, true))) => (3350991857 / 40000000000)
  | .inr (.inl ((), .inl (5, false))) => (3350991857 / 40000000000)
  | .inr (.inl ((), .inl (5, true))) => (7549000733 / 125000000000)
  | .inr (.inl ((), .inl (6, false))) => (7549000733 / 125000000000)
  | .inr (.inl ((), .inl (6, true))) => (37009215303 / 1000000000000)
  | .inr (.inl ((), .inl (7, false))) => (37009215303 / 1000000000000)
  | .inr (.inl ((), .inl (7, true))) => (13626424741 / 1000000000000)
  | .inr (.inl ((), .inl (8, false))) => (13626424741 / 1000000000000)
  | .inr (.inl ((), .inr (0, true))) => (515091909091 / 500000000000)
  | .inr (.inl ((), .inr (1, true))) => (515091909091 / 500000000000)
  | .inr (.inl ((), .inr (2, true))) => (515091909091 / 500000000000)
  | .inr (.inl ((), .inr (3, true))) => (515091909091 / 500000000000)
  | .inr (.inl ((), .inr (4, true))) => (515091909091 / 500000000000)
  | .inr (.inl ((), .inr (5, true))) => (515091909091 / 500000000000)
  | .inr (.inl ((), .inr (6, false))) => (258817 / 250000)
  | .inr (.inl ((), .inr (7, false))) => (258817 / 250000)
  | .inr (.inl ((), .inr (8, false))) => (258817 / 250000)
  | .inr (.inl ((), .inr (9, false))) => (258817 / 250000)
  | .inr (.inl ((), .inr (10, false))) => (258817 / 250000)
  | .inr (.inl ((), .inr (11, false))) => (258817 / 250000)
  | _ => 0

def certificate : UpperCertificate Row ℚ where
  multiplier := multipliers
  rowCap i := ((data.linearProblem.rows i).support (multipliers i)).getD 0
  residualBound := (2071 / 4348020000000000)

def bound : ℚ := (9957182254515243845353 / 9475357364700000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : data.verifyTransportUpper certificate bound = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem payoff_pieces : ∀ h, (payout h).verifyPieces firstGrid.cell lastGrid.cell = true := by
  decide +kernel

theorem witness_gap :
    0 ≤ bound - (DufetelleMath.Examples.ArchivedSPXPrimal.September1030.Fixings02Autocall.highLaw.price DufetelleMath.Examples.ArchivedSPXPrimal.September1030.Fixings02Autocall.contract) ∧ bound - (DufetelleMath.Examples.ArchivedSPXPrimal.September1030.Fixings02Autocall.highLaw.price DufetelleMath.Examples.ArchivedSPXPrimal.September1030.Fixings02Autocall.contract) ≤ (1 / 100000 : ℚ) := by
  rw [DufetelleMath.Examples.ArchivedSPXPrimal.September1030.Fixings02Autocall.high_price]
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
  | .inl ((), .inl false) => (-258817 / 250000)
  | .inl ((), .inr (.inl (⟨5, _⟩, false))) => (133908731207 / 100000000000)
  | .inl ((), .inr (.inr (.inl ⟨4, _⟩))) => (133908731207 / 100000000000)
  | .inl ((), .inr (.inr (.inl ⟨5, _⟩))) => (-133908731207 / 100000000000)
  | .inl ((), .inr (.inr (.inr ⟨1, _⟩))) => (-6442975090909 / 1000000000000)
  | .inl ((), .inr (.inr (.inr ⟨2, _⟩))) => (1486232290909 / 200000000000)
  | .inr (.inl ((), .inl (0, false))) => (266463 / 250000)
  | .inr (.inl ((), .inl (0, true))) => (191099727273 / 1000000000000)
  | .inr (.inl ((), .inl (1, false))) => (191099727273 / 1000000000000)
  | .inr (.inl ((), .inl (1, true))) => (88821 / 500000)
  | .inr (.inl ((), .inr (0, false))) => (-266463 / 250000)
  | .inr (.inl ((), .inr (1, false))) => (-266463 / 250000)
  | .inr (.inl ((), .inr (2, false))) => (-266463 / 250000)
  | .inr (.inl ((), .inr (3, false))) => (-266463 / 250000)
  | .inr (.inl ((), .inr (4, false))) => (-266463 / 250000)
  | .inr (.inl ((), .inr (5, false))) => (-266463 / 250000)
  | .inr (.inl ((), .inr (6, false))) => (-258817 / 250000)
  | .inr (.inl ((), .inr (7, false))) => (-258817 / 250000)
  | .inr (.inl ((), .inr (8, false))) => (-258817 / 250000)
  | .inr (.inl ((), .inr (9, false))) => (-258817 / 250000)
  | .inr (.inl ((), .inr (10, false))) => (-258817 / 250000)
  | .inr (.inl ((), .inr (11, false))) => (-258817 / 250000)
  | _ => 0

def certificate : UpperCertificate Row ℚ where
  multiplier := multipliers
  rowCap i := ((data.linearProblem.rows i).support (multipliers i)).getD 0
  residualBound := (9869 / 28986800000000000)

def bound : ℚ := (-6429338146347187346309 / 6316904909800000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : data.verifyTransportUpper certificate bound = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem payoff_pieces : ∀ h, (payout h).verifyPieces firstGrid.cell lastGrid.cell = true := by
  decide +kernel

theorem witness_gap :
    0 ≤ bound - (-DufetelleMath.Examples.ArchivedSPXPrimal.September1030.Fixings02Autocall.lowLaw.price DufetelleMath.Examples.ArchivedSPXPrimal.September1030.Fixings02Autocall.contract) ∧ bound - (-DufetelleMath.Examples.ArchivedSPXPrimal.September1030.Fixings02Autocall.lowLaw.price DufetelleMath.Examples.ArchivedSPXPrimal.September1030.Fixings02Autocall.contract) ≤ (1 / 100000 : ℚ) := by
  rw [DufetelleMath.Examples.ArchivedSPXPrimal.September1030.Fixings02Autocall.low_price]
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
  | .inl ((), .inr (.inr (.inl ⟨5, _⟩))) => (-798075135877 / 500000000000)
  | .inl ((), .inr (.inr (.inr ⟨0, _⟩))) => (303981954059 / 500000000000)
  | .inl ((), .inr (.inr (.inr ⟨1, _⟩))) => (-303981954059 / 250000000000)
  | .inl ((), .inr (.inr (.inr ⟨2, _⟩))) => (303981954059 / 500000000000)
  | .inl ((), .inr (.inr (.inr ⟨5, _⟩))) => (144694226543 / 125000000000)
  | .inl ((), .inr (.inr (.inr ⟨6, _⟩))) => (43859645941 / 100000000000)
  | .inr (.inl (false, .inl (0, false))) => (786721810727 / 500000000000)
  | .inr (.inl (false, .inl (0, true))) => (258817 / 250000)
  | .inr (.inl (false, .inl (1, false))) => (258817 / 250000)
  | .inr (.inl (false, .inl (1, true))) => (258817 / 250000)
  | .inr (.inl (false, .inl (2, false))) => (240926075011 / 200000000000)
  | .inr (.inl (false, .inl (2, true))) => (1190138806909 / 1000000000000)
  | .inr (.inl (false, .inl (3, false))) => (1190138806909 / 1000000000000)
  | .inr (.inl (false, .inl (3, true))) => (230781977309 / 200000000000)
  | .inr (.inl (false, .inl (4, false))) => (230781977309 / 200000000000)
  | .inr (.inl (false, .inl (4, true))) => (558840483091 / 500000000000)
  | .inr (.inl (false, .inl (5, false))) => (558840483091 / 500000000000)
  | .inr (.inl (false, .inl (5, true))) => (540726022909 / 500000000000)
  | .inr (.inl (false, .inl (6, false))) => (540726022909 / 500000000000)
  | .inr (.inl (false, .inl (6, true))) => (209044625091 / 200000000000)
  | .inr (.inl (false, .inl (7, false))) => (209044625091 / 200000000000)
  | .inr (.inl (false, .inl (7, true))) => (258817 / 250000)
  | .inr (.inl (false, .inl (8, false))) => (258817 / 250000)
  | .inr (.inl (false, .inl (8, true))) => (258817 / 250000)
  | .inr (.inl (false, .inl (9, false))) => (258817 / 250000)
  | .inr (.inl (false, .inl (9, true))) => (258817 / 250000)
  | .inr (.inl (false, .inl (10, false))) => (258817 / 250000)
  | .inr (.inl (false, .inl (10, true))) => (258817 / 250000)
  | .inr (.inl (false, .inl (11, false))) => (258817 / 250000)
  | .inr (.inl (false, .inl (11, true))) => (258817 / 250000)
  | .inr (.inl (false, .inl (12, false))) => (258817 / 250000)
  | .inr (.inl (false, .inr (0, false))) => (-786721810727 / 500000000000)
  | .inr (.inl (false, .inr (0, true))) => (798075135877 / 500000000000)
  | .inr (.inl (false, .inr (1, false))) => (-786721810727 / 500000000000)
  | .inr (.inl (false, .inr (1, true))) => (798075135877 / 500000000000)
  | .inr (.inl (false, .inr (2, false))) => (-786721810727 / 500000000000)
  | .inr (.inl (false, .inr (2, true))) => (798075135877 / 500000000000)
  | .inr (.inl (false, .inr (3, false))) => (-786721810727 / 500000000000)
  | .inr (.inl (false, .inr (3, true))) => (798075135877 / 500000000000)
  | .inr (.inl (false, .inr (4, false))) => (-786721810727 / 500000000000)
  | .inr (.inl (false, .inr (4, true))) => (798075135877 / 500000000000)
  | .inr (.inl (false, .inr (5, false))) => (-786721810727 / 500000000000)
  | .inr (.inl (false, .inr (5, true))) => (798075135877 / 500000000000)
  | .inr (.inl (true, .inl (0, false))) => (3823 / 125000)
  | .inr (.inl (true, .inl (0, true))) => (-844168272727 / 1000000000000)
  | .inr (.inl (true, .inl (1, false))) => (-844168272727 / 1000000000000)
  | .inr (.inl (true, .inl (1, true))) => (-428813 / 500000)
  | .inr (.inl (true, .inl (2, false))) => (-205397675011 / 200000000000)
  | .inr (.inl (true, .inl (2, true))) => (-1021468625091 / 1000000000000)
  | .inr (.inl (true, .inl (3, false))) => (-1021468625091 / 1000000000000)
  | .inr (.inl (true, .inl (3, true))) => (-258817 / 250000)
  | .inr (.inl (true, .inl (4, false))) => (-258817 / 250000)
  | .inr (.inl (true, .inl (4, true))) => (-258817 / 250000)
  | .inr (.inl (true, .inl (5, false))) => (-258817 / 250000)
  | .inr (.inl (true, .inl (5, true))) => (-258817 / 250000)
  | .inr (.inl (true, .inl (6, false))) => (-258817 / 250000)
  | .inr (.inl (true, .inl (6, true))) => (-258817 / 250000)
  | .inr (.inl (true, .inl (7, false))) => (-258817 / 250000)
  | .inr (.inl (true, .inl (7, true))) => (-258817 / 250000)
  | .inr (.inl (true, .inl (8, false))) => (-258817 / 250000)
  | .inr (.inl (true, .inl (8, true))) => (-258817 / 250000)
  | .inr (.inl (true, .inl (9, false))) => (-258817 / 250000)
  | .inr (.inl (true, .inl (9, true))) => (-258817 / 250000)
  | .inr (.inl (true, .inl (10, false))) => (-258817 / 250000)
  | .inr (.inl (true, .inl (10, true))) => (-258817 / 250000)
  | .inr (.inl (true, .inl (11, false))) => (-258817 / 250000)
  | .inr (.inl (true, .inl (11, true))) => (-258817 / 250000)
  | .inr (.inl (true, .inl (12, false))) => (-258817 / 250000)
  | .inr (.inl (true, .inr (0, false))) => (-3823 / 125000)
  | .inr (.inl (true, .inr (1, false))) => (-3823 / 125000)
  | .inr (.inl (true, .inr (2, false))) => (-3823 / 125000)
  | .inr (.inl (true, .inr (3, false))) => (-3823 / 125000)
  | .inr (.inl (true, .inr (4, false))) => (-3823 / 125000)
  | .inr (.inl (true, .inr (5, false))) => (-3823 / 125000)
  | _ => 0

def certificate : UpperCertificate Row ℚ where
  multiplier := multipliers
  rowCap i := ((data.linearProblem.rows i).support (multipliers i)).getD 0
  residualBound := (44219 / 54350250000000000)

def bound : ℚ := (474578832586954146229 / 23688393411750000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : data.verifyTransportUpper certificate bound = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem payoff_pieces : ∀ h, (payout h).verifyPieces firstGrid.cell lastGrid.cell = true := by
  decide +kernel

theorem witness_gap :
    0 ≤ bound - (DufetelleMath.Examples.ArchivedSPXPrimal.September1030.Fixings02Autocall.pairLeft.price DufetelleMath.Examples.ArchivedSPXPrimal.September1030.Fixings02Autocall.contract - DufetelleMath.Examples.ArchivedSPXPrimal.September1030.Fixings02Autocall.pairRight.price DufetelleMath.Examples.ArchivedSPXPrimal.September1030.Fixings02Autocall.contract) ∧ bound - (DufetelleMath.Examples.ArchivedSPXPrimal.September1030.Fixings02Autocall.pairLeft.price DufetelleMath.Examples.ArchivedSPXPrimal.September1030.Fixings02Autocall.contract - DufetelleMath.Examples.ArchivedSPXPrimal.September1030.Fixings02Autocall.pairRight.price DufetelleMath.Examples.ArchivedSPXPrimal.September1030.Fixings02Autocall.contract) ≤ (1 / 100000 : ℚ) := by
  rw [DufetelleMath.Examples.ArchivedSPXPrimal.September1030.Fixings02Autocall.price_gap]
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
    (776451 / 871694),
    (398180 / 435847),
    (816269 / 871694),
    (4160981 / 4358470),
    (418089 / 435847),
    (856087 / 871694),
    (437998 / 435847),
    (895905 / 871694),
    (457907 / 435847),
    (935723 / 871694),
    (477816 / 435847),
    (975541 / 871694)]
  zero := by decide +kernel
  increasing := by unfold StrictMono; decide +kernel

def lastGrid : RationalCutGrid 13 where
  cut := ![
    0,
    (128297 / 144934),
    (325677 / 362335),
    (197380 / 217401),
    (404629 / 434802),
    (2062621 / 2174010),
    (69083 / 72467),
    (424367 / 434802),
    (217118 / 217401),
    (148035 / 144934),
    (226987 / 217401),
    (463843 / 434802),
    (78952 / 72467),
    (483581 / 434802)]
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
  | .inl ((), .inl false) => (2050627 / 2000000)
  | .inl ((), .inr (.inl (⟨4, _⟩, false))) => (534613080359 / 1000000000000)
  | .inl ((), .inr (.inl (⟨5, _⟩, true))) => (13365327009 / 125000000000)
  | .inl ((), .inr (.inl (⟨7, _⟩, true))) => (41821254279 / 1000000000000)
  | .inl ((), .inr (.inr (.inl ⟨3, _⟩))) => (-641535696431 / 1000000000000)
  | .inl ((), .inr (.inr (.inl ⟨4, _⟩))) => (13365327009 / 125000000000)
  | .inl ((), .inr (.inr (.inl ⟨5, _⟩))) => (-277583757767 / 500000000000)
  | .inl ((), .inr (.inr (.inl ⟨6, _⟩))) => (41821254279 / 1000000000000)
  | .inl ((), .inr (.inr (.inr ⟨0, _⟩))) => (3301683453397 / 1000000000000)
  | .inl ((), .inr (.inr (.inr ⟨1, _⟩))) => (-2670520800257 / 500000000000)
  | .inl ((), .inr (.inr (.inr ⟨2, _⟩))) => (3316840914873 / 1000000000000)
  | .inl ((), .inr (.inr (.inr ⟨3, _⟩))) => (-284656507253 / 125000000000)
  | .inl ((), .inr (.inr (.inr ⟨4, _⟩))) => (121605757253 / 250000000000)
  | .inl ((), .inr (.inr (.inr ⟨7, _⟩))) => (64168282657 / 125000000000)
  | .inr (.inl ((), .inl (1, true))) => (5620543489 / 125000000000)
  | .inr (.inl ((), .inl (2, false))) => (5620543489 / 125000000000)
  | .inr (.inl ((), .inl (2, true))) => (37470289927 / 500000000000)
  | .inr (.inl ((), .inl (3, false))) => (37470289927 / 500000000000)
  | .inr (.inl ((), .inl (3, true))) => (7162966389 / 250000000000)
  | .inr (.inl ((), .inl (4, false))) => (7162966389 / 250000000000)
  | .inr (.inl ((), .inl (4, true))) => (51848589463 / 1000000000000)
  | .inr (.inl ((), .inl (5, false))) => (51848589463 / 1000000000000)
  | .inr (.inl ((), .inl (5, true))) => (1441194261 / 25000000000)
  | .inr (.inl ((), .inl (6, false))) => (1441194261 / 25000000000)
  | .inr (.inl ((), .inl (6, true))) => (17477659667 / 500000000000)
  | .inr (.inl ((), .inl (7, false))) => (17477659667 / 500000000000)
  | .inr (.inl ((), .inl (7, true))) => (23303546223 / 1000000000000)
  | .inr (.inl ((), .inl (8, false))) => (23303546223 / 1000000000000)
  | .inr (.inl ((), .inl (8, true))) => (11651773111 / 1000000000000)
  | .inr (.inl ((), .inl (9, false))) => (11651773111 / 1000000000000)
  | .inr (.inl ((), .inr (0, true))) => (209591868323 / 200000000000)
  | .inr (.inl ((), .inr (1, true))) => (209591868323 / 200000000000)
  | .inr (.inl ((), .inr (2, true))) => (209591868323 / 200000000000)
  | .inr (.inl ((), .inr (3, true))) => (209591868323 / 200000000000)
  | .inr (.inl ((), .inr (4, false))) => (510388936881 / 1000000000000)
  | .inr (.inl ((), .inr (4, true))) => (64168282657 / 125000000000)
  | .inr (.inl ((), .inr (5, false))) => (510388936881 / 1000000000000)
  | .inr (.inl ((), .inr (5, true))) => (64168282657 / 125000000000)
  | .inr (.inl ((), .inr (6, false))) => (510388936881 / 1000000000000)
  | .inr (.inl ((), .inr (6, true))) => (64168282657 / 125000000000)
  | .inr (.inl ((), .inr (7, false))) => (2050627 / 2000000)
  | .inr (.inl ((), .inr (8, false))) => (2050627 / 2000000)
  | .inr (.inl ((), .inr (9, false))) => (2050627 / 2000000)
  | .inr (.inl ((), .inr (10, false))) => (2050627 / 2000000)
  | .inr (.inl ((), .inr (11, false))) => (2050627 / 2000000)
  | .inr (.inl ((), .inr (12, false))) => (2050627 / 2000000)
  | _ => 0

def certificate : UpperCertificate Row ℚ where
  multiplier := multipliers
  rowCap i := ((data.linearProblem.rows i).support (multipliers i)).getD 0
  residualBound := (1 / 1000000000000)

def bound : ℚ := (32589326459778471989339 / 31584524549000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : data.verifyTransportUpper certificate bound = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem payoff_pieces : ∀ h, (payout h).verifyPieces firstGrid.cell lastGrid.cell = true := by
  decide +kernel

theorem witness_gap :
    0 ≤ bound - (DufetelleMath.Examples.ArchivedSPXPrimal.September1030.Fixings02Memory.highLaw.price DufetelleMath.Examples.ArchivedSPXPrimal.September1030.Fixings02Memory.contract) ∧ bound - (DufetelleMath.Examples.ArchivedSPXPrimal.September1030.Fixings02Memory.highLaw.price DufetelleMath.Examples.ArchivedSPXPrimal.September1030.Fixings02Memory.contract) ≤ (1 / 100000 : ℚ) := by
  rw [DufetelleMath.Examples.ArchivedSPXPrimal.September1030.Fixings02Memory.high_price]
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
  | .inl ((), .inl false) => (-589823930851 / 500000000000)
  | .inl ((), .inl true) => (27753319149 / 200000000000)
  | .inl ((), .inr (.inl (⟨5, _⟩, true))) => (940396408859 / 1000000000000)
  | .inl ((), .inr (.inl (⟨6, _⟩, false))) => (921957936511 / 1000000000000)
  | .inl ((), .inr (.inr (.inl ⟨0, _⟩))) => (-35006746347 / 250000000000)
  | .inl ((), .inr (.inr (.inl ⟨3, _⟩))) => (-160325962623 / 200000000000)
  | .inl ((), .inr (.inr (.inl ⟨4, _⟩))) => (186235434537 / 100000000000)
  | .inl ((), .inr (.inr (.inl ⟨5, _⟩))) => (-921957936511 / 1000000000000)
  | .inl ((), .inr (.inr (.inr ⟨1, _⟩))) => (-2770285856867 / 1000000000000)
  | .inl ((), .inr (.inr (.inr ⟨2, _⟩))) => (487154852031 / 125000000000)
  | .inl ((), .inr (.inr (.inr ⟨3, _⟩))) => (-444053106383 / 250000000000)
  | .inl ((), .inr (.inr (.inr ⟨4, _⟩))) => (1637445829787 / 1000000000000)
  | .inl ((), .inr (.inr (.inr ⟨10, _⟩))) => (27753319149 / 200000000000)
  | .inr (.inl ((), .inl (0, false))) => (585420680851 / 500000000000)
  | .inr (.inl ((), .inl (0, true))) => (173251535783 / 1000000000000)
  | .inr (.inl ((), .inl (1, false))) => (173251535783 / 1000000000000)
  | .inr (.inl ((), .inl (1, true))) => (9869 / 62500)
  | .inr (.inl ((), .inl (2, false))) => (29607 / 500000)
  | .inr (.inl ((), .inl (2, true))) => (29607 / 500000)
  | .inr (.inl ((), .inl (3, false))) => (29607 / 500000)
  | .inr (.inl ((), .inl (3, true))) => (29607 / 500000)
  | .inr (.inl ((), .inl (4, false))) => (29607 / 500000)
  | .inr (.inl ((), .inl (4, true))) => (29607 / 500000)
  | .inr (.inl ((), .inl (5, false))) => (1417356383 / 62500000000)
  | .inr (.inl ((), .inl (5, true))) => (22047765957 / 1000000000000)
  | .inr (.inl ((), .inl (6, false))) => (22047765957 / 1000000000000)
  | .inr (.inl ((), .inl (6, true))) => (9449042553 / 500000000000)
  | .inr (.inl ((), .inl (7, false))) => (9449042553 / 500000000000)
  | .inr (.inl ((), .inl (7, true))) => (3149680851 / 200000000000)
  | .inr (.inl ((), .inl (8, false))) => (3149680851 / 200000000000)
  | .inr (.inl ((), .inl (8, true))) => (3149680851 / 250000000000)
  | .inr (.inl ((), .inl (9, false))) => (3149680851 / 250000000000)
  | .inr (.inl ((), .inl (9, true))) => (9449042553 / 1000000000000)
  | .inr (.inl ((), .inl (10, false))) => (9449042553 / 1000000000000)
  | .inr (.inl ((), .inl (10, true))) => (3149680851 / 500000000000)
  | .inr (.inl ((), .inl (11, false))) => (3149680851 / 500000000000)
  | .inr (.inl ((), .inl (11, true))) => (3149680851 / 1000000000000)
  | .inr (.inl ((), .inl (12, false))) => (3149680851 / 1000000000000)
  | .inr (.inl ((), .inr (0, false))) => (-585420680851 / 500000000000)
  | .inr (.inl ((), .inr (0, true))) => (27753319149 / 200000000000)
  | .inr (.inl ((), .inr (1, false))) => (-523057 / 500000)
  | .inr (.inl ((), .inr (2, false))) => (-523057 / 500000)
  | .inr (.inl ((), .inr (3, false))) => (-523057 / 500000)
  | .inr (.inl ((), .inr (4, false))) => (-523057 / 500000)
  | .inr (.inl ((), .inr (5, false))) => (-600352430851 / 500000000000)
  | .inr (.inl ((), .inr (5, true))) => (27753319149 / 200000000000)
  | .inr (.inl ((), .inr (6, false))) => (-600352430851 / 500000000000)
  | .inr (.inl ((), .inr (6, true))) => (27753319149 / 200000000000)
  | .inr (.inl ((), .inr (7, false))) => (-589823930851 / 500000000000)
  | .inr (.inl ((), .inr (7, true))) => (27753319149 / 200000000000)
  | .inr (.inl ((), .inr (8, false))) => (-589823930851 / 500000000000)
  | .inr (.inl ((), .inr (8, true))) => (27753319149 / 200000000000)
  | .inr (.inl ((), .inr (9, false))) => (-589823930851 / 500000000000)
  | .inr (.inl ((), .inr (9, true))) => (27753319149 / 200000000000)
  | .inr (.inl ((), .inr (10, false))) => (-589823930851 / 500000000000)
  | .inr (.inl ((), .inr (10, true))) => (27753319149 / 200000000000)
  | .inr (.inl ((), .inr (11, false))) => (-589823930851 / 500000000000)
  | .inr (.inl ((), .inr (11, true))) => (27753319149 / 200000000000)
  | .inr (.inl ((), .inr (12, false))) => (-589823930851 / 500000000000)
  | .inr (.inl ((), .inr (12, true))) => (27753319149 / 200000000000)
  | _ => 0

def certificate : UpperCertificate Row ℚ where
  multiplier := multipliers
  rowCap i := ((data.linearProblem.rows i).support (multipliers i)).getD 0
  residualBound := (61903 / 108961750000000000)

def bound : ℚ := (-47430878838040774904911 / 47376786823500000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : data.verifyTransportUpper certificate bound = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem payoff_pieces : ∀ h, (payout h).verifyPieces firstGrid.cell lastGrid.cell = true := by
  decide +kernel

theorem witness_gap :
    0 ≤ bound - (-DufetelleMath.Examples.ArchivedSPXPrimal.September1030.Fixings02Memory.lowLaw.price DufetelleMath.Examples.ArchivedSPXPrimal.September1030.Fixings02Memory.contract) ∧ bound - (-DufetelleMath.Examples.ArchivedSPXPrimal.September1030.Fixings02Memory.lowLaw.price DufetelleMath.Examples.ArchivedSPXPrimal.September1030.Fixings02Memory.contract) ≤ (1 / 100000 : ℚ) := by
  rw [DufetelleMath.Examples.ArchivedSPXPrimal.September1030.Fixings02Memory.low_price]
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
  | .inl ((), .inl false) => (-96246783637 / 1000000000000)
  | .inl ((), .inl true) => (21634583461 / 250000000000)
  | .inl ((), .inr (.inl (⟨1, _⟩, true))) => (18221614621 / 1000000000000)
  | .inl ((), .inr (.inl (⟨4, _⟩, false))) => (55789279757 / 250000000000)
  | .inl ((), .inr (.inl (⟨5, _⟩, true))) => (22315711903 / 500000000000)
  | .inl ((), .inr (.inl (⟨12, _⟩, false))) => (41984404727 / 500000000000)
  | .inl ((), .inr (.inr (.inl ⟨0, _⟩))) => (-93502957143 / 1000000000000)
  | .inl ((), .inr (.inr (.inl ⟨1, _⟩))) => (18221614621 / 1000000000000)
  | .inl ((), .inr (.inr (.inl ⟨3, _⟩))) => (-133894271417 / 500000000000)
  | .inl ((), .inr (.inr (.inl ⟨4, _⟩))) => (22315711903 / 500000000000)
  | .inl ((), .inr (.inr (.inl ⟨5, _⟩))) => (-227545492777 / 200000000000)
  | .inl ((), .inr (.inr (.inr ⟨0, _⟩))) => (133629473911 / 250000000000)
  | .inl ((), .inr (.inr (.inr ⟨1, _⟩))) => (-543153464861 / 1000000000000)
  | .inl ((), .inr (.inr (.inr ⟨2, _⟩))) => (98403091153 / 250000000000)
  | .inl ((), .inr (.inr (.inr ⟨3, _⟩))) => (-475480544061 / 1000000000000)
  | .inl ((), .inr (.inr (.inr ⟨4, _⟩))) => (2476461167 / 31250000000)
  | .inl ((), .inr (.inr (.inr ⟨5, _⟩))) => (226958736473 / 200000000000)
  | .inl ((), .inr (.inr (.inr ⟨6, _⟩))) => (39078654299 / 125000000000)
  | .inl ((), .inr (.inr (.inr ⟨10, _⟩))) => (21634583461 / 250000000000)
  | .inr (.inl (false, .inl (0, false))) => (715917103181 / 500000000000)
  | .inr (.inl (false, .inl (0, true))) => (2050627 / 2000000)
  | .inr (.inl (false, .inl (1, false))) => (2050627 / 2000000)
  | .inr (.inl (false, .inl (1, true))) => (2050627 / 2000000)
  | .inr (.inl (false, .inl (2, false))) => (1117749335287 / 1000000000000)
  | .inr (.inl (false, .inl (2, true))) => (553048795649 / 500000000000)
  | .inr (.inl (false, .inl (3, false))) => (553048795649 / 500000000000)
  | .inr (.inl (false, .inl (3, true))) => (540136904327 / 500000000000)
  | .inr (.inl (false, .inl (4, false))) => (540136904327 / 500000000000)
  | .inr (.inl (false, .inl (4, true))) => (1059614782539 / 1000000000000)
  | .inr (.inl (false, .inl (5, false))) => (220937279601 / 200000000000)
  | .inr (.inl (false, .inl (5, true))) => (1098115767343 / 1000000000000)
  | .inr (.inl (false, .inl (6, false))) => (1098115767343 / 1000000000000)
  | .inr (.inl (false, .inl (6, true))) => (1065262614033 / 1000000000000)
  | .inr (.inl (false, .inl (7, false))) => (1065262614033 / 1000000000000)
  | .inr (.inl (false, .inl (7, true))) => (1032409460723 / 1000000000000)
  | .inr (.inl (false, .inl (8, false))) => (1032409460723 / 1000000000000)
  | .inr (.inl (false, .inl (8, true))) => (2050627 / 2000000)
  | .inr (.inl (false, .inl (9, false))) => (2050627 / 2000000)
  | .inr (.inl (false, .inl (9, true))) => (2050627 / 2000000)
  | .inr (.inl (false, .inl (10, false))) => (2050627 / 2000000)
  | .inr (.inl (false, .inl (10, true))) => (2050627 / 2000000)
  | .inr (.inl (false, .inl (11, false))) => (2050627 / 2000000)
  | .inr (.inl (false, .inl (11, true))) => (2050627 / 2000000)
  | .inr (.inl (false, .inl (12, false))) => (2050627 / 2000000)
  | .inr (.inl (false, .inl (12, true))) => (2050627 / 2000000)
  | .inr (.inl (false, .inl (13, false))) => (2050627 / 2000000)
  | .inr (.inl (false, .inr (0, false))) => (-715917103181 / 500000000000)
  | .inr (.inl (false, .inr (0, true))) => (723711458379 / 500000000000)
  | .inr (.inl (false, .inr (1, false))) => (-715917103181 / 500000000000)
  | .inr (.inl (false, .inr (1, true))) => (723711458379 / 500000000000)
  | .inr (.inl (false, .inr (2, false))) => (-715917103181 / 500000000000)
  | .inr (.inl (false, .inr (2, true))) => (723711458379 / 500000000000)
  | .inr (.inl (false, .inr (3, false))) => (-715917103181 / 500000000000)
  | .inr (.inl (false, .inr (3, true))) => (723711458379 / 500000000000)
  | .inr (.inl (false, .inr (4, false))) => (-1122285397049 / 1000000000000)
  | .inr (.inl (false, .inr (4, true))) => (227545492777 / 200000000000)
  | .inr (.inl (false, .inr (5, false))) => (-1122285397049 / 1000000000000)
  | .inr (.inl (false, .inr (5, true))) => (227545492777 / 200000000000)
  | .inr (.inl (false, .inr (6, false))) => (-1122285397049 / 1000000000000)
  | .inr (.inl (false, .inr (6, true))) => (227545492777 / 200000000000)
  | .inr (.inl (false, .inr (12, false))) => (-1137284111 / 500000000000)
  | .inr (.inl (false, .inr (12, true))) => (2569524391 / 1000000000000)
  | .inr (.inl (true, .inl (0, false))) => (87440283637 / 1000000000000)
  | .inr (.inl (true, .inl (0, true))) => (-853951772727 / 1000000000000)
  | .inr (.inl (true, .inl (1, false))) => (-853951772727 / 1000000000000)
  | .inr (.inl (true, .inl (1, true))) => (-1734819 / 2000000)
  | .inr (.inl (true, .inl (2, false))) => (-959845335287 / 1000000000000)
  | .inr (.inl (true, .inl (2, true))) => (-23929135237 / 25000000000)
  | .inr (.inl (true, .inl (3, false))) => (-23929135237 / 25000000000)
  | .inr (.inl (true, .inl (3, true))) => (-1932199 / 2000000)
  | .inr (.inl (true, .inl (4, false))) => (-1932199 / 2000000)
  | .inr (.inl (true, .inl (4, true))) => (-1932199 / 2000000)
  | .inr (.inl (true, .inl (5, false))) => (-505585557733 / 500000000000)
  | .inr (.inl (true, .inl (5, true))) => (-25289098987 / 25000000000)
  | .inr (.inl (true, .inl (6, false))) => (-252441310333 / 250000000000)
  | .inr (.inl (true, .inl (6, true))) => (-202705635911 / 200000000000)
  | .inr (.inl (true, .inl (7, false))) => (-202705635911 / 200000000000)
  | .inr (.inl (true, .inl (7, true))) => (-1015492399629 / 1000000000000)
  | .inr (.inl (true, .inl (8, false))) => (-1015492399629 / 1000000000000)
  | .inr (.inl (true, .inl (8, true))) => (-1017456619703 / 1000000000000)
  | .inr (.inl (true, .inl (9, false))) => (-1017456619703 / 1000000000000)
  | .inr (.inl (true, .inl (9, true))) => (-1019420839777 / 1000000000000)
  | .inr (.inl (true, .inl (10, false))) => (-1019420839777 / 1000000000000)
  | .inr (.inl (true, .inl (10, true))) => (-255346264963 / 250000000000)
  | .inr (.inl (true, .inl (11, false))) => (-255346264963 / 250000000000)
  | .inr (.inl (true, .inl (11, true))) => (-511674639963 / 500000000000)
  | .inr (.inl (true, .inl (12, false))) => (-511674639963 / 500000000000)
  | .inr (.inl (true, .inl (12, true))) => (-2050627 / 2000000)
  | .inr (.inl (true, .inl (13, false))) => (-2050627 / 2000000)
  | .inr (.inl (true, .inr (0, false))) => (-87440283637 / 1000000000000)
  | .inr (.inl (true, .inr (0, true))) => (75281342523 / 1000000000000)
  | .inr (.inl (true, .inr (1, false))) => (-41601 / 2000000)
  | .inr (.inl (true, .inr (2, false))) => (-41601 / 2000000)
  | .inr (.inl (true, .inr (3, false))) => (-41601 / 2000000)
  | .inr (.inl (true, .inr (4, false))) => (-117303783637 / 1000000000000)
  | .inr (.inl (true, .inr (4, true))) => (21634583461 / 250000000000)
  | .inr (.inl (true, .inr (5, false))) => (-117303783637 / 1000000000000)
  | .inr (.inl (true, .inr (5, true))) => (21634583461 / 250000000000)
  | .inr (.inl (true, .inr (6, false))) => (-117303783637 / 1000000000000)
  | .inr (.inl (true, .inr (6, true))) => (21634583461 / 250000000000)
  | .inr (.inl (true, .inr (7, false))) => (-96246783637 / 1000000000000)
  | .inr (.inl (true, .inr (7, true))) => (21634583461 / 250000000000)
  | .inr (.inl (true, .inr (8, false))) => (-96246783637 / 1000000000000)
  | .inr (.inl (true, .inr (8, true))) => (21634583461 / 250000000000)
  | .inr (.inl (true, .inr (9, false))) => (-96246783637 / 1000000000000)
  | .inr (.inl (true, .inr (9, true))) => (21634583461 / 250000000000)
  | .inr (.inl (true, .inr (10, false))) => (-96246783637 / 1000000000000)
  | .inr (.inl (true, .inr (10, true))) => (21634583461 / 250000000000)
  | .inr (.inl (true, .inr (11, false))) => (-96246783637 / 1000000000000)
  | .inr (.inl (true, .inr (11, true))) => (21634583461 / 250000000000)
  | _ => 0

def certificate : UpperCertificate Row ℚ where
  multiplier := multipliers
  rowCap i := ((data.linearProblem.rows i).support (multipliers i)).getD 0
  residualBound := (1 / 500000000000)

def bound : ℚ := (606417315293526900877 / 31584524549000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : data.verifyTransportUpper certificate bound = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem payoff_pieces : ∀ h, (payout h).verifyPieces firstGrid.cell lastGrid.cell = true := by
  decide +kernel

theorem witness_gap :
    0 ≤ bound - (DufetelleMath.Examples.ArchivedSPXPrimal.September1030.Fixings02Memory.pairLeft.price DufetelleMath.Examples.ArchivedSPXPrimal.September1030.Fixings02Memory.contract - DufetelleMath.Examples.ArchivedSPXPrimal.September1030.Fixings02Memory.pairRight.price DufetelleMath.Examples.ArchivedSPXPrimal.September1030.Fixings02Memory.contract) ∧ bound - (DufetelleMath.Examples.ArchivedSPXPrimal.September1030.Fixings02Memory.pairLeft.price DufetelleMath.Examples.ArchivedSPXPrimal.September1030.Fixings02Memory.contract - DufetelleMath.Examples.ArchivedSPXPrimal.September1030.Fixings02Memory.pairRight.price DufetelleMath.Examples.ArchivedSPXPrimal.September1030.Fixings02Memory.contract) ≤ (1 / 100000 : ℚ) := by
  rw [DufetelleMath.Examples.ArchivedSPXPrimal.September1030.Fixings02Memory.price_gap]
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
    (776451 / 871694),
    (398180 / 435847),
    (816269 / 871694),
    (418089 / 435847),
    (856087 / 871694),
    (437998 / 435847),
    (895905 / 871694),
    (457907 / 435847),
    (935723 / 871694),
    (477816 / 435847),
    (975541 / 871694)]
  zero := by decide +kernel
  increasing := by unfold StrictMono; decide +kernel

def lastGrid : RationalCutGrid 12 where
  cut := ![
    0,
    (254293 / 289682),
    (645513 / 724205),
    (391220 / 434523),
    (802001 / 869046),
    (136927 / 144841),
    (841123 / 869046),
    (430342 / 434523),
    (293415 / 289682),
    (449903 / 434523),
    (919367 / 869046),
    (156488 / 144841),
    (958489 / 869046)]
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
  | .inl ((), .inl false) => (258817 / 250000)
  | .inl ((), .inr (.inr (.inl ⟨0, _⟩))) => (-11983639209 / 31250000000)
  | .inl ((), .inr (.inr (.inl ⟨5, _⟩))) => (-5392845573 / 7812500000)
  | .inl ((), .inr (.inr (.inr ⟨0, _⟩))) => (7363031822341 / 1000000000000)
  | .inl ((), .inr (.inr (.inr ⟨1, _⟩))) => (-11274642477959 / 1000000000000)
  | .inl ((), .inr (.inr (.inr ⟨2, _⟩))) => (1610663211137 / 500000000000)
  | .inl ((), .inr (.inr (.inr ⟨7, _⟩))) => (5392845573 / 7812500000)
  | .inr (.inl ((), .inl (2, false))) => (99438878133 / 1000000000000)
  | .inr (.inl ((), .inl (2, true))) => (372895793 / 4000000000)
  | .inr (.inl ((), .inl (3, false))) => (372895793 / 4000000000)
  | .inr (.inl ((), .inl (3, true))) => (38843311771 / 500000000000)
  | .inr (.inl ((), .inl (4, false))) => (38843311771 / 500000000000)
  | .inr (.inl ((), .inl (4, true))) => (62149298833 / 1000000000000)
  | .inr (.inl ((), .inl (5, false))) => (62149298833 / 1000000000000)
  | .inr (.inl ((), .inl (5, true))) => (372895793 / 8000000000)
  | .inr (.inl ((), .inl (6, false))) => (372895793 / 8000000000)
  | .inr (.inl ((), .inl (6, true))) => (31074649417 / 1000000000000)
  | .inr (.inl ((), .inl (7, false))) => (31074649417 / 1000000000000)
  | .inr (.inl ((), .inl (7, true))) => (3884331177 / 250000000000)
  | .inr (.inl ((), .inl (8, false))) => (3884331177 / 250000000000)
  | .inr (.inl ((), .inr (0, true))) => (214700327811 / 200000000000)
  | .inr (.inl ((), .inr (1, false))) => (170788531709 / 500000000000)
  | .inr (.inl ((), .inr (1, true))) => (5392845573 / 7812500000)
  | .inr (.inl ((), .inr (2, false))) => (170788531709 / 500000000000)
  | .inr (.inl ((), .inr (2, true))) => (5392845573 / 7812500000)
  | .inr (.inl ((), .inr (3, false))) => (170788531709 / 500000000000)
  | .inr (.inl ((), .inr (3, true))) => (5392845573 / 7812500000)
  | .inr (.inl ((), .inr (4, false))) => (170788531709 / 500000000000)
  | .inr (.inl ((), .inr (4, true))) => (5392845573 / 7812500000)
  | .inr (.inl ((), .inr (5, false))) => (170788531709 / 500000000000)
  | .inr (.inl ((), .inr (5, true))) => (5392845573 / 7812500000)
  | .inr (.inl ((), .inr (6, false))) => (258817 / 250000)
  | .inr (.inl ((), .inr (7, false))) => (258817 / 250000)
  | .inr (.inl ((), .inr (8, false))) => (258817 / 250000)
  | .inr (.inl ((), .inr (9, false))) => (258817 / 250000)
  | .inr (.inl ((), .inr (10, false))) => (258817 / 250000)
  | .inr (.inl ((), .inr (11, false))) => (258817 / 250000)
  | _ => 0

def certificate : UpperCertificate Row ℚ where
  multiplier := multipliers
  rowCap i := ((data.linearProblem.rows i).support (multipliers i)).getD 0
  residualBound := (63577 / 72420500000000000)

def bound : ℚ := (98899382245285736835647 / 94692772990500000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : data.verifyTransportUpper certificate bound = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem payoff_pieces : ∀ h, (payout h).verifyPieces firstGrid.cell lastGrid.cell = true := by
  decide +kernel

theorem witness_gap :
    0 ≤ bound - (DufetelleMath.Examples.ArchivedSPXPrimal.September1030.Fixings03Autocall.highLaw.price DufetelleMath.Examples.ArchivedSPXPrimal.September1030.Fixings03Autocall.contract) ∧ bound - (DufetelleMath.Examples.ArchivedSPXPrimal.September1030.Fixings03Autocall.highLaw.price DufetelleMath.Examples.ArchivedSPXPrimal.September1030.Fixings03Autocall.contract) ≤ (1 / 100000 : ℚ) := by
  rw [DufetelleMath.Examples.ArchivedSPXPrimal.September1030.Fixings03Autocall.high_price]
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
  | .inl ((), .inl false) => (-258817 / 250000)
  | .inl ((), .inr (.inl (⟨5, _⟩, false))) => (92060063509 / 100000000000)
  | .inl ((), .inr (.inr (.inl ⟨4, _⟩))) => (92060063509 / 100000000000)
  | .inl ((), .inr (.inr (.inl ⟨5, _⟩))) => (-92060063509 / 100000000000)
  | .inl ((), .inr (.inr (.inr ⟨1, _⟩))) => (-3219420409091 / 500000000000)
  | .inl ((), .inr (.inr (.inr ⟨2, _⟩))) => (7426393090909 / 1000000000000)
  | .inr (.inl ((), .inl (0, false))) => (528147 / 500000)
  | .inr (.inl ((), .inl (0, true))) => (37877209091 / 200000000000)
  | .inr (.inl ((), .inl (1, false))) => (37877209091 / 200000000000)
  | .inr (.inl ((), .inl (1, true))) => (176049 / 1000000)
  | .inr (.inl ((), .inr (0, false))) => (-528147 / 500000)
  | .inr (.inl ((), .inr (1, false))) => (-528147 / 500000)
  | .inr (.inl ((), .inr (2, false))) => (-528147 / 500000)
  | .inr (.inl ((), .inr (3, false))) => (-528147 / 500000)
  | .inr (.inl ((), .inr (4, false))) => (-528147 / 500000)
  | .inr (.inl ((), .inr (5, false))) => (-528147 / 500000)
  | .inr (.inl ((), .inr (6, false))) => (-258817 / 250000)
  | .inr (.inl ((), .inr (7, false))) => (-258817 / 250000)
  | .inr (.inl ((), .inr (8, false))) => (-258817 / 250000)
  | .inr (.inl ((), .inr (9, false))) => (-258817 / 250000)
  | .inr (.inl ((), .inr (10, false))) => (-258817 / 250000)
  | .inr (.inl ((), .inr (11, false))) => (-258817 / 250000)
  | _ => 0

def certificate : UpperCertificate Row ℚ where
  multiplier := multipliers
  rowCap i := ((data.linearProblem.rows i).support (multipliers i)).getD 0
  residualBound := (201067 / 434523000000000000)

def bound : ℚ := (-7918608365096728605039 / 7891064415875000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : data.verifyTransportUpper certificate bound = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem payoff_pieces : ∀ h, (payout h).verifyPieces firstGrid.cell lastGrid.cell = true := by
  decide +kernel

theorem witness_gap :
    0 ≤ bound - (-DufetelleMath.Examples.ArchivedSPXPrimal.September1030.Fixings03Autocall.lowLaw.price DufetelleMath.Examples.ArchivedSPXPrimal.September1030.Fixings03Autocall.contract) ∧ bound - (-DufetelleMath.Examples.ArchivedSPXPrimal.September1030.Fixings03Autocall.lowLaw.price DufetelleMath.Examples.ArchivedSPXPrimal.September1030.Fixings03Autocall.contract) ≤ (1 / 100000 : ℚ) := by
  rw [DufetelleMath.Examples.ArchivedSPXPrimal.September1030.Fixings03Autocall.low_price]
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
  | .inl ((), .inr (.inl (⟨5, _⟩, false))) => (36305983509 / 100000000000)
  | .inl ((), .inr (.inr (.inl ⟨4, _⟩))) => (36305983509 / 100000000000)
  | .inl ((), .inr (.inr (.inl ⟨5, _⟩))) => (-140591503509 / 100000000000)
  | .inl ((), .inr (.inr (.inr ⟨1, _⟩))) => (-1133710009091 / 500000000000)
  | .inl ((), .inr (.inr (.inr ⟨2, _⟩))) => (2212117090909 / 1000000000000)
  | .inl ((), .inr (.inr (.inr ⟨6, _⟩))) => (1303569 / 1250000)
  | .inr (.inl (false, .inl (0, false))) => (258817 / 250000)
  | .inr (.inl (false, .inl (0, true))) => (258817 / 250000)
  | .inr (.inl (false, .inl (1, false))) => (258817 / 250000)
  | .inr (.inl (false, .inl (1, true))) => (258817 / 250000)
  | .inr (.inl (false, .inl (2, false))) => (14525291 / 12500000)
  | .inr (.inl (false, .inl (2, true))) => (576317 / 500000)
  | .inr (.inl (false, .inl (3, false))) => (576317 / 500000)
  | .inr (.inl (false, .inl (3, true))) => (1411451 / 1250000)
  | .inr (.inl (false, .inl (4, false))) => (1411451 / 1250000)
  | .inr (.inl (false, .inl (4, true))) => (2764219 / 2500000)
  | .inr (.inl (false, .inl (5, false))) => (2764219 / 2500000)
  | .inr (.inl (false, .inl (5, true))) => (84548 / 78125)
  | .inr (.inl (false, .inl (6, false))) => (84548 / 78125)
  | .inr (.inl (false, .inl (6, true))) => (2646853 / 2500000)
  | .inr (.inl (false, .inl (7, false))) => (2646853 / 2500000)
  | .inr (.inl (false, .inl (7, true))) => (258817 / 250000)
  | .inr (.inl (false, .inl (8, false))) => (258817 / 250000)
  | .inr (.inl (false, .inl (8, true))) => (258817 / 250000)
  | .inr (.inl (false, .inl (9, false))) => (258817 / 250000)
  | .inr (.inl (false, .inl (9, true))) => (258817 / 250000)
  | .inr (.inl (false, .inl (10, false))) => (258817 / 250000)
  | .inr (.inl (false, .inl (10, true))) => (258817 / 250000)
  | .inr (.inl (false, .inl (11, false))) => (258817 / 250000)
  | .inr (.inl (false, .inl (11, true))) => (258817 / 250000)
  | .inr (.inl (false, .inl (12, false))) => (258817 / 250000)
  | .inr (.inl (false, .inr (0, false))) => (-258817 / 250000)
  | .inr (.inl (false, .inr (0, true))) => (1303569 / 1250000)
  | .inr (.inl (false, .inr (1, false))) => (-258817 / 250000)
  | .inr (.inl (false, .inr (1, true))) => (1303569 / 1250000)
  | .inr (.inl (false, .inr (2, false))) => (-258817 / 250000)
  | .inr (.inl (false, .inr (2, true))) => (1303569 / 1250000)
  | .inr (.inl (false, .inr (3, false))) => (-258817 / 250000)
  | .inr (.inl (false, .inr (3, true))) => (1303569 / 1250000)
  | .inr (.inl (false, .inr (4, false))) => (-258817 / 250000)
  | .inr (.inl (false, .inr (4, true))) => (1303569 / 1250000)
  | .inr (.inl (false, .inr (5, false))) => (-258817 / 250000)
  | .inr (.inl (false, .inr (5, true))) => (1303569 / 1250000)
  | .inr (.inl (true, .inl (0, false))) => (10513 / 500000)
  | .inr (.inl (true, .inl (0, true))) => (-169176390909 / 200000000000)
  | .inr (.inl (true, .inl (1, false))) => (-169176390909 / 200000000000)
  | .inr (.inl (true, .inl (1, true))) => (-859219 / 1000000)
  | .inr (.inl (true, .inl (2, false))) => (-24649357 / 25000000)
  | .inr (.inl (true, .inl (2, true))) => (-246369090909 / 250000000000)
  | .inr (.inl (true, .inl (3, false))) => (-246369090909 / 250000000000)
  | .inr (.inl (true, .inl (3, true))) => (-258817 / 250000)
  | .inr (.inl (true, .inl (4, false))) => (-258817 / 250000)
  | .inr (.inl (true, .inl (4, true))) => (-258817 / 250000)
  | .inr (.inl (true, .inl (5, false))) => (-258817 / 250000)
  | .inr (.inl (true, .inl (5, true))) => (-258817 / 250000)
  | .inr (.inl (true, .inl (6, false))) => (-258817 / 250000)
  | .inr (.inl (true, .inl (6, true))) => (-258817 / 250000)
  | .inr (.inl (true, .inl (7, false))) => (-258817 / 250000)
  | .inr (.inl (true, .inl (7, true))) => (-258817 / 250000)
  | .inr (.inl (true, .inl (8, false))) => (-258817 / 250000)
  | .inr (.inl (true, .inl (8, true))) => (-258817 / 250000)
  | .inr (.inl (true, .inl (9, false))) => (-258817 / 250000)
  | .inr (.inl (true, .inl (9, true))) => (-258817 / 250000)
  | .inr (.inl (true, .inl (10, false))) => (-258817 / 250000)
  | .inr (.inl (true, .inl (10, true))) => (-258817 / 250000)
  | .inr (.inl (true, .inl (11, false))) => (-258817 / 250000)
  | .inr (.inl (true, .inl (11, true))) => (-258817 / 250000)
  | .inr (.inl (true, .inl (12, false))) => (-258817 / 250000)
  | .inr (.inl (true, .inr (0, false))) => (-10513 / 500000)
  | .inr (.inl (true, .inr (1, false))) => (-10513 / 500000)
  | .inr (.inl (true, .inr (2, false))) => (-10513 / 500000)
  | .inr (.inl (true, .inr (3, false))) => (-10513 / 500000)
  | .inr (.inl (true, .inr (4, false))) => (-10513 / 500000)
  | .inr (.inl (true, .inr (5, false))) => (-10513 / 500000)
  | _ => 0

def certificate : UpperCertificate Row ℚ where
  multiplier := multipliers
  rowCap i := ((data.linearProblem.rows i).support (multipliers i)).getD 0
  residualBound := (201067 / 434523000000000000)

def bound : ℚ := (2866797251482377188281 / 94692772990500000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : data.verifyTransportUpper certificate bound = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem payoff_pieces : ∀ h, (payout h).verifyPieces firstGrid.cell lastGrid.cell = true := by
  decide +kernel

theorem witness_gap :
    0 ≤ bound - (DufetelleMath.Examples.ArchivedSPXPrimal.September1030.Fixings03Autocall.pairLeft.price DufetelleMath.Examples.ArchivedSPXPrimal.September1030.Fixings03Autocall.contract - DufetelleMath.Examples.ArchivedSPXPrimal.September1030.Fixings03Autocall.pairRight.price DufetelleMath.Examples.ArchivedSPXPrimal.September1030.Fixings03Autocall.contract) ∧ bound - (DufetelleMath.Examples.ArchivedSPXPrimal.September1030.Fixings03Autocall.pairLeft.price DufetelleMath.Examples.ArchivedSPXPrimal.September1030.Fixings03Autocall.contract - DufetelleMath.Examples.ArchivedSPXPrimal.September1030.Fixings03Autocall.pairRight.price DufetelleMath.Examples.ArchivedSPXPrimal.September1030.Fixings03Autocall.contract) ≤ (1 / 100000 : ℚ) := by
  rw [DufetelleMath.Examples.ArchivedSPXPrimal.September1030.Fixings03Autocall.price_gap]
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
    (776451 / 871694),
    (398180 / 435847),
    (816269 / 871694),
    (4160981 / 4358470),
    (418089 / 435847),
    (856087 / 871694),
    (437998 / 435847),
    (895905 / 871694),
    (457907 / 435847),
    (935723 / 871694),
    (477816 / 435847),
    (975541 / 871694)]
  zero := by decide +kernel
  increasing := by unfold StrictMono; decide +kernel

def lastGrid : RationalCutGrid 13 where
  cut := ![
    0,
    (254293 / 289682),
    (645513 / 724205),
    (391220 / 434523),
    (802001 / 869046),
    (4088249 / 4345230),
    (136927 / 144841),
    (841123 / 869046),
    (430342 / 434523),
    (293415 / 289682),
    (449903 / 434523),
    (919367 / 869046),
    (156488 / 144841),
    (958489 / 869046)]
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
  | .inl ((), .inl false) => (2050627 / 2000000)
  | .inl ((), .inr (.inl (⟨2, _⟩, false))) => (53951435589 / 500000000000)
  | .inl ((), .inr (.inl (⟨4, _⟩, false))) => (7549134319 / 200000000000)
  | .inl ((), .inr (.inl (⟨5, _⟩, true))) => (7549134319 / 1000000000000)
  | .inl ((), .inr (.inr (.inl ⟨0, _⟩))) => (-41161586869 / 500000000000)
  | .inl ((), .inr (.inr (.inl ⟨1, _⟩))) => (53951435589 / 500000000000)
  | .inl ((), .inr (.inr (.inl ⟨2, _⟩))) => (-33134428161 / 50000000000)
  | .inl ((), .inr (.inr (.inl ⟨3, _⟩))) => (-22647402957 / 500000000000)
  | .inl ((), .inr (.inr (.inl ⟨4, _⟩))) => (7549134319 / 1000000000000)
  | .inl ((), .inr (.inr (.inl ⟨5, _⟩))) => (-392039816061 / 1000000000000)
  | .inl ((), .inr (.inr (.inr ⟨0, _⟩))) => (100457151899 / 50000000000)
  | .inl ((), .inr (.inr (.inr ⟨1, _⟩))) => (-3361655995657 / 1000000000000)
  | .inl ((), .inr (.inr (.inr ⟨2, _⟩))) => (40467724869 / 15625000000)
  | .inl ((), .inr (.inr (.inr ⟨3, _⟩))) => (-3910707 / 2000000)
  | .inl ((), .inr (.inr (.inr ⟨4, _⟩))) => (1303569 / 4000000)
  | .inl ((), .inr (.inr (.inr ⟨7, _⟩))) => (392039816061 / 1000000000000)
  | .inr (.inl ((), .inl (1, true))) => (2713378599 / 100000000000)
  | .inr (.inl ((), .inl (2, false))) => (2713378599 / 100000000000)
  | .inr (.inl ((), .inl (2, true))) => (904459533 / 20000000000)
  | .inr (.inl ((), .inl (3, false))) => (904459533 / 20000000000)
  | .inr (.inl ((), .inl (3, true))) => (738990859 / 50000000000)
  | .inr (.inl ((), .inl (4, false))) => (738990859 / 50000000000)
  | .inr (.inl ((), .inl (4, true))) => (37061906431 / 1000000000000)
  | .inr (.inl ((), .inl (5, false))) => (37061906431 / 1000000000000)
  | .inr (.inl ((), .inl (5, true))) => (5329053593 / 125000000000)
  | .inr (.inl ((), .inl (6, false))) => (5329053593 / 125000000000)
  | .inr (.inl ((), .inl (6, true))) => (6618197577 / 250000000000)
  | .inr (.inl ((), .inl (7, false))) => (6618197577 / 250000000000)
  | .inr (.inl ((), .inl (7, true))) => (2206065859 / 125000000000)
  | .inr (.inl ((), .inl (8, false))) => (2206065859 / 125000000000)
  | .inr (.inl ((), .inl (8, true))) => (2206065859 / 250000000000)
  | .inr (.inl ((), .inl (9, false))) => (2206065859 / 250000000000)
  | .inr (.inl ((), .inr (0, true))) => (1066838741849 / 1000000000000)
  | .inr (.inl ((), .inr (1, false))) => (36664190973 / 500000000000)
  | .inr (.inl ((), .inr (1, true))) => (984571179697 / 1000000000000)
  | .inr (.inl ((), .inr (2, false))) => (36664190973 / 500000000000)
  | .inr (.inl ((), .inr (2, true))) => (984571179697 / 1000000000000)
  | .inr (.inl ((), .inr (3, false))) => (297651762483 / 500000000000)
  | .inr (.inl ((), .inr (3, true))) => (85957097531 / 200000000000)
  | .inr (.inl ((), .inr (4, false))) => (315669440973 / 500000000000)
  | .inr (.inl ((), .inr (4, true))) => (392039816061 / 1000000000000)
  | .inr (.inl ((), .inr (5, false))) => (315669440973 / 500000000000)
  | .inr (.inl ((), .inr (5, true))) => (392039816061 / 1000000000000)
  | .inr (.inl ((), .inr (6, false))) => (315669440973 / 500000000000)
  | .inr (.inl ((), .inr (6, true))) => (392039816061 / 1000000000000)
  | .inr (.inl ((), .inr (7, false))) => (2050627 / 2000000)
  | .inr (.inl ((), .inr (8, false))) => (2050627 / 2000000)
  | .inr (.inl ((), .inr (9, false))) => (2050627 / 2000000)
  | .inr (.inl ((), .inr (10, false))) => (2050627 / 2000000)
  | .inr (.inl ((), .inr (11, false))) => (2050627 / 2000000)
  | .inr (.inl ((), .inr (12, false))) => (2050627 / 2000000)
  | _ => 0

def certificate : UpperCertificate Row ℚ where
  multiplier := multipliers
  rowCap i := ((data.linearProblem.rows i).support (multipliers i)).getD 0
  residualBound := (736633 / 871694000000000000)

def bound : ℚ := (194357374345813717824307 / 189385545981000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : data.verifyTransportUpper certificate bound = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem payoff_pieces : ∀ h, (payout h).verifyPieces firstGrid.cell lastGrid.cell = true := by
  decide +kernel

theorem witness_gap :
    0 ≤ bound - (DufetelleMath.Examples.ArchivedSPXPrimal.September1030.Fixings03Memory.highLaw.price DufetelleMath.Examples.ArchivedSPXPrimal.September1030.Fixings03Memory.contract) ∧ bound - (DufetelleMath.Examples.ArchivedSPXPrimal.September1030.Fixings03Memory.highLaw.price DufetelleMath.Examples.ArchivedSPXPrimal.September1030.Fixings03Memory.contract) ≤ (1 / 100000 : ℚ) := by
  rw [DufetelleMath.Examples.ArchivedSPXPrimal.September1030.Fixings03Memory.high_price]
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
  | .inl ((), .inl false) => (-33719142817 / 25000000000)
  | .inl ((), .inl true) => (29649757801 / 100000000000)
  | .inl ((), .inr (.inl (⟨5, _⟩, true))) => (892688943089 / 1000000000000)
  | .inl ((), .inr (.inr (.inl ⟨0, _⟩))) => (-13828401897 / 100000000000)
  | .inl ((), .inr (.inr (.inl ⟨3, _⟩))) => (-377202462059 / 500000000000)
  | .inl ((), .inr (.inr (.inl ⟨4, _⟩))) => (892688943089 / 1000000000000)
  | .inl ((), .inr (.inr (.inl ⟨5, _⟩))) => (123604343 / 781250000)
  | .inl ((), .inr (.inr (.inr ⟨0, _⟩))) => (770671183 / 125000000000)
  | .inl ((), .inr (.inr (.inr ⟨1, _⟩))) => (-347211338609 / 125000000000)
  | .inl ((), .inr (.inr (.inr ⟨2, _⟩))) => (1948680815553 / 500000000000)
  | .inl ((), .inr (.inr (.inr ⟨3, _⟩))) => (-986366090979 / 1000000000000)
  | .inl ((), .inr (.inr (.inr ⟨4, _⟩))) => (689868512969 / 1000000000000)
  | .inl ((), .inr (.inr (.inr ⟨9, _⟩))) => (123604343 / 781250000)
  | .inl ((), .inr (.inr (.inr ⟨10, _⟩))) => (13828401897 / 100000000000)
  | .inr (.inl ((), .inl (0, false))) => (579953917611 / 500000000000)
  | .inr (.inl ((), .inl (0, true))) => (171609328153 / 1000000000000)
  | .inr (.inl ((), .inl (1, false))) => (171609328153 / 1000000000000)
  | .inr (.inl ((), .inl (1, true))) => (19561 / 125000)
  | .inr (.inl ((), .inl (2, false))) => (14793003573 / 250000000000)
  | .inr (.inl ((), .inl (2, true))) => (58683 / 1000000)
  | .inr (.inl ((), .inl (3, false))) => (58683 / 1000000)
  | .inr (.inl ((), .inl (3, true))) => (58683 / 1000000)
  | .inr (.inl ((), .inl (4, false))) => (58683 / 1000000)
  | .inr (.inl ((), .inl (4, true))) => (58683 / 1000000)
  | .inr (.inl ((), .inl (5, false))) => (5561222631 / 125000000000)
  | .inr (.inl ((), .inl (5, true))) => (58683 / 1000000)
  | .inr (.inl ((), .inl (6, false))) => (58683 / 1000000)
  | .inr (.inl ((), .inl (6, true))) => (9120322547 / 250000000000)
  | .inr (.inl ((), .inl (7, false))) => (9120322547 / 250000000000)
  | .inr (.inl ((), .inl (7, true))) => (7451886951 / 250000000000)
  | .inr (.inl ((), .inl (8, false))) => (7451886951 / 250000000000)
  | .inr (.inl ((), .inl (8, true))) => (1156690271 / 50000000000)
  | .inr (.inl ((), .inl (9, false))) => (1156690271 / 50000000000)
  | .inr (.inl ((), .inl (9, true))) => (16460063037 / 1000000000000)
  | .inr (.inl ((), .inl (10, false))) => (16460063037 / 1000000000000)
  | .inr (.inl ((), .inl (10, true))) => (9786320653 / 1000000000000)
  | .inr (.inl ((), .inl (11, false))) => (9786320653 / 1000000000000)
  | .inr (.inl ((), .inl (11, true))) => (311257827 / 100000000000)
  | .inr (.inl ((), .inl (12, false))) => (311257827 / 100000000000)
  | .inr (.inl ((), .inr (0, false))) => (-579953917611 / 500000000000)
  | .inr (.inl ((), .inr (0, true))) => (13828401897 / 100000000000)
  | .inr (.inl ((), .inr (1, false))) => (-1036733 / 1000000)
  | .inr (.inl ((), .inr (2, false))) => (-1036733 / 1000000)
  | .inr (.inl ((), .inr (3, false))) => (-1036733 / 1000000)
  | .inr (.inl ((), .inr (4, false))) => (-1036733 / 1000000)
  | .inr (.inl ((), .inr (5, false))) => (-594885667611 / 500000000000)
  | .inr (.inl ((), .inr (5, true))) => (13828401897 / 100000000000)
  | .inr (.inl ((), .inr (6, false))) => (-594885667611 / 500000000000)
  | .inr (.inl ((), .inr (6, true))) => (13828401897 / 100000000000)
  | .inr (.inl ((), .inr (7, false))) => (-33719142817 / 25000000000)
  | .inr (.inl ((), .inr (7, true))) => (29649757801 / 100000000000)
  | .inr (.inl ((), .inr (8, false))) => (-33719142817 / 25000000000)
  | .inr (.inl ((), .inr (8, true))) => (29649757801 / 100000000000)
  | .inr (.inl ((), .inr (9, false))) => (-33719142817 / 25000000000)
  | .inr (.inl ((), .inr (9, true))) => (29649757801 / 100000000000)
  | .inr (.inl ((), .inr (10, false))) => (-33719142817 / 25000000000)
  | .inr (.inl ((), .inr (10, true))) => (29649757801 / 100000000000)
  | .inr (.inl ((), .inr (11, false))) => (-33719142817 / 25000000000)
  | .inr (.inl ((), .inr (11, true))) => (29649757801 / 100000000000)
  | .inr (.inl ((), .inr (12, false))) => (-33719142817 / 25000000000)
  | .inr (.inl ((), .inr (12, true))) => (29649757801 / 100000000000)
  | _ => 0

def certificate : UpperCertificate Row ℚ where
  multiplier := multipliers
  rowCap i := ((data.linearProblem.rows i).support (multipliers i)).getD 0
  residualBound := (1 / 1000000000000)

def bound : ℚ := (-93744577756907038316827 / 94692772990500000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : data.verifyTransportUpper certificate bound = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem payoff_pieces : ∀ h, (payout h).verifyPieces firstGrid.cell lastGrid.cell = true := by
  decide +kernel

theorem witness_gap :
    0 ≤ bound - (-DufetelleMath.Examples.ArchivedSPXPrimal.September1030.Fixings03Memory.lowLaw.price DufetelleMath.Examples.ArchivedSPXPrimal.September1030.Fixings03Memory.contract) ∧ bound - (-DufetelleMath.Examples.ArchivedSPXPrimal.September1030.Fixings03Memory.lowLaw.price DufetelleMath.Examples.ArchivedSPXPrimal.September1030.Fixings03Memory.contract) ≤ (1 / 100000 : ℚ) := by
  rw [DufetelleMath.Examples.ArchivedSPXPrimal.September1030.Fixings03Memory.low_price]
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
  | .inl ((), .inl false) => (-2875467 / 20000000)
  | .inl ((), .inl true) => (1303569 / 10000000)
  | .inl ((), .inr (.inl (⟨1, _⟩, true))) => (14728899573 / 200000000000)
  | .inl ((), .inr (.inl (⟨4, _⟩, false))) => (201666421197 / 1000000000000)
  | .inl ((), .inr (.inl (⟨5, _⟩, true))) => (552136353091 / 1000000000000)
  | .inl ((), .inr (.inl (⟨6, _⟩, false))) => (316626835347 / 1000000000000)
  | .inl ((), .inr (.inl (⟨12, _⟩, false))) => (64234289771 / 500000000000)
  | .inl ((), .inr (.inr (.inl ⟨0, _⟩))) => (-40800279573 / 200000000000)
  | .inl ((), .inr (.inr (.inl ⟨1, _⟩))) => (14728899573 / 200000000000)
  | .inl ((), .inr (.inr (.inl ⟨3, _⟩))) => (-535841740591 / 1000000000000)
  | .inl ((), .inr (.inr (.inl ⟨4, _⟩))) => (434381594219 / 500000000000)
  | .inl ((), .inr (.inr (.inl ⟨5, _⟩))) => (-613053807257 / 500000000000)
  | .inl ((), .inr (.inr (.inr ⟨0, _⟩))) => (1303569 / 10000000)
  | .inl ((), .inr (.inr (.inr ⟨1, _⟩))) => (-125660540303 / 200000000000)
  | .inl ((), .inr (.inr (.inr ⟨2, _⟩))) => (176593548769 / 250000000000)
  | .inl ((), .inr (.inr (.inr ⟨3, _⟩))) => (-11732121 / 40000000)
  | .inl ((), .inr (.inr (.inr ⟨4, _⟩))) => (3910707 / 80000000)
  | .inl ((), .inr (.inr (.inr ⟨6, _⟩))) => (1023543066667 / 1000000000000)
  | .inl ((), .inr (.inr (.inr ⟨10, _⟩))) => (1303569 / 10000000)
  | .inr (.inl (false, .inl (0, false))) => (2050627 / 2000000)
  | .inr (.inl (false, .inl (0, true))) => (2050627 / 2000000)
  | .inr (.inl (false, .inl (1, false))) => (2050627 / 2000000)
  | .inr (.inl (false, .inl (1, true))) => (2050627 / 2000000)
  | .inr (.inl (false, .inl (2, false))) => (885212881 / 800000000)
  | .inr (.inl (false, .inl (2, true))) => (549163824653 / 500000000000)
  | .inr (.inl (false, .inl (3, false))) => (549163824653 / 500000000000)
  | .inr (.inl (false, .inl (3, true))) => (269464129861 / 250000000000)
  | .inr (.inl (false, .inl (4, false))) => (269464129861 / 250000000000)
  | .inr (.inl (false, .inl (4, true))) => (265369903889 / 250000000000)
  | .inr (.inl (false, .inl (5, false))) => (274759183889 / 250000000000)
  | .inr (.inl (false, .inl (5, true))) => (1094429033333 / 1000000000000)
  | .inr (.inl (false, .inl (6, false))) => (1094429033333 / 1000000000000)
  | .inr (.inl (false, .inl (6, true))) => (535695261111 / 500000000000)
  | .inr (.inl (false, .inl (7, false))) => (535695261111 / 500000000000)
  | .inr (.inl (false, .inl (7, true))) => (1048352011111 / 1000000000000)
  | .inr (.inl (false, .inl (8, false))) => (1048352011111 / 1000000000000)
  | .inr (.inl (false, .inl (8, true))) => (2050627 / 2000000)
  | .inr (.inl (false, .inl (9, false))) => (2050627 / 2000000)
  | .inr (.inl (false, .inl (9, true))) => (2050627 / 2000000)
  | .inr (.inl (false, .inl (10, false))) => (2050627 / 2000000)
  | .inr (.inl (false, .inl (10, true))) => (2050627 / 2000000)
  | .inr (.inl (false, .inl (11, false))) => (2050627 / 2000000)
  | .inr (.inl (false, .inl (11, true))) => (2050627 / 2000000)
  | .inr (.inl (false, .inl (12, false))) => (2050627 / 2000000)
  | .inr (.inl (false, .inl (12, true))) => (2050627 / 2000000)
  | .inr (.inl (false, .inl (13, false))) => (2050627 / 2000000)
  | .inr (.inl (false, .inr (0, false))) => (-2050627 / 2000000)
  | .inr (.inl (false, .inr (0, true))) => (1023543066667 / 1000000000000)
  | .inr (.inl (false, .inr (1, false))) => (-2050627 / 2000000)
  | .inr (.inl (false, .inr (1, true))) => (1023543066667 / 1000000000000)
  | .inr (.inl (false, .inr (2, false))) => (-2050627 / 2000000)
  | .inr (.inl (false, .inr (2, true))) => (1023543066667 / 1000000000000)
  | .inr (.inl (false, .inr (3, false))) => (-2050627 / 2000000)
  | .inr (.inl (false, .inr (3, true))) => (1023543066667 / 1000000000000)
  | .inr (.inl (false, .inr (4, false))) => (-17212238637 / 25000000000)
  | .inr (.inl (false, .inr (4, true))) => (691519745469 / 1000000000000)
  | .inr (.inl (false, .inr (5, false))) => (-29096299 / 32000000)
  | .inr (.inl (false, .inr (5, true))) => (909480779167 / 1000000000000)
  | .inr (.inl (false, .inr (6, false))) => (-29096299 / 32000000)
  | .inr (.inl (false, .inr (6, true))) => (909480779167 / 1000000000000)
  | .inr (.inl (false, .inr (12, true))) => (944160229 / 500000000000)
  | .inr (.inl (true, .inl (0, false))) => (2517027 / 20000000)
  | .inr (.inl (true, .inl (0, true))) => (-171097690909 / 200000000000)
  | .inr (.inl (true, .inl (1, false))) => (-171097690909 / 200000000000)
  | .inr (.inl (true, .inl (1, true))) => (-1737651 / 2000000)
  | .inr (.inl (true, .inl (2, false))) => (-760022481 / 800000000)
  | .inr (.inl (true, .inl (2, true))) => (-475365506471 / 500000000000)
  | .inr (.inl (true, .inl (3, false))) => (-475365506471 / 500000000000)
  | .inr (.inl (true, .inl (3, true))) => (-1933261 / 2000000)
  | .inr (.inl (true, .inl (4, false))) => (-1933261 / 2000000)
  | .inr (.inl (true, .inl (4, true))) => (-1933261 / 2000000)
  | .inr (.inl (true, .inl (5, false))) => (-50209381 / 50000000)
  | .inr (.inl (true, .inl (5, true))) => (-20095489 / 20000000)
  | .inr (.inl (true, .inl (6, false))) => (-160587863 / 160000000)
  | .inr (.inl (true, .inl (6, true))) => (-5038543 / 5000000)
  | .inr (.inl (true, .inl (7, false))) => (-5038543 / 5000000)
  | .inr (.inl (true, .inl (7, true))) => (-4042571 / 4000000)
  | .inr (.inl (true, .inl (8, false))) => (-4042571 / 4000000)
  | .inr (.inl (true, .inl (8, true))) => (-10135769 / 10000000)
  | .inr (.inl (true, .inl (9, false))) => (-10135769 / 10000000)
  | .inr (.inl (true, .inl (9, true))) => (-20330221 / 20000000)
  | .inr (.inl (true, .inl (10, false))) => (-20330221 / 20000000)
  | .inr (.inl (true, .inl (10, true))) => (-2548613 / 2500000)
  | .inr (.inl (true, .inl (11, false))) => (-2548613 / 2500000)
  | .inr (.inl (true, .inl (11, true))) => (-20447587 / 20000000)
  | .inr (.inl (true, .inl (12, false))) => (-20447587 / 20000000)
  | .inr (.inl (true, .inl (12, true))) => (-2050627 / 2000000)
  | .inr (.inl (true, .inl (13, false))) => (-2050627 / 2000000)
  | .inr (.inl (true, .inr (0, false))) => (-2517027 / 20000000)
  | .inr (.inl (true, .inr (0, true))) => (1303569 / 10000000)
  | .inr (.inl (true, .inr (1, false))) => (-22839 / 2000000)
  | .inr (.inl (true, .inr (2, false))) => (-22839 / 2000000)
  | .inr (.inl (true, .inr (3, false))) => (-22839 / 2000000)
  | .inr (.inl (true, .inr (4, false))) => (-3114297 / 20000000)
  | .inr (.inl (true, .inr (4, true))) => (1303569 / 10000000)
  | .inr (.inl (true, .inr (5, false))) => (-3114297 / 20000000)
  | .inr (.inl (true, .inr (5, true))) => (1303569 / 10000000)
  | .inr (.inl (true, .inr (6, false))) => (-3114297 / 20000000)
  | .inr (.inl (true, .inr (6, true))) => (1303569 / 10000000)
  | .inr (.inl (true, .inr (7, false))) => (-2875467 / 20000000)
  | .inr (.inl (true, .inr (7, true))) => (1303569 / 10000000)
  | .inr (.inl (true, .inr (8, false))) => (-2875467 / 20000000)
  | .inr (.inl (true, .inr (8, true))) => (1303569 / 10000000)
  | .inr (.inl (true, .inr (9, false))) => (-2875467 / 20000000)
  | .inr (.inl (true, .inr (9, true))) => (1303569 / 10000000)
  | .inr (.inl (true, .inr (10, false))) => (-2875467 / 20000000)
  | .inr (.inl (true, .inr (10, true))) => (1303569 / 10000000)
  | .inr (.inl (true, .inr (11, false))) => (-2875467 / 20000000)
  | .inr (.inl (true, .inr (11, true))) => (1303569 / 10000000)
  | _ => 0

def certificate : UpperCertificate Row ℚ where
  multiplier := multipliers
  rowCap i := ((data.linearProblem.rows i).support (multipliers i)).getD 0
  residualBound := (4995323 / 4358470000000000000)

def bound : ℚ := (13359722115605057070983 / 473463864952500000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : data.verifyTransportUpper certificate bound = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem payoff_pieces : ∀ h, (payout h).verifyPieces firstGrid.cell lastGrid.cell = true := by
  decide +kernel

theorem witness_gap :
    0 ≤ bound - (DufetelleMath.Examples.ArchivedSPXPrimal.September1030.Fixings03Memory.pairLeft.price DufetelleMath.Examples.ArchivedSPXPrimal.September1030.Fixings03Memory.contract - DufetelleMath.Examples.ArchivedSPXPrimal.September1030.Fixings03Memory.pairRight.price DufetelleMath.Examples.ArchivedSPXPrimal.September1030.Fixings03Memory.contract) ∧ bound - (DufetelleMath.Examples.ArchivedSPXPrimal.September1030.Fixings03Memory.pairLeft.price DufetelleMath.Examples.ArchivedSPXPrimal.September1030.Fixings03Memory.contract - DufetelleMath.Examples.ArchivedSPXPrimal.September1030.Fixings03Memory.pairRight.price DufetelleMath.Examples.ArchivedSPXPrimal.September1030.Fixings03Memory.contract) ≤ (1 / 100000 : ℚ) := by
  rw [DufetelleMath.Examples.ArchivedSPXPrimal.September1030.Fixings03Memory.price_gap]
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
    (257699 / 290192),
    (99115 / 108822),
    (812743 / 870576),
    (19823 / 20728),
    (852389 / 870576),
    (218053 / 217644),
    (297345 / 290192),
    (455929 / 435288),
    (931681 / 870576),
    (19823 / 18137),
    (138761 / 124368)]
  zero := by decide +kernel
  increasing := by unfold StrictMono; decide +kernel

def lastGrid : RationalCutGrid 12 where
  cut := ![
    0,
    (128297 / 144934),
    (325677 / 362335),
    (197380 / 217401),
    (404629 / 434802),
    (69083 / 72467),
    (424367 / 434802),
    (217118 / 217401),
    (148035 / 144934),
    (226987 / 217401),
    (463843 / 434802),
    (78952 / 72467),
    (483581 / 434802)]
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
  | .inl ((), .inl false) => (257699 / 250000)
  | .inl ((), .inr (.inl (⟨6, _⟩, true))) => (168415666439 / 500000000000)
  | .inl ((), .inr (.inr (.inl ⟨5, _⟩))) => (-1740055969241 / 1000000000000)
  | .inl ((), .inr (.inr (.inl ⟨6, _⟩))) => (168415666439 / 500000000000)
  | .inl ((), .inr (.inr (.inr ⟨0, _⟩))) => (652203 / 50000)
  | .inl ((), .inr (.inr (.inr ⟨1, _⟩))) => (-19645144909091 / 1000000000000)
  | .inl ((), .inr (.inr (.inr ⟨2, _⟩))) => (1122579709091 / 200000000000)
  | .inl ((), .inr (.inr (.inr ⟨6, _⟩))) => (350806159091 / 250000000000)
  | .inr (.inl ((), .inl (0, false))) => (73479190909 / 200000000000)
  | .inr (.inl ((), .inl (2, false))) => (34397950909 / 200000000000)
  | .inr (.inl ((), .inl (2, true))) => (159249772727 / 1000000000000)
  | .inr (.inl ((), .inl (3, false))) => (159249772727 / 1000000000000)
  | .inr (.inl ((), .inl (3, true))) => (63699909091 / 500000000000)
  | .inr (.inl ((), .inl (4, false))) => (63699909091 / 500000000000)
  | .inr (.inl ((), .inl (4, true))) => (23887465909 / 250000000000)
  | .inr (.inl ((), .inl (5, false))) => (23887465909 / 250000000000)
  | .inr (.inl ((), .inl (5, true))) => (63699909091 / 1000000000000)
  | .inr (.inl ((), .inl (6, false))) => (63699909091 / 1000000000000)
  | .inr (.inl ((), .inl (6, true))) => (6369990909 / 200000000000)
  | .inr (.inl ((), .inl (7, false))) => (6369990909 / 200000000000)
  | .inr (.inl ((), .inr (0, false))) => (-73479190909 / 200000000000)
  | .inr (.inl ((), .inr (0, true))) => (350806159091 / 250000000000)
  | .inr (.inl ((), .inr (1, false))) => (-73479190909 / 200000000000)
  | .inr (.inl ((), .inr (1, true))) => (350806159091 / 250000000000)
  | .inr (.inl ((), .inr (2, false))) => (-73479190909 / 200000000000)
  | .inr (.inl ((), .inr (2, true))) => (350806159091 / 250000000000)
  | .inr (.inl ((), .inr (3, false))) => (-73479190909 / 200000000000)
  | .inr (.inl ((), .inr (3, true))) => (350806159091 / 250000000000)
  | .inr (.inl ((), .inr (4, false))) => (-73479190909 / 200000000000)
  | .inr (.inl ((), .inr (4, true))) => (350806159091 / 250000000000)
  | .inr (.inl ((), .inr (5, false))) => (-73479190909 / 200000000000)
  | .inr (.inl ((), .inr (5, true))) => (350806159091 / 250000000000)
  | .inr (.inl ((), .inr (6, false))) => (257699 / 250000)
  | .inr (.inl ((), .inr (7, false))) => (257699 / 250000)
  | .inr (.inl ((), .inr (8, false))) => (257699 / 250000)
  | .inr (.inl ((), .inr (9, false))) => (257699 / 250000)
  | .inr (.inl ((), .inr (10, false))) => (257699 / 250000)
  | .inr (.inl ((), .inr (11, false))) => (257699 / 250000)
  | _ => 0

def certificate : UpperCertificate Row ℚ where
  multiplier := multipliers
  rowCap i := ((data.linearProblem.rows i).support (multipliers i)).getD 0
  residualBound := (1 / 1000000000000)

def bound : ℚ := (5469362147098814003141 / 5257335916000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : data.verifyTransportUpper certificate bound = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem payoff_pieces : ∀ h, (payout h).verifyPieces firstGrid.cell lastGrid.cell = true := by
  decide +kernel

theorem witness_gap :
    0 ≤ bound - (DufetelleMath.Examples.ArchivedSPXPrimal.September1030.Fixings12Autocall.highLaw.price DufetelleMath.Examples.ArchivedSPXPrimal.September1030.Fixings12Autocall.contract) ∧ bound - (DufetelleMath.Examples.ArchivedSPXPrimal.September1030.Fixings12Autocall.highLaw.price DufetelleMath.Examples.ArchivedSPXPrimal.September1030.Fixings12Autocall.contract) ≤ (1 / 100000 : ℚ) := by
  rw [DufetelleMath.Examples.ArchivedSPXPrimal.September1030.Fixings12Autocall.high_price]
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
  | .inl ((), .inl false) => (-257699 / 250000)
  | .inl ((), .inr (.inl (⟨5, _⟩, false))) => (384892703627 / 250000000000)
  | .inl ((), .inr (.inr (.inl ⟨4, _⟩))) => (384892703627 / 250000000000)
  | .inl ((), .inr (.inr (.inl ⟨5, _⟩))) => (-384892703627 / 250000000000)
  | .inl ((), .inr (.inr (.inr ⟨1, _⟩))) => (-6442975090909 / 1000000000000)
  | .inl ((), .inr (.inr (.inr ⟨2, _⟩))) => (1486232290909 / 200000000000)
  | .inr (.inl ((), .inl (0, false))) => (266463 / 250000)
  | .inr (.inl ((), .inl (0, true))) => (191099727273 / 1000000000000)
  | .inr (.inl ((), .inl (1, false))) => (191099727273 / 1000000000000)
  | .inr (.inl ((), .inl (1, true))) => (88821 / 500000)
  | .inr (.inl ((), .inr (0, false))) => (-266463 / 250000)
  | .inr (.inl ((), .inr (1, false))) => (-266463 / 250000)
  | .inr (.inl ((), .inr (2, false))) => (-266463 / 250000)
  | .inr (.inl ((), .inr (3, false))) => (-266463 / 250000)
  | .inr (.inl ((), .inr (4, false))) => (-266463 / 250000)
  | .inr (.inl ((), .inr (5, false))) => (-266463 / 250000)
  | .inr (.inl ((), .inr (6, false))) => (-257699 / 250000)
  | .inr (.inl ((), .inr (7, false))) => (-257699 / 250000)
  | .inr (.inl ((), .inr (8, false))) => (-257699 / 250000)
  | .inr (.inl ((), .inr (9, false))) => (-257699 / 250000)
  | .inr (.inl ((), .inr (10, false))) => (-257699 / 250000)
  | .inr (.inl ((), .inr (11, false))) => (-257699 / 250000)
  | _ => 0

def certificate : UpperCertificate Row ℚ where
  multiplier := multipliers
  rowCap i := ((data.linearProblem.rows i).support (multipliers i)).getD 0
  residualBound := (9869 / 28986800000000000)

def bound : ℚ := (-99985788082669702817 / 98575048425000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : data.verifyTransportUpper certificate bound = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem payoff_pieces : ∀ h, (payout h).verifyPieces firstGrid.cell lastGrid.cell = true := by
  decide +kernel

theorem witness_gap :
    0 ≤ bound - (-DufetelleMath.Examples.ArchivedSPXPrimal.September1030.Fixings12Autocall.lowLaw.price DufetelleMath.Examples.ArchivedSPXPrimal.September1030.Fixings12Autocall.contract) ∧ bound - (-DufetelleMath.Examples.ArchivedSPXPrimal.September1030.Fixings12Autocall.lowLaw.price DufetelleMath.Examples.ArchivedSPXPrimal.September1030.Fixings12Autocall.contract) ≤ (1 / 100000 : ℚ) := by
  rw [DufetelleMath.Examples.ArchivedSPXPrimal.September1030.Fixings12Autocall.low_price]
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
  | .inl ((), .inr (.inr (.inl ⟨5, _⟩))) => (-861914845423 / 500000000000)
  | .inl ((), .inr (.inr (.inr ⟨5, _⟩))) => (1482244330569 / 1000000000000)
  | .inl ((), .inr (.inr (.inr ⟨6, _⟩))) => (241585360277 / 1000000000000)
  | .inr (.inl (false, .inl (0, false))) => (1692013138493 / 1000000000000)
  | .inr (.inl (false, .inl (0, true))) => (260203610373 / 250000000000)
  | .inr (.inl (false, .inl (1, false))) => (260203610373 / 250000000000)
  | .inr (.inl (false, .inl (1, true))) => (257699 / 250000)
  | .inr (.inl (false, .inl (2, false))) => (604219 / 500000)
  | .inr (.inl (false, .inl (2, true))) => (1192787220823 / 1000000000000)
  | .inr (.inl (false, .inl (3, false))) => (1192787220823 / 1000000000000)
  | .inr (.inl (false, .inl (3, true))) => (576830136441 / 500000000000)
  | .inr (.inl (false, .inl (4, false))) => (576830136441 / 500000000000)
  | .inr (.inl (false, .inl (4, true))) => (55726666247 / 50000000000)
  | .inr (.inl (false, .inl (5, false))) => (55726666247 / 50000000000)
  | .inr (.inl (false, .inl (5, true))) => (537703188499 / 500000000000)
  | .inr (.inl (false, .inl (6, false))) => (537703188499 / 500000000000)
  | .inr (.inl (false, .inl (6, true))) => (16191866079 / 15625000000)
  | .inr (.inl (false, .inl (7, false))) => (16191866079 / 15625000000)
  | .inr (.inl (false, .inl (7, true))) => (257699 / 250000)
  | .inr (.inl (false, .inl (8, false))) => (257699 / 250000)
  | .inr (.inl (false, .inl (8, true))) => (257699 / 250000)
  | .inr (.inl (false, .inl (9, false))) => (257699 / 250000)
  | .inr (.inl (false, .inl (9, true))) => (257699 / 250000)
  | .inr (.inl (false, .inl (10, false))) => (257699 / 250000)
  | .inr (.inl (false, .inl (10, true))) => (257699 / 250000)
  | .inr (.inl (false, .inl (11, false))) => (257699 / 250000)
  | .inr (.inl (false, .inl (11, true))) => (257699 / 250000)
  | .inr (.inl (false, .inl (12, false))) => (257699 / 250000)
  | .inr (.inl (false, .inr (0, false))) => (-1692013138493 / 1000000000000)
  | .inr (.inl (false, .inr (0, true))) => (861914845423 / 500000000000)
  | .inr (.inl (false, .inr (1, false))) => (-1692013138493 / 1000000000000)
  | .inr (.inl (false, .inr (1, true))) => (861914845423 / 500000000000)
  | .inr (.inl (false, .inr (2, false))) => (-1692013138493 / 1000000000000)
  | .inr (.inl (false, .inr (2, true))) => (861914845423 / 500000000000)
  | .inr (.inl (false, .inr (3, false))) => (-1692013138493 / 1000000000000)
  | .inr (.inl (false, .inr (3, true))) => (861914845423 / 500000000000)
  | .inr (.inl (false, .inr (4, false))) => (-1692013138493 / 1000000000000)
  | .inr (.inl (false, .inr (4, true))) => (861914845423 / 500000000000)
  | .inr (.inl (false, .inr (5, false))) => (-1692013138493 / 1000000000000)
  | .inr (.inl (false, .inr (5, true))) => (861914845423 / 500000000000)
  | .inr (.inl (true, .inl (0, false))) => (2191 / 62500)
  | .inr (.inl (true, .inl (0, true))) => (-839696272727 / 1000000000000)
  | .inr (.inl (true, .inl (1, false))) => (-839696272727 / 1000000000000)
  | .inr (.inl (true, .inl (1, true))) => (-426577 / 500000)
  | .inr (.inl (true, .inl (2, false))) => (-257699 / 250000)
  | .inr (.inl (true, .inl (2, true))) => (-257699 / 250000)
  | .inr (.inl (true, .inl (3, false))) => (-257699 / 250000)
  | .inr (.inl (true, .inl (3, true))) => (-257699 / 250000)
  | .inr (.inl (true, .inl (4, false))) => (-257699 / 250000)
  | .inr (.inl (true, .inl (4, true))) => (-257699 / 250000)
  | .inr (.inl (true, .inl (5, false))) => (-257699 / 250000)
  | .inr (.inl (true, .inl (5, true))) => (-257699 / 250000)
  | .inr (.inl (true, .inl (6, false))) => (-257699 / 250000)
  | .inr (.inl (true, .inl (6, true))) => (-257699 / 250000)
  | .inr (.inl (true, .inl (7, false))) => (-257699 / 250000)
  | .inr (.inl (true, .inl (7, true))) => (-257699 / 250000)
  | .inr (.inl (true, .inl (8, false))) => (-257699 / 250000)
  | .inr (.inl (true, .inl (8, true))) => (-257699 / 250000)
  | .inr (.inl (true, .inl (9, false))) => (-257699 / 250000)
  | .inr (.inl (true, .inl (9, true))) => (-257699 / 250000)
  | .inr (.inl (true, .inl (10, false))) => (-257699 / 250000)
  | .inr (.inl (true, .inl (10, true))) => (-257699 / 250000)
  | .inr (.inl (true, .inl (11, false))) => (-257699 / 250000)
  | .inr (.inl (true, .inl (11, true))) => (-257699 / 250000)
  | .inr (.inl (true, .inl (12, false))) => (-257699 / 250000)
  | .inr (.inl (true, .inr (0, false))) => (-2191 / 62500)
  | .inr (.inl (true, .inr (1, false))) => (-2191 / 62500)
  | .inr (.inl (true, .inr (2, false))) => (-2191 / 62500)
  | .inr (.inl (true, .inr (3, false))) => (-2191 / 62500)
  | .inr (.inl (true, .inr (4, false))) => (-2191 / 62500)
  | .inr (.inl (true, .inr (5, false))) => (-2191 / 62500)
  | _ => 0

def certificate : UpperCertificate Row ℚ where
  multiplier := multipliers
  rowCap i := ((data.linearProblem.rows i).support (multipliers i)).getD 0
  residualBound := (211409 / 217401000000000000)

def bound : ℚ := (10904583046361340109 / 1126571982000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : data.verifyTransportUpper certificate bound = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem payoff_pieces : ∀ h, (payout h).verifyPieces firstGrid.cell lastGrid.cell = true := by
  decide +kernel

theorem witness_gap :
    0 ≤ bound - (DufetelleMath.Examples.ArchivedSPXPrimal.September1030.Fixings12Autocall.pairLeft.price DufetelleMath.Examples.ArchivedSPXPrimal.September1030.Fixings12Autocall.contract - DufetelleMath.Examples.ArchivedSPXPrimal.September1030.Fixings12Autocall.pairRight.price DufetelleMath.Examples.ArchivedSPXPrimal.September1030.Fixings12Autocall.contract) ∧ bound - (DufetelleMath.Examples.ArchivedSPXPrimal.September1030.Fixings12Autocall.pairLeft.price DufetelleMath.Examples.ArchivedSPXPrimal.September1030.Fixings12Autocall.contract - DufetelleMath.Examples.ArchivedSPXPrimal.September1030.Fixings12Autocall.pairRight.price DufetelleMath.Examples.ArchivedSPXPrimal.September1030.Fixings12Autocall.contract) ≤ (1 / 100000 : ℚ) := by
  rw [DufetelleMath.Examples.ArchivedSPXPrimal.September1030.Fixings12Autocall.price_gap]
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
    (257699 / 290192),
    (99115 / 108822),
    (812743 / 870576),
    (4143007 / 4352880),
    (19823 / 20728),
    (852389 / 870576),
    (218053 / 217644),
    (297345 / 290192),
    (455929 / 435288),
    (931681 / 870576),
    (19823 / 18137),
    (138761 / 124368)]
  zero := by decide +kernel
  increasing := by unfold StrictMono; decide +kernel

def lastGrid : RationalCutGrid 13 where
  cut := ![
    0,
    (128297 / 144934),
    (325677 / 362335),
    (197380 / 217401),
    (404629 / 434802),
    (2062621 / 2174010),
    (69083 / 72467),
    (424367 / 434802),
    (217118 / 217401),
    (148035 / 144934),
    (226987 / 217401),
    (463843 / 434802),
    (78952 / 72467),
    (483581 / 434802)]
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
  | .inl ((), .inl false) => (2041769 / 2000000)
  | .inl ((), .inr (.inl (⟨4, _⟩, false))) => (561485726639 / 1000000000000)
  | .inl ((), .inr (.inl (⟨5, _⟩, true))) => (7018571583 / 62500000000)
  | .inl ((), .inr (.inl (⟨7, _⟩, true))) => (33696086993 / 125000000000)
  | .inl ((), .inr (.inr (.inl ⟨3, _⟩))) => (-336891435983 / 500000000000)
  | .inl ((), .inr (.inr (.inl ⟨4, _⟩))) => (7018571583 / 62500000000)
  | .inl ((), .inr (.inr (.inl ⟨5, _⟩))) => (-313577439911 / 250000000000)
  | .inl ((), .inr (.inr (.inl ⟨6, _⟩))) => (33696086993 / 125000000000)
  | .inl ((), .inr (.inr (.inr ⟨0, _⟩))) => (72467 / 10000)
  | .inl ((), .inr (.inr (.inr ⟨1, _⟩))) => (-10742760891797 / 1000000000000)
  | .inl ((), .inr (.inr (.inr ⟨2, _⟩))) => (4786289506543 / 1000000000000)
  | .inl ((), .inr (.inr (.inr ⟨3, _⟩))) => (-2129452503487 / 1000000000000)
  | .inl ((), .inr (.inr (.inr ⟨4, _⟩))) => (12891351617 / 31250000000)
  | .inl ((), .inr (.inr (.inr ⟨6, _⟩))) => (9847410637 / 10000000000)
  | .inr (.inl ((), .inl (0, false))) => (246991432737 / 500000000000)
  | .inr (.inl ((), .inl (1, true))) => (11386282951 / 125000000000)
  | .inr (.inl ((), .inl (2, false))) => (11386282951 / 125000000000)
  | .inr (.inl ((), .inl (2, true))) => (151817106013 / 1000000000000)
  | .inr (.inl ((), .inl (3, false))) => (82149725563 / 1000000000000)
  | .inr (.inl ((), .inl (3, true))) => (1195967609 / 20000000000)
  | .inr (.inl ((), .inl (4, false))) => (1195967609 / 20000000000)
  | .inr (.inl ((), .inl (4, true))) => (4568347719 / 62500000000)
  | .inr (.inl ((), .inl (5, false))) => (4568347719 / 62500000000)
  | .inr (.inl ((), .inl (5, true))) => (19104339817 / 250000000000)
  | .inr (.inl ((), .inl (6, false))) => (19104339817 / 250000000000)
  | .inr (.inl ((), .inl (6, true))) => (1788107609 / 40000000000)
  | .inr (.inl ((), .inl (7, false))) => (1788107609 / 40000000000)
  | .inr (.inl ((), .inl (7, true))) => (22351345113 / 1000000000000)
  | .inr (.inl ((), .inl (8, false))) => (22351345113 / 1000000000000)
  | .inr (.inl ((), .inr (0, false))) => (-246991432737 / 500000000000)
  | .inr (.inl ((), .inr (0, true))) => (773113395169 / 500000000000)
  | .inr (.inl ((), .inr (1, false))) => (-246991432737 / 500000000000)
  | .inr (.inl ((), .inr (1, true))) => (773113395169 / 500000000000)
  | .inr (.inl ((), .inr (2, false))) => (-246991432737 / 500000000000)
  | .inr (.inl ((), .inr (2, true))) => (773113395169 / 500000000000)
  | .inr (.inl ((), .inr (3, false))) => (-246991432737 / 500000000000)
  | .inr (.inl ((), .inr (3, true))) => (773113395169 / 500000000000)
  | .inr (.inl ((), .inr (4, false))) => (40430969933 / 1000000000000)
  | .inr (.inl ((), .inr (4, true))) => (9847410637 / 10000000000)
  | .inr (.inl ((), .inr (5, false))) => (40430969933 / 1000000000000)
  | .inr (.inl ((), .inr (5, true))) => (9847410637 / 10000000000)
  | .inr (.inl ((), .inr (6, false))) => (40430969933 / 1000000000000)
  | .inr (.inl ((), .inr (6, true))) => (9847410637 / 10000000000)
  | .inr (.inl ((), .inr (7, false))) => (2041769 / 2000000)
  | .inr (.inl ((), .inr (8, false))) => (2041769 / 2000000)
  | .inr (.inl ((), .inr (9, false))) => (2041769 / 2000000)
  | .inr (.inl ((), .inr (10, false))) => (2041769 / 2000000)
  | .inr (.inl ((), .inr (11, false))) => (2041769 / 2000000)
  | .inr (.inl ((), .inr (12, false))) => (2041769 / 2000000)
  | _ => 0

def certificate : UpperCertificate Row ℚ where
  multiplier := multipliers
  rowCap i := ((data.linearProblem.rows i).support (multipliers i)).getD 0
  residualBound := (1 / 1000000000000)

def bound : ℚ := (4029395815067744576747 / 3943001937000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : data.verifyTransportUpper certificate bound = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem payoff_pieces : ∀ h, (payout h).verifyPieces firstGrid.cell lastGrid.cell = true := by
  decide +kernel

theorem witness_gap :
    0 ≤ bound - (DufetelleMath.Examples.ArchivedSPXPrimal.September1030.Fixings12Memory.highLaw.price DufetelleMath.Examples.ArchivedSPXPrimal.September1030.Fixings12Memory.contract) ∧ bound - (DufetelleMath.Examples.ArchivedSPXPrimal.September1030.Fixings12Memory.highLaw.price DufetelleMath.Examples.ArchivedSPXPrimal.September1030.Fixings12Memory.contract) ≤ (1 / 100000 : ℚ) := by
  rw [DufetelleMath.Examples.ArchivedSPXPrimal.September1030.Fixings12Memory.high_price]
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
  | .inl ((), .inl false) => (-46711342647 / 40000000000)
  | .inl ((), .inl true) => (26416260263 / 200000000000)
  | .inl ((), .inr (.inl (⟨5, _⟩, true))) => (181924019211 / 200000000000)
  | .inl ((), .inr (.inl (⟨6, _⟩, false))) => (174002387 / 156250000)
  | .inl ((), .inr (.inr (.inl ⟨0, _⟩))) => (-26416260263 / 200000000000)
  | .inl ((), .inr (.inr (.inl ⟨3, _⟩))) => (-38876939737 / 50000000000)
  | .inl ((), .inr (.inr (.inl ⟨4, _⟩))) => (404647074571 / 200000000000)
  | .inl ((), .inr (.inr (.inl ⟨5, _⟩))) => (-174002387 / 156250000)
  | .inl ((), .inr (.inr (.inr ⟨0, _⟩))) => (523681397 / 5000000000)
  | .inl ((), .inr (.inr (.inr ⟨1, _⟩))) => (-731569015057 / 250000000000)
  | .inl ((), .inr (.inr (.inr ⟨2, _⟩))) => (3941807445779 / 1000000000000)
  | .inl ((), .inr (.inr (.inr ⟨3, _⟩))) => (-1816324192111 / 1000000000000)
  | .inl ((), .inr (.inr (.inr ⟨4, _⟩))) => (421060722699 / 250000000000)
  | .inl ((), .inr (.inr (.inr ⟨10, _⟩))) => (26416260263 / 200000000000)
  | .inr (.inl ((), .inl (0, false))) => (46536242647 / 40000000000)
  | .inr (.inl ((), .inl (0, true))) => (171734128533 / 1000000000000)
  | .inr (.inl ((), .inl (1, false))) => (171734128533 / 1000000000000)
  | .inr (.inl ((), .inl (1, true))) => (9869 / 62500)
  | .inr (.inl ((), .inl (2, false))) => (29607 / 500000)
  | .inr (.inl ((), .inl (2, true))) => (29607 / 500000)
  | .inr (.inl ((), .inl (3, false))) => (29607 / 500000)
  | .inr (.inl ((), .inl (3, true))) => (29607 / 500000)
  | .inr (.inl ((), .inl (4, false))) => (29607 / 500000)
  | .inr (.inl ((), .inl (4, true))) => (29607 / 500000)
  | .inr (.inl ((), .inl (5, false))) => (21585168907 / 1000000000000)
  | .inr (.inl ((), .inl (5, true))) => (10492790441 / 500000000000)
  | .inr (.inl ((), .inl (6, false))) => (10492790441 / 500000000000)
  | .inr (.inl ((), .inl (6, true))) => (4496910189 / 250000000000)
  | .inr (.inl ((), .inl (7, false))) => (4496910189 / 250000000000)
  | .inr (.inl ((), .inl (7, true))) => (1498970063 / 100000000000)
  | .inr (.inl ((), .inl (8, false))) => (1498970063 / 100000000000)
  | .inr (.inl ((), .inl (8, true))) => (1498970063 / 125000000000)
  | .inr (.inl ((), .inl (9, false))) => (1498970063 / 125000000000)
  | .inr (.inl ((), .inl (9, true))) => (4496910189 / 500000000000)
  | .inr (.inl ((), .inl (10, false))) => (4496910189 / 500000000000)
  | .inr (.inl ((), .inl (10, true))) => (1498970063 / 250000000000)
  | .inr (.inl ((), .inl (11, false))) => (1498970063 / 250000000000)
  | .inr (.inl ((), .inl (11, true))) => (1498970063 / 500000000000)
  | .inr (.inl ((), .inl (12, false))) => (1498970063 / 500000000000)
  | .inr (.inl ((), .inr (0, false))) => (-46536242647 / 40000000000)
  | .inr (.inl ((), .inr (0, true))) => (26416260263 / 200000000000)
  | .inr (.inl ((), .inr (1, false))) => (-523057 / 500000)
  | .inr (.inl ((), .inr (2, false))) => (-523057 / 500000)
  | .inr (.inl ((), .inr (3, false))) => (-523057 / 500000)
  | .inr (.inl ((), .inr (4, false))) => (-523057 / 500000)
  | .inr (.inl ((), .inr (5, false))) => (-47725622647 / 40000000000)
  | .inr (.inl ((), .inr (5, true))) => (26416260263 / 200000000000)
  | .inr (.inl ((), .inr (6, false))) => (-47725622647 / 40000000000)
  | .inr (.inl ((), .inr (6, true))) => (26416260263 / 200000000000)
  | .inr (.inl ((), .inr (7, false))) => (-46711342647 / 40000000000)
  | .inr (.inl ((), .inr (7, true))) => (26416260263 / 200000000000)
  | .inr (.inl ((), .inr (8, false))) => (-46711342647 / 40000000000)
  | .inr (.inl ((), .inr (8, true))) => (26416260263 / 200000000000)
  | .inr (.inl ((), .inr (9, false))) => (-46711342647 / 40000000000)
  | .inr (.inl ((), .inr (9, true))) => (26416260263 / 200000000000)
  | .inr (.inl ((), .inr (10, false))) => (-46711342647 / 40000000000)
  | .inr (.inl ((), .inr (10, true))) => (26416260263 / 200000000000)
  | .inr (.inl ((), .inr (11, false))) => (-46711342647 / 40000000000)
  | .inr (.inl ((), .inr (11, true))) => (26416260263 / 200000000000)
  | .inr (.inl ((), .inr (12, false))) => (-46711342647 / 40000000000)
  | .inr (.inl ((), .inr (12, true))) => (26416260263 / 200000000000)
  | _ => 0

def certificate : UpperCertificate Row ℚ where
  multiplier := multipliers
  rowCap i := ((data.linearProblem.rows i).support (multipliers i)).getD 0
  residualBound := (1 / 136027500000000)

def bound : ℚ := (-261992959231444481687 / 262866795800000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : data.verifyTransportUpper certificate bound = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem payoff_pieces : ∀ h, (payout h).verifyPieces firstGrid.cell lastGrid.cell = true := by
  decide +kernel

theorem witness_gap :
    0 ≤ bound - (-DufetelleMath.Examples.ArchivedSPXPrimal.September1030.Fixings12Memory.lowLaw.price DufetelleMath.Examples.ArchivedSPXPrimal.September1030.Fixings12Memory.contract) ∧ bound - (-DufetelleMath.Examples.ArchivedSPXPrimal.September1030.Fixings12Memory.lowLaw.price DufetelleMath.Examples.ArchivedSPXPrimal.September1030.Fixings12Memory.contract) ≤ (1 / 100000 : ℚ) := by
  rw [DufetelleMath.Examples.ArchivedSPXPrimal.September1030.Fixings12Memory.low_price]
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
  | .inl ((), .inl false) => (-95766452611 / 1000000000000)
  | .inl ((), .inl true) => (86106453993 / 1000000000000)
  | .inl ((), .inr (.inl (⟨4, _⟩, false))) => (484259822049 / 1000000000000)
  | .inl ((), .inr (.inl (⟨5, _⟩, true))) => (9685196441 / 100000000000)
  | .inl ((), .inr (.inl (⟨12, _⟩, false))) => (84700160269 / 1000000000000)
  | .inl ((), .inr (.inr (.inl ⟨0, _⟩))) => (-74501429467 / 1000000000000)
  | .inl ((), .inr (.inr (.inl ⟨3, _⟩))) => (-581111786459 / 1000000000000)
  | .inl ((), .inr (.inr (.inl ⟨4, _⟩))) => (9685196441 / 100000000000)
  | .inl ((), .inr (.inr (.inl ⟨5, _⟩))) => (-11043447609 / 10000000000)
  | .inl ((), .inr (.inr (.inr ⟨0, _⟩))) => (32623466513 / 500000000000)
  | .inl ((), .inr (.inr (.inr ⟨1, _⟩))) => (172927944357 / 1000000000000)
  | .inl ((), .inr (.inr (.inr ⟨2, _⟩))) => (203346414063 / 500000000000)
  | .inl ((), .inr (.inr (.inr ⟨3, _⟩))) => (-393883638021 / 500000000000)
  | .inl ((), .inr (.inr (.inr ⟨4, _⟩))) => (701660822049 / 1000000000000)
  | .inl ((), .inr (.inr (.inr ⟨5, _⟩))) => (474788422989 / 500000000000)
  | .inl ((), .inr (.inr (.inr ⟨6, _⟩))) => (77383957461 / 500000000000)
  | .inl ((), .inr (.inr (.inr ⟨10, _⟩))) => (86106453993 / 1000000000000)
  | .inr (.inl (false, .inl (0, false))) => (818934186771 / 500000000000)
  | .inr (.inl (false, .inl (0, true))) => (206029998261 / 200000000000)
  | .inr (.inl (false, .inl (1, false))) => (206029998261 / 200000000000)
  | .inr (.inl (false, .inl (1, true))) => (2041769 / 2000000)
  | .inr (.inl (false, .inl (2, false))) => (279872619433 / 250000000000)
  | .inr (.inl (false, .inl (2, true))) => (552142825251 / 500000000000)
  | .inr (.inl (false, .inl (3, false))) => (552142825251 / 500000000000)
  | .inr (.inl (false, .inl (3, true))) => (267497147807 / 250000000000)
  | .inr (.inl (false, .inl (4, false))) => (267497147807 / 250000000000)
  | .inr (.inl (false, .inl (4, true))) => (1049935733247 / 1000000000000)
  | .inr (.inl (false, .inl (5, false))) => (219015585593 / 200000000000)
  | .inr (.inl (false, .inl (5, true))) => (21749510287 / 20000000000)
  | .inr (.inl (false, .inl (6, false))) => (21749510287 / 20000000000)
  | .inr (.inl (false, .inl (6, true))) => (524731723137 / 500000000000)
  | .inr (.inl (false, .inl (7, false))) => (524731723137 / 500000000000)
  | .inr (.inl (false, .inl (7, true))) => (256099343449 / 250000000000)
  | .inr (.inl (false, .inl (8, false))) => (256099343449 / 250000000000)
  | .inr (.inl (false, .inl (8, true))) => (2041769 / 2000000)
  | .inr (.inl (false, .inl (9, false))) => (2041769 / 2000000)
  | .inr (.inl (false, .inl (9, true))) => (2041769 / 2000000)
  | .inr (.inl (false, .inl (10, false))) => (2041769 / 2000000)
  | .inr (.inl (false, .inl (10, true))) => (2041769 / 2000000)
  | .inr (.inl (false, .inl (11, false))) => (2041769 / 2000000)
  | .inr (.inl (false, .inl (11, true))) => (2041769 / 2000000)
  | .inr (.inl (false, .inl (12, false))) => (2041769 / 2000000)
  | .inr (.inl (false, .inl (12, true))) => (2041769 / 2000000)
  | .inr (.inl (false, .inl (13, false))) => (2041769 / 2000000)
  | .inr (.inl (false, .inr (0, false))) => (-818934186771 / 500000000000)
  | .inr (.inl (false, .inr (0, true))) => (837355518471 / 500000000000)
  | .inr (.inl (false, .inr (1, false))) => (-818934186771 / 500000000000)
  | .inr (.inl (false, .inr (1, true))) => (837355518471 / 500000000000)
  | .inr (.inl (false, .inr (2, false))) => (-818934186771 / 500000000000)
  | .inr (.inl (false, .inr (2, true))) => (837355518471 / 500000000000)
  | .inr (.inl (false, .inr (3, false))) => (-1637868373541 / 1000000000000)
  | .inr (.inl (false, .inr (3, true))) => (837355518471 / 500000000000)
  | .inr (.inl (false, .inr (4, false))) => (-540531531401 / 500000000000)
  | .inr (.inl (false, .inr (4, true))) => (11043447609 / 10000000000)
  | .inr (.inl (false, .inr (5, false))) => (-540531531401 / 500000000000)
  | .inr (.inl (false, .inr (5, true))) => (11043447609 / 10000000000)
  | .inr (.inl (false, .inr (6, false))) => (-540531531401 / 500000000000)
  | .inr (.inl (false, .inr (6, true))) => (11043447609 / 10000000000)
  | .inr (.inl (false, .inr (12, false))) => (-1264016783 / 1000000000000)
  | .inr (.inl (false, .inr (12, true))) => (351573431 / 250000000000)
  | .inr (.inl (true, .inl (0, false))) => (22847238153 / 250000000000)
  | .inr (.inl (true, .inl (0, true))) => (-849312717057 / 1000000000000)
  | .inr (.inl (true, .inl (1, false))) => (-849312717057 / 1000000000000)
  | .inr (.inl (true, .inl (1, true))) => (-1725961 / 2000000)
  | .inr (.inl (true, .inl (2, false))) => (-240396619433 / 250000000000)
  | .inr (.inl (true, .inl (2, true))) => (-1923341 / 2000000)
  | .inr (.inl (true, .inl (3, false))) => (-1923341 / 2000000)
  | .inr (.inl (true, .inl (3, true))) => (-1923341 / 2000000)
  | .inr (.inl (true, .inl (4, false))) => (-1923341 / 2000000)
  | .inr (.inl (true, .inl (4, true))) => (-1923341 / 2000000)
  | .inr (.inl (true, .inl (5, false))) => (-503406347359 / 500000000000)
  | .inr (.inl (true, .inl (5, true))) => (-503601789099 / 500000000000)
  | .inr (.inl (true, .inl (6, false))) => (-503601789099 / 500000000000)
  | .inr (.inl (true, .inl (6, true))) => (-1009157995599 / 1000000000000)
  | .inr (.inl (true, .inl (7, false))) => (-1009157995599 / 1000000000000)
  | .inr (.inl (true, .inl (7, true))) => (-1011112412999 / 1000000000000)
  | .inr (.inl (true, .inl (8, false))) => (-1011112412999 / 1000000000000)
  | .inr (.inl (true, .inl (8, true))) => (-1013066830399 / 1000000000000)
  | .inr (.inl (true, .inl (9, false))) => (-1013066830399 / 1000000000000)
  | .inr (.inl (true, .inl (9, true))) => (-1015021247799 / 1000000000000)
  | .inr (.inl (true, .inl (10, false))) => (-1015021247799 / 1000000000000)
  | .inr (.inl (true, .inl (10, true))) => (-2542439163 / 2500000000)
  | .inr (.inl (true, .inl (11, false))) => (-2542439163 / 2500000000)
  | .inr (.inl (true, .inl (11, true))) => (-5094650413 / 5000000000)
  | .inr (.inl (true, .inl (12, false))) => (-5094650413 / 5000000000)
  | .inr (.inl (true, .inl (12, true))) => (-2041769 / 2000000)
  | .inr (.inl (true, .inl (13, false))) => (-2041769 / 2000000)
  | .inr (.inl (true, .inr (0, false))) => (-22847238153 / 250000000000)
  | .inr (.inl (true, .inr (0, true))) => (74501429467 / 1000000000000)
  | .inr (.inl (true, .inr (1, false))) => (-50459 / 2000000)
  | .inr (.inl (true, .inr (2, false))) => (-50459 / 2000000)
  | .inr (.inl (true, .inr (3, false))) => (-50459 / 2000000)
  | .inr (.inl (true, .inr (4, false))) => (-30280863153 / 250000000000)
  | .inr (.inl (true, .inr (4, true))) => (86106453993 / 1000000000000)
  | .inr (.inl (true, .inr (5, false))) => (-30280863153 / 250000000000)
  | .inr (.inl (true, .inr (5, true))) => (86106453993 / 1000000000000)
  | .inr (.inl (true, .inr (6, false))) => (-30280863153 / 250000000000)
  | .inr (.inl (true, .inr (6, true))) => (86106453993 / 1000000000000)
  | .inr (.inl (true, .inr (7, false))) => (-23941613153 / 250000000000)
  | .inr (.inl (true, .inr (7, true))) => (86106453993 / 1000000000000)
  | .inr (.inl (true, .inr (8, false))) => (-23941613153 / 250000000000)
  | .inr (.inl (true, .inr (8, true))) => (86106453993 / 1000000000000)
  | .inr (.inl (true, .inr (9, false))) => (-23941613153 / 250000000000)
  | .inr (.inl (true, .inr (9, true))) => (86106453993 / 1000000000000)
  | .inr (.inl (true, .inr (10, false))) => (-95766452611 / 1000000000000)
  | .inr (.inl (true, .inr (10, true))) => (86106453993 / 1000000000000)
  | .inr (.inl (true, .inr (11, false))) => (-95766452611 / 1000000000000)
  | .inr (.inl (true, .inr (11, true))) => (86106453993 / 1000000000000)
  | _ => 0

def certificate : UpperCertificate Row ℚ where
  multiplier := multipliers
  rowCap i := ((data.linearProblem.rows i).support (multipliers i)).getD 0
  residualBound := (223 / 231894400000000)

def bound : ℚ := (80931381379621443563 / 7886003874000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : data.verifyTransportUpper certificate bound = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem payoff_pieces : ∀ h, (payout h).verifyPieces firstGrid.cell lastGrid.cell = true := by
  decide +kernel

theorem witness_gap :
    0 ≤ bound - (DufetelleMath.Examples.ArchivedSPXPrimal.September1030.Fixings12Memory.pairLeft.price DufetelleMath.Examples.ArchivedSPXPrimal.September1030.Fixings12Memory.contract - DufetelleMath.Examples.ArchivedSPXPrimal.September1030.Fixings12Memory.pairRight.price DufetelleMath.Examples.ArchivedSPXPrimal.September1030.Fixings12Memory.contract) ∧ bound - (DufetelleMath.Examples.ArchivedSPXPrimal.September1030.Fixings12Memory.pairLeft.price DufetelleMath.Examples.ArchivedSPXPrimal.September1030.Fixings12Memory.contract - DufetelleMath.Examples.ArchivedSPXPrimal.September1030.Fixings12Memory.pairRight.price DufetelleMath.Examples.ArchivedSPXPrimal.September1030.Fixings12Memory.contract) ≤ (1 / 100000 : ℚ) := by
  rw [DufetelleMath.Examples.ArchivedSPXPrimal.September1030.Fixings12Memory.price_gap]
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
    (257699 / 290192),
    (99115 / 108822),
    (812743 / 870576),
    (19823 / 20728),
    (852389 / 870576),
    (218053 / 217644),
    (297345 / 290192),
    (455929 / 435288),
    (931681 / 870576),
    (19823 / 18137),
    (138761 / 124368)]
  zero := by decide +kernel
  increasing := by unfold StrictMono; decide +kernel

def lastGrid : RationalCutGrid 12 where
  cut := ![
    0,
    (254293 / 289682),
    (645513 / 724205),
    (391220 / 434523),
    (802001 / 869046),
    (136927 / 144841),
    (841123 / 869046),
    (430342 / 434523),
    (293415 / 289682),
    (449903 / 434523),
    (919367 / 869046),
    (156488 / 144841),
    (958489 / 869046)]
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
  | .inl ((), .inl false) => (257699 / 250000)
  | .inl ((), .inr (.inr (.inl ⟨5, _⟩))) => (-205772509091 / 200000000000)
  | .inl ((), .inr (.inr (.inr ⟨0, _⟩))) => (2577303 / 250000)
  | .inl ((), .inr (.inr (.inr ⟨1, _⟩))) => (-3968326090909 / 250000000000)
  | .inl ((), .inr (.inr (.inr ⟨2, _⟩))) => (2267614909091 / 500000000000)
  | .inl ((), .inr (.inr (.inr ⟨6, _⟩))) => (399193090909 / 1000000000000)
  | .inl ((), .inr (.inr (.inr ⟨7, _⟩))) => (125933890909 / 200000000000)
  | .inr (.inl ((), .inl (2, false))) => (13922749493 / 100000000000)
  | .inr (.inl ((), .inl (2, true))) => (129964196899 / 1000000000000)
  | .inr (.inl ((), .inl (3, false))) => (129964196899 / 1000000000000)
  | .inr (.inl ((), .inl (3, true))) => (53402975911 / 500000000000)
  | .inr (.inl ((), .inl (4, false))) => (53402975911 / 500000000000)
  | .inr (.inl ((), .inl (4, true))) => (10455963343 / 125000000000)
  | .inr (.inl ((), .inl (5, false))) => (10455963343 / 125000000000)
  | .inr (.inl ((), .inl (5, true))) => (60489461667 / 1000000000000)
  | .inr (.inl ((), .inl (6, false))) => (60489461667 / 1000000000000)
  | .inr (.inl ((), .inl (6, true))) => (37331216589 / 1000000000000)
  | .inr (.inl ((), .inl (7, false))) => (37331216589 / 1000000000000)
  | .inr (.inl ((), .inl (7, true))) => (1771621439 / 125000000000)
  | .inr (.inl ((), .inl (8, false))) => (1771621439 / 125000000000)
  | .inr (.inl ((), .inr (0, true))) => (205772509091 / 200000000000)
  | .inr (.inl ((), .inr (1, true))) => (205772509091 / 200000000000)
  | .inr (.inl ((), .inr (2, true))) => (205772509091 / 200000000000)
  | .inr (.inl ((), .inr (3, true))) => (205772509091 / 200000000000)
  | .inr (.inl ((), .inr (4, true))) => (205772509091 / 200000000000)
  | .inr (.inl ((), .inr (5, true))) => (205772509091 / 200000000000)
  | .inr (.inl ((), .inr (6, false))) => (257699 / 250000)
  | .inr (.inl ((), .inr (7, false))) => (257699 / 250000)
  | .inr (.inl ((), .inr (8, false))) => (257699 / 250000)
  | .inr (.inl ((), .inr (9, false))) => (257699 / 250000)
  | .inr (.inl ((), .inr (10, false))) => (257699 / 250000)
  | .inr (.inl ((), .inr (11, false))) => (257699 / 250000)
  | _ => 0

def certificate : UpperCertificate Row ℚ where
  multiplier := multipliers
  rowCap i := ((data.linearProblem.rows i).support (multipliers i)).getD 0
  residualBound := (19823 / 43528800000000000)

def bound : ℚ := (6530448720858729007331 / 6304754920800000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : data.verifyTransportUpper certificate bound = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem payoff_pieces : ∀ h, (payout h).verifyPieces firstGrid.cell lastGrid.cell = true := by
  decide +kernel

theorem witness_gap :
    0 ≤ bound - (DufetelleMath.Examples.ArchivedSPXPrimal.September1030.Fixings13Autocall.highLaw.price DufetelleMath.Examples.ArchivedSPXPrimal.September1030.Fixings13Autocall.contract) ∧ bound - (DufetelleMath.Examples.ArchivedSPXPrimal.September1030.Fixings13Autocall.highLaw.price DufetelleMath.Examples.ArchivedSPXPrimal.September1030.Fixings13Autocall.contract) ≤ (1 / 100000 : ℚ) := by
  rw [DufetelleMath.Examples.ArchivedSPXPrimal.September1030.Fixings13Autocall.high_price]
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
  | .inl ((), .inl false) => (-257699 / 250000)
  | .inl ((), .inr (.inl (⟨5, _⟩, false))) => (559903820007 / 500000000000)
  | .inl ((), .inr (.inr (.inl ⟨4, _⟩))) => (559903820007 / 500000000000)
  | .inl ((), .inr (.inr (.inl ⟨5, _⟩))) => (-559903820007 / 500000000000)
  | .inl ((), .inr (.inr (.inr ⟨1, _⟩))) => (-3219420409091 / 500000000000)
  | .inl ((), .inr (.inr (.inr ⟨2, _⟩))) => (7426393090909 / 1000000000000)
  | .inr (.inl ((), .inl (0, false))) => (528147 / 500000)
  | .inr (.inl ((), .inl (0, true))) => (37877209091 / 200000000000)
  | .inr (.inl ((), .inl (1, false))) => (37877209091 / 200000000000)
  | .inr (.inl ((), .inl (1, true))) => (176049 / 1000000)
  | .inr (.inl ((), .inr (0, false))) => (-528147 / 500000)
  | .inr (.inl ((), .inr (1, false))) => (-528147 / 500000)
  | .inr (.inl ((), .inr (2, false))) => (-528147 / 500000)
  | .inr (.inl ((), .inr (3, false))) => (-528147 / 500000)
  | .inr (.inl ((), .inr (4, false))) => (-528147 / 500000)
  | .inr (.inl ((), .inr (5, false))) => (-528147 / 500000)
  | .inr (.inl ((), .inr (6, false))) => (-257699 / 250000)
  | .inr (.inl ((), .inr (7, false))) => (-257699 / 250000)
  | .inr (.inl ((), .inr (8, false))) => (-257699 / 250000)
  | .inr (.inl ((), .inr (9, false))) => (-257699 / 250000)
  | .inr (.inl ((), .inr (10, false))) => (-257699 / 250000)
  | .inr (.inl ((), .inr (11, false))) => (-257699 / 250000)
  | _ => 0

def certificate : UpperCertificate Row ℚ where
  multiplier := multipliers
  rowCap i := ((data.linearProblem.rows i).support (multipliers i)).getD 0
  residualBound := (201067 / 434523000000000000)

def bound : ℚ := (-750687733701872050157 / 750566062000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : data.verifyTransportUpper certificate bound = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem payoff_pieces : ∀ h, (payout h).verifyPieces firstGrid.cell lastGrid.cell = true := by
  decide +kernel

theorem witness_gap :
    0 ≤ bound - (-DufetelleMath.Examples.ArchivedSPXPrimal.September1030.Fixings13Autocall.lowLaw.price DufetelleMath.Examples.ArchivedSPXPrimal.September1030.Fixings13Autocall.contract) ∧ bound - (-DufetelleMath.Examples.ArchivedSPXPrimal.September1030.Fixings13Autocall.lowLaw.price DufetelleMath.Examples.ArchivedSPXPrimal.September1030.Fixings13Autocall.contract) ≤ (1 / 100000 : ℚ) := by
  rw [DufetelleMath.Examples.ArchivedSPXPrimal.September1030.Fixings13Autocall.low_price]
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
  | .inl ((), .inr (.inl (⟨5, _⟩, false))) => (338951606449 / 500000000000)
  | .inl ((), .inr (.inr (.inl ⟨4, _⟩))) => (338951606449 / 500000000000)
  | .inl ((), .inr (.inr (.inl ⟨5, _⟩))) => (-2080227440171 / 1000000000000)
  | .inl ((), .inr (.inr (.inr ⟨0, _⟩))) => (82954390909 / 200000000000)
  | .inl ((), .inr (.inr (.inr ⟨1, _⟩))) => (-829543909091 / 1000000000000)
  | .inl ((), .inr (.inr (.inr ⟨2, _⟩))) => (82954390909 / 200000000000)
  | .inl ((), .inr (.inr (.inr ⟨6, _⟩))) => (1402324227273 / 1000000000000)
  | .inr (.inl (false, .inl (0, false))) => (1394897340909 / 1000000000000)
  | .inr (.inl (false, .inl (0, true))) => (257699 / 250000)
  | .inr (.inl (false, .inl (1, false))) => (257699 / 250000)
  | .inr (.inl (false, .inl (1, true))) => (257699 / 250000)
  | .inr (.inl (false, .inl (2, false))) => (1201243440909 / 1000000000000)
  | .inr (.inl (false, .inl (2, true))) => (237723540909 / 200000000000)
  | .inr (.inl (false, .inl (3, false))) => (237723540909 / 200000000000)
  | .inr (.inl (false, .inl (3, true))) => (289263340909 / 250000000000)
  | .inr (.inl (false, .inl (4, false))) => (289263340909 / 250000000000)
  | .inr (.inl (false, .inl (4, true))) => (1125489022727 / 1000000000000)
  | .inr (.inl (false, .inl (5, false))) => (1125489022727 / 1000000000000)
  | .inr (.inl (false, .inl (5, true))) => (546962340909 / 500000000000)
  | .inr (.inl (false, .inl (6, false))) => (546962340909 / 500000000000)
  | .inr (.inl (false, .inl (6, true))) => (1062360340909 / 1000000000000)
  | .inr (.inl (false, .inl (7, false))) => (1062360340909 / 1000000000000)
  | .inr (.inl (false, .inl (7, true))) => (257699 / 250000)
  | .inr (.inl (false, .inl (8, false))) => (257699 / 250000)
  | .inr (.inl (false, .inl (8, true))) => (257699 / 250000)
  | .inr (.inl (false, .inl (9, false))) => (257699 / 250000)
  | .inr (.inl (false, .inl (9, true))) => (257699 / 250000)
  | .inr (.inl (false, .inl (10, false))) => (257699 / 250000)
  | .inr (.inl (false, .inl (10, true))) => (257699 / 250000)
  | .inr (.inl (false, .inl (11, false))) => (257699 / 250000)
  | .inr (.inl (false, .inl (11, true))) => (257699 / 250000)
  | .inr (.inl (false, .inl (12, false))) => (257699 / 250000)
  | .inr (.inl (false, .inr (0, false))) => (-1394897340909 / 1000000000000)
  | .inr (.inl (false, .inr (0, true))) => (1402324227273 / 1000000000000)
  | .inr (.inl (false, .inr (1, false))) => (-1394897340909 / 1000000000000)
  | .inr (.inl (false, .inr (1, true))) => (1402324227273 / 1000000000000)
  | .inr (.inl (false, .inr (2, false))) => (-1394897340909 / 1000000000000)
  | .inr (.inl (false, .inr (2, true))) => (1402324227273 / 1000000000000)
  | .inr (.inl (false, .inr (3, false))) => (-1394897340909 / 1000000000000)
  | .inr (.inl (false, .inr (3, true))) => (1402324227273 / 1000000000000)
  | .inr (.inl (false, .inr (4, false))) => (-1394897340909 / 1000000000000)
  | .inr (.inl (false, .inr (4, true))) => (1402324227273 / 1000000000000)
  | .inr (.inl (false, .inr (5, false))) => (-1394897340909 / 1000000000000)
  | .inr (.inl (false, .inr (5, true))) => (1402324227273 / 1000000000000)
  | .inr (.inl (true, .inl (0, false))) => (12749 / 500000)
  | .inr (.inl (true, .inl (0, true))) => (-168281990909 / 200000000000)
  | .inr (.inl (true, .inl (1, false))) => (-168281990909 / 200000000000)
  | .inr (.inl (true, .inl (1, true))) => (-854747 / 1000000)
  | .inr (.inl (true, .inl (2, false))) => (-1025194440909 / 1000000000000)
  | .inr (.inl (true, .inl (2, true))) => (-510730034091 / 500000000000)
  | .inr (.inl (true, .inl (3, false))) => (-510730034091 / 500000000000)
  | .inr (.inl (true, .inl (3, true))) => (-257699 / 250000)
  | .inr (.inl (true, .inl (4, false))) => (-257699 / 250000)
  | .inr (.inl (true, .inl (4, true))) => (-257699 / 250000)
  | .inr (.inl (true, .inl (5, false))) => (-257699 / 250000)
  | .inr (.inl (true, .inl (5, true))) => (-257699 / 250000)
  | .inr (.inl (true, .inl (6, false))) => (-257699 / 250000)
  | .inr (.inl (true, .inl (6, true))) => (-257699 / 250000)
  | .inr (.inl (true, .inl (7, false))) => (-257699 / 250000)
  | .inr (.inl (true, .inl (7, true))) => (-257699 / 250000)
  | .inr (.inl (true, .inl (8, false))) => (-257699 / 250000)
  | .inr (.inl (true, .inl (8, true))) => (-257699 / 250000)
  | .inr (.inl (true, .inl (9, false))) => (-257699 / 250000)
  | .inr (.inl (true, .inl (9, true))) => (-257699 / 250000)
  | .inr (.inl (true, .inl (10, false))) => (-257699 / 250000)
  | .inr (.inl (true, .inl (10, true))) => (-257699 / 250000)
  | .inr (.inl (true, .inl (11, false))) => (-257699 / 250000)
  | .inr (.inl (true, .inl (11, true))) => (-257699 / 250000)
  | .inr (.inl (true, .inl (12, false))) => (-257699 / 250000)
  | .inr (.inl (true, .inr (0, false))) => (-12749 / 500000)
  | .inr (.inl (true, .inr (1, false))) => (-12749 / 500000)
  | .inr (.inl (true, .inr (2, false))) => (-12749 / 500000)
  | .inr (.inl (true, .inr (3, false))) => (-12749 / 500000)
  | .inr (.inl (true, .inr (4, false))) => (-12749 / 500000)
  | .inr (.inl (true, .inr (5, false))) => (-12749 / 500000)
  | _ => 0

def certificate : UpperCertificate Row ℚ where
  multiplier := multipliers
  rowCap i := ((data.linearProblem.rows i).support (multipliers i)).getD 0
  residualBound := (463369 / 869046000000000000)

def bound : ℚ := (732127585529148306733 / 31523774604000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : data.verifyTransportUpper certificate bound = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem payoff_pieces : ∀ h, (payout h).verifyPieces firstGrid.cell lastGrid.cell = true := by
  decide +kernel

theorem witness_gap :
    0 ≤ bound - (DufetelleMath.Examples.ArchivedSPXPrimal.September1030.Fixings13Autocall.pairLeft.price DufetelleMath.Examples.ArchivedSPXPrimal.September1030.Fixings13Autocall.contract - DufetelleMath.Examples.ArchivedSPXPrimal.September1030.Fixings13Autocall.pairRight.price DufetelleMath.Examples.ArchivedSPXPrimal.September1030.Fixings13Autocall.contract) ∧ bound - (DufetelleMath.Examples.ArchivedSPXPrimal.September1030.Fixings13Autocall.pairLeft.price DufetelleMath.Examples.ArchivedSPXPrimal.September1030.Fixings13Autocall.contract - DufetelleMath.Examples.ArchivedSPXPrimal.September1030.Fixings13Autocall.pairRight.price DufetelleMath.Examples.ArchivedSPXPrimal.September1030.Fixings13Autocall.contract) ≤ (1 / 100000 : ℚ) := by
  rw [DufetelleMath.Examples.ArchivedSPXPrimal.September1030.Fixings13Autocall.price_gap]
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
    (257699 / 290192),
    (99115 / 108822),
    (812743 / 870576),
    (4143007 / 4352880),
    (19823 / 20728),
    (852389 / 870576),
    (218053 / 217644),
    (297345 / 290192),
    (455929 / 435288),
    (931681 / 870576),
    (19823 / 18137),
    (138761 / 124368)]
  zero := by decide +kernel
  increasing := by unfold StrictMono; decide +kernel

def lastGrid : RationalCutGrid 13 where
  cut := ![
    0,
    (254293 / 289682),
    (645513 / 724205),
    (391220 / 434523),
    (802001 / 869046),
    (4088249 / 4345230),
    (136927 / 144841),
    (841123 / 869046),
    (430342 / 434523),
    (293415 / 289682),
    (449903 / 434523),
    (919367 / 869046),
    (156488 / 144841),
    (958489 / 869046)]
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
  | .inl ((), .inl false) => (2041769 / 2000000)
  | .inl ((), .inr (.inl (⟨4, _⟩, false))) => (245962883337 / 500000000000)
  | .inl ((), .inr (.inl (⟨5, _⟩, true))) => (19677030667 / 200000000000)
  | .inl ((), .inr (.inr (.inl ⟨3, _⟩))) => (-590310920009 / 1000000000000)
  | .inl ((), .inr (.inr (.inl ⟨4, _⟩))) => (19677030667 / 200000000000)
  | .inl ((), .inr (.inr (.inl ⟨5, _⟩))) => (-551640158023 / 1000000000000)
  | .inl ((), .inr (.inr (.inr ⟨0, _⟩))) => (141805958799 / 40000000000)
  | .inl ((), .inr (.inr (.inr ⟨1, _⟩))) => (-2867752389599 / 500000000000)
  | .inl ((), .inr (.inr (.inr ⟨2, _⟩))) => (1772421146423 / 500000000000)
  | .inl ((), .inr (.inr (.inr ⟨3, _⟩))) => (-627171070823 / 250000000000)
  | .inl ((), .inr (.inr (.inr ⟨4, _⟩))) => (301278820823 / 500000000000)
  | .inl ((), .inr (.inr (.inr ⟨6, _⟩))) => (99838629363 / 1000000000000)
  | .inl ((), .inr (.inr (.inr ⟨7, _⟩))) => (22590076433 / 50000000000)
  | .inr (.inl ((), .inl (1, true))) => (9575556507 / 200000000000)
  | .inr (.inl ((), .inl (2, false))) => (9575556507 / 200000000000)
  | .inr (.inl ((), .inl (2, true))) => (3191852169 / 40000000000)
  | .inr (.inl ((), .inl (3, false))) => (3191852169 / 40000000000)
  | .inr (.inl ((), .inl (3, true))) => (15247241813 / 500000000000)
  | .inr (.inl ((), .inl (4, false))) => (15247241813 / 500000000000)
  | .inr (.inl ((), .inl (4, true))) => (6860568529 / 125000000000)
  | .inr (.inl ((), .inl (5, false))) => (6860568529 / 125000000000)
  | .inr (.inl ((), .inl (5, true))) => (60982064383 / 1000000000000)
  | .inr (.inl ((), .inl (6, false))) => (60982064383 / 1000000000000)
  | .inr (.inl ((), .inl (6, true))) => (35002699471 / 1000000000000)
  | .inr (.inl ((), .inl (7, false))) => (35002699471 / 1000000000000)
  | .inr (.inl ((), .inl (7, true))) => (22586057393 / 1000000000000)
  | .inr (.inl ((), .inl (8, false))) => (22586057393 / 1000000000000)
  | .inr (.inl ((), .inl (8, true))) => (2033883063 / 200000000000)
  | .inr (.inl ((), .inl (9, false))) => (2033883063 / 200000000000)
  | .inr (.inl ((), .inr (0, true))) => (1043565924697 / 1000000000000)
  | .inr (.inl ((), .inr (1, true))) => (1043565924697 / 1000000000000)
  | .inr (.inl ((), .inr (2, true))) => (1043565924697 / 1000000000000)
  | .inr (.inl ((), .inr (3, true))) => (1043565924697 / 1000000000000)
  | .inr (.inl ((), .inr (4, false))) => (234103845593 / 500000000000)
  | .inr (.inl ((), .inr (4, true))) => (551640158023 / 1000000000000)
  | .inr (.inl ((), .inr (5, false))) => (234103845593 / 500000000000)
  | .inr (.inl ((), .inr (5, true))) => (551640158023 / 1000000000000)
  | .inr (.inl ((), .inr (6, false))) => (234103845593 / 500000000000)
  | .inr (.inl ((), .inr (6, true))) => (551640158023 / 1000000000000)
  | .inr (.inl ((), .inr (7, false))) => (2041769 / 2000000)
  | .inr (.inl ((), .inr (8, false))) => (2041769 / 2000000)
  | .inr (.inl ((), .inr (9, false))) => (2041769 / 2000000)
  | .inr (.inl ((), .inr (10, false))) => (2041769 / 2000000)
  | .inr (.inl ((), .inr (11, false))) => (2041769 / 2000000)
  | .inr (.inl ((), .inr (12, false))) => (2041769 / 2000000)
  | _ => 0

def certificate : UpperCertificate Row ℚ where
  multiplier := multipliers
  rowCap i := ((data.linearProblem.rows i).support (multipliers i)).getD 0
  residualBound := (258773 / 289682000000000000)

def bound : ℚ := (32099243159077681546951 / 31523774604000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : data.verifyTransportUpper certificate bound = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem payoff_pieces : ∀ h, (payout h).verifyPieces firstGrid.cell lastGrid.cell = true := by
  decide +kernel

theorem witness_gap :
    0 ≤ bound - (DufetelleMath.Examples.ArchivedSPXPrimal.September1030.Fixings13Memory.highLaw.price DufetelleMath.Examples.ArchivedSPXPrimal.September1030.Fixings13Memory.contract) ∧ bound - (DufetelleMath.Examples.ArchivedSPXPrimal.September1030.Fixings13Memory.highLaw.price DufetelleMath.Examples.ArchivedSPXPrimal.September1030.Fixings13Memory.contract) ≤ (1 / 100000 : ℚ) := by
  rw [DufetelleMath.Examples.ArchivedSPXPrimal.September1030.Fixings13Memory.high_price]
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
  | .inl ((), .inl false) => (-1316158492171 / 1000000000000)
  | .inl ((), .inl true) => (66930001753 / 250000000000)
  | .inl ((), .inr (.inl (⟨5, _⟩, true))) => (896241193561 / 1000000000000)
  | .inl ((), .inr (.inl (⟨6, _⟩, false))) => (32794767883 / 250000000000)
  | .inl ((), .inr (.inr (.inl ⟨0, _⟩))) => (-3413523387 / 25000000000)
  | .inl ((), .inr (.inr (.inl ⟨3, _⟩))) => (-379850129041 / 500000000000)
  | .inl ((), .inr (.inr (.inl ⟨4, _⟩))) => (1027420265093 / 1000000000000)
  | .inl ((), .inr (.inr (.inr ⟨0, _⟩))) => (16736838743 / 500000000000)
  | .inl ((), .inr (.inr (.inr ⟨1, _⟩))) => (-2818362656991 / 1000000000000)
  | .inl ((), .inr (.inr (.inr ⟨2, _⟩))) => (61077846683 / 15625000000)
  | .inl ((), .inr (.inr (.inr ⟨3, _⟩))) => (-1000817957931 / 1000000000000)
  | .inl ((), .inr (.inr (.inr ⟨4, _⟩))) => (733097950919 / 1000000000000)
  | .inl ((), .inr (.inr (.inr ⟨10, _⟩))) => (66930001753 / 250000000000)
  | .inr (.inl ((), .inl (0, false))) => (578992676001 / 500000000000)
  | .inr (.inl ((), .inl (0, true))) => (171216984639 / 1000000000000)
  | .inr (.inl ((), .inl (1, false))) => (171216984639 / 1000000000000)
  | .inr (.inl ((), .inl (1, true))) => (19561 / 125000)
  | .inr (.inl ((), .inl (2, false))) => (58683 / 1000000)
  | .inr (.inl ((), .inl (2, true))) => (58683 / 1000000)
  | .inr (.inl ((), .inl (3, false))) => (58683 / 1000000)
  | .inr (.inl ((), .inl (3, true))) => (58683 / 1000000)
  | .inr (.inl ((), .inl (4, false))) => (58683 / 1000000)
  | .inr (.inl ((), .inl (4, true))) => (58683 / 1000000)
  | .inr (.inl ((), .inl (5, false))) => (867743977 / 20000000000)
  | .inr (.inl ((), .inl (5, true))) => (58683 / 1000000)
  | .inr (.inl ((), .inl (6, false))) => (58683 / 1000000)
  | .inr (.inl ((), .inl (6, true))) => (36155999041 / 1000000000000)
  | .inr (.inl ((), .inl (7, false))) => (36155999041 / 1000000000000)
  | .inr (.inl ((), .inl (7, true))) => (30129999201 / 1000000000000)
  | .inr (.inl ((), .inl (8, false))) => (30129999201 / 1000000000000)
  | .inr (.inl ((), .inl (8, true))) => (24103999361 / 1000000000000)
  | .inr (.inl ((), .inl (9, false))) => (24103999361 / 1000000000000)
  | .inr (.inl ((), .inl (9, true))) => (18077999521 / 1000000000000)
  | .inr (.inl ((), .inl (10, false))) => (18077999521 / 1000000000000)
  | .inr (.inl ((), .inl (10, true))) => (37662499 / 3125000000)
  | .inr (.inl ((), .inl (11, false))) => (37662499 / 3125000000)
  | .inr (.inl ((), .inl (11, true))) => (37662499 / 6250000000)
  | .inr (.inl ((), .inl (12, false))) => (37662499 / 6250000000)
  | .inr (.inl ((), .inr (0, false))) => (-578992676001 / 500000000000)
  | .inr (.inl ((), .inr (0, true))) => (3413523387 / 25000000000)
  | .inr (.inl ((), .inr (1, false))) => (-1036733 / 1000000)
  | .inr (.inl ((), .inr (2, false))) => (-1036733 / 1000000)
  | .inr (.inl ((), .inr (3, false))) => (-1036733 / 1000000)
  | .inr (.inl ((), .inr (4, false))) => (-1036733 / 1000000)
  | .inr (.inl ((), .inr (5, false))) => (-593859926001 / 500000000000)
  | .inr (.inl ((), .inr (5, true))) => (3413523387 / 25000000000)
  | .inr (.inl ((), .inr (6, false))) => (-593859926001 / 500000000000)
  | .inr (.inl ((), .inr (6, true))) => (3413523387 / 25000000000)
  | .inr (.inl ((), .inr (7, false))) => (-1316158492171 / 1000000000000)
  | .inr (.inl ((), .inr (7, true))) => (66930001753 / 250000000000)
  | .inr (.inl ((), .inr (8, false))) => (-1316158492171 / 1000000000000)
  | .inr (.inl ((), .inr (8, true))) => (66930001753 / 250000000000)
  | .inr (.inl ((), .inr (9, false))) => (-1316158492171 / 1000000000000)
  | .inr (.inl ((), .inr (9, true))) => (66930001753 / 250000000000)
  | .inr (.inl ((), .inr (10, false))) => (-1316158492171 / 1000000000000)
  | .inr (.inl ((), .inr (10, true))) => (66930001753 / 250000000000)
  | .inr (.inl ((), .inr (11, false))) => (-1316158492171 / 1000000000000)
  | .inr (.inl ((), .inr (11, true))) => (66930001753 / 250000000000)
  | .inr (.inl ((), .inr (12, false))) => (-1316158492171 / 1000000000000)
  | .inr (.inl ((), .inr (12, true))) => (66930001753 / 250000000000)
  | _ => 0

def certificate : UpperCertificate Row ℚ where
  multiplier := multipliers
  rowCap i := ((data.linearProblem.rows i).support (multipliers i)).getD 0
  residualBound := (490139 / 870576000000000000)

def bound : ℚ := (-354905074001112529277 / 360271709760000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : data.verifyTransportUpper certificate bound = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem payoff_pieces : ∀ h, (payout h).verifyPieces firstGrid.cell lastGrid.cell = true := by
  decide +kernel

theorem witness_gap :
    0 ≤ bound - (-DufetelleMath.Examples.ArchivedSPXPrimal.September1030.Fixings13Memory.lowLaw.price DufetelleMath.Examples.ArchivedSPXPrimal.September1030.Fixings13Memory.contract) ∧ bound - (-DufetelleMath.Examples.ArchivedSPXPrimal.September1030.Fixings13Memory.lowLaw.price DufetelleMath.Examples.ArchivedSPXPrimal.September1030.Fixings13Memory.contract) ≤ (1 / 100000 : ℚ) := by
  rw [DufetelleMath.Examples.ArchivedSPXPrimal.September1030.Fixings13Memory.low_price]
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
  | .inl ((), .inl false) => (-90906160403 / 1000000000000)
  | .inl ((), .inl true) => (41211550197 / 500000000000)
  | .inl ((), .inr (.inl (⟨1, _⟩, true))) => (6279763451 / 200000000000)
  | .inl ((), .inr (.inl (⟨4, _⟩, false))) => (120179967339 / 500000000000)
  | .inl ((), .inr (.inl (⟨5, _⟩, true))) => (6008998367 / 125000000000)
  | .inl ((), .inr (.inl (⟨6, _⟩, false))) => (477853499531 / 1000000000000)
  | .inl ((), .inr (.inl (⟨12, _⟩, false))) => (38992719831 / 500000000000)
  | .inl ((), .inr (.inr (.inl ⟨0, _⟩))) => (-50765599901 / 500000000000)
  | .inl ((), .inr (.inr (.inl ⟨1, _⟩))) => (6279763451 / 200000000000)
  | .inl ((), .inr (.inr (.inl ⟨3, _⟩))) => (-144215960807 / 500000000000)
  | .inl ((), .inr (.inr (.inl ⟨4, _⟩))) => (525925486467 / 1000000000000)
  | .inl ((), .inr (.inr (.inl ⟨5, _⟩))) => (-1466350864243 / 1000000000000)
  | .inl ((), .inr (.inr (.inr ⟨0, _⟩))) => (98465127401 / 250000000000)
  | .inl ((), .inr (.inr (.inr ⟨1, _⟩))) => (-156118179667 / 500000000000)
  | .inl ((), .inr (.inr (.inr ⟨2, _⟩))) => (311291267349 / 1000000000000)
  | .inl ((), .inr (.inr (.inr ⟨3, _⟩))) => (-486247362561 / 1000000000000)
  | .inl ((), .inr (.inr (.inr ⟨4, _⟩))) => (81041227093 / 1000000000000)
  | .inl ((), .inr (.inr (.inr ⟨5, _⟩))) => (322783035073 / 1000000000000)
  | .inl ((), .inr (.inr (.inr ⟨6, _⟩))) => (123562170589 / 125000000000)
  | .inl ((), .inr (.inr (.inr ⟨10, _⟩))) => (41211550197 / 500000000000)
  | .inr (.inl (false, .inl (0, false))) => (10440515057 / 8000000000)
  | .inr (.inl (false, .inl (0, true))) => (2041769 / 2000000)
  | .inr (.inl (false, .inl (1, false))) => (2041769 / 2000000)
  | .inr (.inl (false, .inl (1, true))) => (2041769 / 2000000)
  | .inr (.inl (false, .inl (2, false))) => (1114317501813 / 1000000000000)
  | .inr (.inl (false, .inl (2, true))) => (551395704447 / 500000000000)
  | .inr (.inl (false, .inl (3, false))) => (551395704447 / 500000000000)
  | .inr (.inl (false, .inl (3, true))) => (216108345423 / 200000000000)
  | .inr (.inl (false, .inl (4, false))) => (216108345423 / 200000000000)
  | .inr (.inl (false, .inl (4, true))) => (265685495423 / 250000000000)
  | .inr (.inl (false, .inl (5, false))) => (277016835449 / 250000000000)
  | .inr (.inl (false, .inl (5, true))) => (1102164327249 / 1000000000000)
  | .inr (.inl (false, .inl (6, false))) => (1102164327249 / 1000000000000)
  | .inr (.inl (false, .inl (6, true))) => (536324627257 / 500000000000)
  | .inr (.inl (false, .inl (7, false))) => (536324627257 / 500000000000)
  | .inr (.inl (false, .inl (7, true))) => (1043134181779 / 1000000000000)
  | .inr (.inl (false, .inl (8, false))) => (1043134181779 / 1000000000000)
  | .inr (.inl (false, .inl (8, true))) => (2041769 / 2000000)
  | .inr (.inl (false, .inl (9, false))) => (2041769 / 2000000)
  | .inr (.inl (false, .inl (9, true))) => (2041769 / 2000000)
  | .inr (.inl (false, .inl (10, false))) => (2041769 / 2000000)
  | .inr (.inl (false, .inl (10, true))) => (2041769 / 2000000)
  | .inr (.inl (false, .inl (11, false))) => (2041769 / 2000000)
  | .inr (.inl (false, .inl (11, true))) => (2041769 / 2000000)
  | .inr (.inl (false, .inl (12, false))) => (2041769 / 2000000)
  | .inr (.inl (false, .inl (12, true))) => (2041769 / 2000000)
  | .inr (.inl (false, .inl (13, false))) => (2041769 / 2000000)
  | .inr (.inl (false, .inr (0, false))) => (-10440515057 / 8000000000)
  | .inr (.inl (false, .inr (0, true))) => (262256079957 / 200000000000)
  | .inr (.inl (false, .inr (1, false))) => (-10440515057 / 8000000000)
  | .inr (.inl (false, .inr (1, true))) => (262256079957 / 200000000000)
  | .inr (.inl (false, .inr (2, false))) => (-10440515057 / 8000000000)
  | .inr (.inl (false, .inr (2, true))) => (262256079957 / 200000000000)
  | .inr (.inl (false, .inr (3, false))) => (-10440515057 / 8000000000)
  | .inr (.inl (false, .inr (3, true))) => (262256079957 / 200000000000)
  | .inr (.inl (false, .inr (4, false))) => (-492497090023 / 500000000000)
  | .inr (.inl (false, .inr (4, true))) => (123562170589 / 125000000000)
  | .inr (.inl (false, .inr (5, false))) => (-492497090023 / 500000000000)
  | .inr (.inl (false, .inr (5, true))) => (123562170589 / 125000000000)
  | .inr (.inl (false, .inr (6, false))) => (-492497090023 / 500000000000)
  | .inr (.inl (false, .inr (6, true))) => (123562170589 / 125000000000)
  | .inr (.inl (false, .inr (12, false))) => (-3895533933 / 1000000000000)
  | .inr (.inl (false, .inr (12, true))) => (1109415183 / 250000000000)
  | .inr (.inl (true, .inl (0, false))) => (77413160403 / 1000000000000)
  | .inr (.inl (true, .inl (0, true))) => (-170211890909 / 200000000000)
  | .inr (.inl (true, .inl (1, false))) => (-170211890909 / 200000000000)
  | .inr (.inl (true, .inl (1, true))) => (-1728793 / 2000000)
  | .inr (.inl (true, .inl (2, false))) => (-957829501813 / 1000000000000)
  | .inr (.inl (true, .inl (2, true))) => (-95519477253 / 100000000000)
  | .inr (.inl (true, .inl (3, false))) => (-95519477253 / 100000000000)
  | .inr (.inl (true, .inl (3, true))) => (-1924403 / 2000000)
  | .inr (.inl (true, .inl (4, false))) => (-1924403 / 2000000)
  | .inr (.inl (true, .inl (4, true))) => (-1924403 / 2000000)
  | .inr (.inl (true, .inl (5, false))) => (-125940857513 / 125000000000)
  | .inr (.inl (true, .inl (5, true))) => (-1006073781913 / 1000000000000)
  | .inr (.inl (true, .inl (6, false))) => (-1007897905657 / 1000000000000)
  | .inr (.inl (true, .inl (6, true))) => (-50487656671 / 50000000000)
  | .inr (.inl (true, .inl (7, false))) => (-50487656671 / 50000000000)
  | .inr (.inl (true, .inl (7, true))) => (-1011608361183 / 1000000000000)
  | .inr (.inl (true, .inl (8, false))) => (-1011608361183 / 1000000000000)
  | .inr (.inl (true, .inl (8, true))) => (-1013463588947 / 1000000000000)
  | .inr (.inl (true, .inl (9, false))) => (-1013463588947 / 1000000000000)
  | .inr (.inl (true, .inl (9, true))) => (-101531881671 / 100000000000)
  | .inr (.inl (true, .inl (10, false))) => (-101531881671 / 100000000000)
  | .inr (.inl (true, .inl (10, true))) => (-1017174044473 / 1000000000000)
  | .inr (.inl (true, .inl (11, false))) => (-1017174044473 / 1000000000000)
  | .inr (.inl (true, .inl (11, true))) => (-1019029272237 / 1000000000000)
  | .inr (.inl (true, .inl (12, false))) => (-1019029272237 / 1000000000000)
  | .inr (.inl (true, .inl (12, true))) => (-2041769 / 2000000)
  | .inr (.inl (true, .inl (13, false))) => (-2041769 / 2000000)
  | .inr (.inl (true, .inr (0, false))) => (-77413160403 / 1000000000000)
  | .inr (.inl (true, .inr (0, true))) => (70132382547 / 1000000000000)
  | .inr (.inl (true, .inr (1, false))) => (-31697 / 2000000)
  | .inr (.inl (true, .inr (2, false))) => (-31697 / 2000000)
  | .inr (.inl (true, .inr (3, false))) => (-31697 / 2000000)
  | .inr (.inl (true, .inr (4, false))) => (-107147660403 / 1000000000000)
  | .inr (.inl (true, .inr (4, true))) => (41211550197 / 500000000000)
  | .inr (.inl (true, .inr (5, false))) => (-107147660403 / 1000000000000)
  | .inr (.inl (true, .inr (5, true))) => (41211550197 / 500000000000)
  | .inr (.inl (true, .inr (6, false))) => (-107147660403 / 1000000000000)
  | .inr (.inl (true, .inr (6, true))) => (41211550197 / 500000000000)
  | .inr (.inl (true, .inr (7, false))) => (-90906160403 / 1000000000000)
  | .inr (.inl (true, .inr (7, true))) => (41211550197 / 500000000000)
  | .inr (.inl (true, .inr (8, false))) => (-90906160403 / 1000000000000)
  | .inr (.inl (true, .inr (8, true))) => (41211550197 / 500000000000)
  | .inr (.inl (true, .inr (9, false))) => (-90906160403 / 1000000000000)
  | .inr (.inl (true, .inr (9, true))) => (41211550197 / 500000000000)
  | .inr (.inl (true, .inr (10, false))) => (-90906160403 / 1000000000000)
  | .inr (.inl (true, .inr (10, true))) => (41211550197 / 500000000000)
  | .inr (.inl (true, .inr (11, false))) => (-90906160403 / 1000000000000)
  | .inr (.inl (true, .inr (11, true))) => (41211550197 / 500000000000)
  | _ => 0

def certificate : UpperCertificate Row ℚ where
  multiplier := multipliers
  rowCap i := ((data.linearProblem.rows i).support (multipliers i)).getD 0
  residualBound := (1 / 1000000000000)

def bound : ℚ := (350232608595354610283 / 15761887302000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : data.verifyTransportUpper certificate bound = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem payoff_pieces : ∀ h, (payout h).verifyPieces firstGrid.cell lastGrid.cell = true := by
  decide +kernel

theorem witness_gap :
    0 ≤ bound - (DufetelleMath.Examples.ArchivedSPXPrimal.September1030.Fixings13Memory.pairLeft.price DufetelleMath.Examples.ArchivedSPXPrimal.September1030.Fixings13Memory.contract - DufetelleMath.Examples.ArchivedSPXPrimal.September1030.Fixings13Memory.pairRight.price DufetelleMath.Examples.ArchivedSPXPrimal.September1030.Fixings13Memory.contract) ∧ bound - (DufetelleMath.Examples.ArchivedSPXPrimal.September1030.Fixings13Memory.pairLeft.price DufetelleMath.Examples.ArchivedSPXPrimal.September1030.Fixings13Memory.contract - DufetelleMath.Examples.ArchivedSPXPrimal.September1030.Fixings13Memory.pairRight.price DufetelleMath.Examples.ArchivedSPXPrimal.September1030.Fixings13Memory.contract) ≤ (1 / 100000 : ℚ) := by
  rw [DufetelleMath.Examples.ArchivedSPXPrimal.September1030.Fixings13Memory.price_gap]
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
    (128297 / 144934),
    (197380 / 217401),
    (404629 / 434802),
    (69083 / 72467),
    (424367 / 434802),
    (217118 / 217401),
    (148035 / 144934),
    (226987 / 217401),
    (463843 / 434802),
    (78952 / 72467),
    (483581 / 434802)]
  zero := by decide +kernel
  increasing := by unfold StrictMono; decide +kernel

def lastGrid : RationalCutGrid 12 where
  cut := ![
    0,
    (254293 / 289682),
    (645513 / 724205),
    (391220 / 434523),
    (802001 / 869046),
    (136927 / 144841),
    (841123 / 869046),
    (430342 / 434523),
    (293415 / 289682),
    (449903 / 434523),
    (919367 / 869046),
    (156488 / 144841),
    (958489 / 869046)]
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
  | .inl ((), .inl false) => (128297 / 125000)
  | .inl ((), .inr (.inr (.inl ⟨5, _⟩))) => (-513856909091 / 500000000000)
  | .inl ((), .inr (.inr (.inr ⟨0, _⟩))) => (2596257 / 250000)
  | .inl ((), .inr (.inr (.inr ⟨1, _⟩))) => (-3195567709091 / 200000000000)
  | .inl ((), .inr (.inr (.inr ⟨2, _⟩))) => (4565096727273 / 1000000000000)
  | .inl ((), .inr (.inr (.inr ⟨6, _⟩))) => (86587909091 / 250000000000)
  | .inl ((), .inr (.inr (.inr ⟨7, _⟩))) => (340681090909 / 500000000000)
  | .inr (.inl ((), .inl (2, false))) => (1753142521 / 12500000000)
  | .inr (.inl ((), .inl (2, true))) => (65499223071 / 500000000000)
  | .inr (.inl ((), .inl (3, false))) => (65499223071 / 500000000000)
  | .inr (.inl ((), .inl (3, true))) => (21573211459 / 200000000000)
  | .inr (.inl ((), .inl (4, false))) => (21573211459 / 200000000000)
  | .inr (.inl ((), .inl (4, true))) => (84733668449 / 1000000000000)
  | .inr (.inl ((), .inl (5, false))) => (84733668449 / 1000000000000)
  | .inr (.inl ((), .inl (5, true))) => (61601279603 / 1000000000000)
  | .inr (.inl ((), .inl (6, false))) => (61601279603 / 1000000000000)
  | .inr (.inl ((), .inl (6, true))) => (9617222689 / 250000000000)
  | .inr (.inl ((), .inl (7, false))) => (9617222689 / 250000000000)
  | .inr (.inl ((), .inl (7, true))) => (1533650191 / 100000000000)
  | .inr (.inl ((), .inl (8, false))) => (1533650191 / 100000000000)
  | .inr (.inl ((), .inr (0, true))) => (513856909091 / 500000000000)
  | .inr (.inl ((), .inr (1, true))) => (513856909091 / 500000000000)
  | .inr (.inl ((), .inr (2, true))) => (513856909091 / 500000000000)
  | .inr (.inl ((), .inr (3, true))) => (513856909091 / 500000000000)
  | .inr (.inl ((), .inr (4, true))) => (513856909091 / 500000000000)
  | .inr (.inl ((), .inr (5, true))) => (513856909091 / 500000000000)
  | .inr (.inl ((), .inr (6, false))) => (128297 / 125000)
  | .inr (.inl ((), .inr (7, false))) => (128297 / 125000)
  | .inr (.inl ((), .inr (8, false))) => (128297 / 125000)
  | .inr (.inl ((), .inr (9, false))) => (128297 / 125000)
  | .inr (.inl ((), .inr (10, false))) => (128297 / 125000)
  | .inr (.inl ((), .inr (11, false))) => (128297 / 125000)
  | _ => 0

def certificate : UpperCertificate Row ℚ where
  multiplier := multipliers
  rowCap i := ((data.linearProblem.rows i).support (multipliers i)).getD 0
  residualBound := (102659 / 217261500000000000)

def bound : ℚ := (16183236795710171864443 / 15744289120500000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : data.verifyTransportUpper certificate bound = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem payoff_pieces : ∀ h, (payout h).verifyPieces firstGrid.cell lastGrid.cell = true := by
  decide +kernel

theorem witness_gap :
    0 ≤ bound - (DufetelleMath.Examples.ArchivedSPXPrimal.September1030.Fixings23Autocall.highLaw.price DufetelleMath.Examples.ArchivedSPXPrimal.September1030.Fixings23Autocall.contract) ∧ bound - (DufetelleMath.Examples.ArchivedSPXPrimal.September1030.Fixings23Autocall.highLaw.price DufetelleMath.Examples.ArchivedSPXPrimal.September1030.Fixings23Autocall.contract) ≤ (1 / 100000 : ℚ) := by
  rw [DufetelleMath.Examples.ArchivedSPXPrimal.September1030.Fixings23Autocall.high_price]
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
  | .inl ((), .inl false) => (-128297 / 125000)
  | .inl ((), .inr (.inl (⟨5, _⟩, false))) => (263621567251 / 200000000000)
  | .inl ((), .inr (.inr (.inl ⟨4, _⟩))) => (263621567251 / 200000000000)
  | .inl ((), .inr (.inr (.inl ⟨5, _⟩))) => (-263621567251 / 200000000000)
  | .inl ((), .inr (.inr (.inr ⟨1, _⟩))) => (-3219420409091 / 500000000000)
  | .inl ((), .inr (.inr (.inr ⟨2, _⟩))) => (7426393090909 / 1000000000000)
  | .inr (.inl ((), .inl (0, false))) => (528147 / 500000)
  | .inr (.inl ((), .inl (0, true))) => (37877209091 / 200000000000)
  | .inr (.inl ((), .inl (1, false))) => (37877209091 / 200000000000)
  | .inr (.inl ((), .inl (1, true))) => (176049 / 1000000)
  | .inr (.inl ((), .inr (0, false))) => (-528147 / 500000)
  | .inr (.inl ((), .inr (1, false))) => (-528147 / 500000)
  | .inr (.inl ((), .inr (2, false))) => (-528147 / 500000)
  | .inr (.inl ((), .inr (3, false))) => (-528147 / 500000)
  | .inr (.inl ((), .inr (4, false))) => (-528147 / 500000)
  | .inr (.inl ((), .inr (5, false))) => (-528147 / 500000)
  | .inr (.inl ((), .inr (6, false))) => (-128297 / 125000)
  | .inr (.inl ((), .inr (7, false))) => (-128297 / 125000)
  | .inr (.inl ((), .inr (8, false))) => (-128297 / 125000)
  | .inr (.inl ((), .inr (9, false))) => (-128297 / 125000)
  | .inr (.inl ((), .inr (10, false))) => (-128297 / 125000)
  | .inr (.inl ((), .inr (11, false))) => (-128297 / 125000)
  | _ => 0

def certificate : UpperCertificate Row ℚ where
  multiplier := multipliers
  rowCap i := ((data.linearProblem.rows i).support (multipliers i)).getD 0
  residualBound := (201067 / 434523000000000000)

def bound : ℚ := (-10464264013368518555157 / 10496192747000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : data.verifyTransportUpper certificate bound = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem payoff_pieces : ∀ h, (payout h).verifyPieces firstGrid.cell lastGrid.cell = true := by
  decide +kernel

theorem witness_gap :
    0 ≤ bound - (-DufetelleMath.Examples.ArchivedSPXPrimal.September1030.Fixings23Autocall.lowLaw.price DufetelleMath.Examples.ArchivedSPXPrimal.September1030.Fixings23Autocall.contract) ∧ bound - (-DufetelleMath.Examples.ArchivedSPXPrimal.September1030.Fixings23Autocall.lowLaw.price DufetelleMath.Examples.ArchivedSPXPrimal.September1030.Fixings23Autocall.contract) ≤ (1 / 100000 : ℚ) := by
  rw [DufetelleMath.Examples.ArchivedSPXPrimal.September1030.Fixings23Autocall.low_price]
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
  | .inl ((), .inr (.inl (⟨5, _⟩, false))) => (876590522237 / 1000000000000)
  | .inl ((), .inr (.inr (.inl ⟨4, _⟩))) => (876590522237 / 1000000000000)
  | .inl ((), .inr (.inr (.inl ⟨5, _⟩))) => (-2278914749509 / 1000000000000)
  | .inl ((), .inr (.inr (.inr ⟨0, _⟩))) => (82954390909 / 200000000000)
  | .inl ((), .inr (.inr (.inr ⟨1, _⟩))) => (-829543909091 / 1000000000000)
  | .inl ((), .inr (.inr (.inr ⟨2, _⟩))) => (82954390909 / 200000000000)
  | .inl ((), .inr (.inr (.inr ⟨6, _⟩))) => (1402324227273 / 1000000000000)
  | .inr (.inl (false, .inl (0, false))) => (1390477340909 / 1000000000000)
  | .inr (.inl (false, .inl (0, true))) => (128297 / 125000)
  | .inr (.inl (false, .inl (1, false))) => (128297 / 125000)
  | .inr (.inl (false, .inl (1, true))) => (128297 / 125000)
  | .inr (.inl (false, .inl (2, false))) => (1196823440909 / 1000000000000)
  | .inr (.inl (false, .inl (2, true))) => (236839540909 / 200000000000)
  | .inr (.inl (false, .inl (3, false))) => (236839540909 / 200000000000)
  | .inr (.inl (false, .inl (3, true))) => (288158340909 / 250000000000)
  | .inr (.inl (false, .inl (4, false))) => (288158340909 / 250000000000)
  | .inr (.inl (false, .inl (4, true))) => (1121069022727 / 1000000000000)
  | .inr (.inl (false, .inl (5, false))) => (1121069022727 / 1000000000000)
  | .inr (.inl (false, .inl (5, true))) => (544752340909 / 500000000000)
  | .inr (.inl (false, .inl (6, false))) => (544752340909 / 500000000000)
  | .inr (.inl (false, .inl (6, true))) => (1057940340909 / 1000000000000)
  | .inr (.inl (false, .inl (7, false))) => (1057940340909 / 1000000000000)
  | .inr (.inl (false, .inl (7, true))) => (128297 / 125000)
  | .inr (.inl (false, .inl (8, false))) => (128297 / 125000)
  | .inr (.inl (false, .inl (8, true))) => (128297 / 125000)
  | .inr (.inl (false, .inl (9, false))) => (128297 / 125000)
  | .inr (.inl (false, .inl (9, true))) => (128297 / 125000)
  | .inr (.inl (false, .inl (10, false))) => (128297 / 125000)
  | .inr (.inl (false, .inl (10, true))) => (128297 / 125000)
  | .inr (.inl (false, .inl (11, false))) => (128297 / 125000)
  | .inr (.inl (false, .inl (11, true))) => (128297 / 125000)
  | .inr (.inl (false, .inl (12, false))) => (128297 / 125000)
  | .inr (.inl (false, .inr (0, false))) => (-1390477340909 / 1000000000000)
  | .inr (.inl (false, .inr (0, true))) => (1402324227273 / 1000000000000)
  | .inr (.inl (false, .inr (1, false))) => (-1390477340909 / 1000000000000)
  | .inr (.inl (false, .inr (1, true))) => (1402324227273 / 1000000000000)
  | .inr (.inl (false, .inr (2, false))) => (-1390477340909 / 1000000000000)
  | .inr (.inl (false, .inr (2, true))) => (1402324227273 / 1000000000000)
  | .inr (.inl (false, .inr (3, false))) => (-1390477340909 / 1000000000000)
  | .inr (.inl (false, .inr (3, true))) => (1402324227273 / 1000000000000)
  | .inr (.inl (false, .inr (4, false))) => (-1390477340909 / 1000000000000)
  | .inr (.inl (false, .inr (4, true))) => (1402324227273 / 1000000000000)
  | .inr (.inl (false, .inr (5, false))) => (-1390477340909 / 1000000000000)
  | .inr (.inl (false, .inr (5, true))) => (1402324227273 / 1000000000000)
  | .inr (.inl (true, .inl (0, false))) => (14959 / 500000)
  | .inr (.inl (true, .inl (0, true))) => (-167397990909 / 200000000000)
  | .inr (.inl (true, .inl (1, false))) => (-167397990909 / 200000000000)
  | .inr (.inl (true, .inl (1, true))) => (-850327 / 1000000)
  | .inr (.inl (true, .inl (2, false))) => (-1020774440909 / 1000000000000)
  | .inr (.inl (true, .inl (2, true))) => (-508520034091 / 500000000000)
  | .inr (.inl (true, .inl (3, false))) => (-508520034091 / 500000000000)
  | .inr (.inl (true, .inl (3, true))) => (-128297 / 125000)
  | .inr (.inl (true, .inl (4, false))) => (-128297 / 125000)
  | .inr (.inl (true, .inl (4, true))) => (-128297 / 125000)
  | .inr (.inl (true, .inl (5, false))) => (-128297 / 125000)
  | .inr (.inl (true, .inl (5, true))) => (-128297 / 125000)
  | .inr (.inl (true, .inl (6, false))) => (-128297 / 125000)
  | .inr (.inl (true, .inl (6, true))) => (-128297 / 125000)
  | .inr (.inl (true, .inl (7, false))) => (-128297 / 125000)
  | .inr (.inl (true, .inl (7, true))) => (-128297 / 125000)
  | .inr (.inl (true, .inl (8, false))) => (-128297 / 125000)
  | .inr (.inl (true, .inl (8, true))) => (-128297 / 125000)
  | .inr (.inl (true, .inl (9, false))) => (-128297 / 125000)
  | .inr (.inl (true, .inl (9, true))) => (-128297 / 125000)
  | .inr (.inl (true, .inl (10, false))) => (-128297 / 125000)
  | .inr (.inl (true, .inl (10, true))) => (-128297 / 125000)
  | .inr (.inl (true, .inl (11, false))) => (-128297 / 125000)
  | .inr (.inl (true, .inl (11, true))) => (-128297 / 125000)
  | .inr (.inl (true, .inl (12, false))) => (-128297 / 125000)
  | .inr (.inl (true, .inr (0, false))) => (-14959 / 500000)
  | .inr (.inl (true, .inr (1, false))) => (-14959 / 500000)
  | .inr (.inl (true, .inr (2, false))) => (-14959 / 500000)
  | .inr (.inl (true, .inr (3, false))) => (-14959 / 500000)
  | .inr (.inl (true, .inr (4, false))) => (-14959 / 500000)
  | .inr (.inl (true, .inr (5, false))) => (-14959 / 500000)
  | _ => 0

def certificate : UpperCertificate Row ℚ where
  multiplier := multipliers
  rowCap i := ((data.linearProblem.rows i).support (multipliers i)).getD 0
  residualBound := (1 / 1000000000000)

def bound : ℚ := (172360984126789775251 / 10496192747000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : data.verifyTransportUpper certificate bound = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem payoff_pieces : ∀ h, (payout h).verifyPieces firstGrid.cell lastGrid.cell = true := by
  decide +kernel

theorem witness_gap :
    0 ≤ bound - (DufetelleMath.Examples.ArchivedSPXPrimal.September1030.Fixings23Autocall.pairLeft.price DufetelleMath.Examples.ArchivedSPXPrimal.September1030.Fixings23Autocall.contract - DufetelleMath.Examples.ArchivedSPXPrimal.September1030.Fixings23Autocall.pairRight.price DufetelleMath.Examples.ArchivedSPXPrimal.September1030.Fixings23Autocall.contract) ∧ bound - (DufetelleMath.Examples.ArchivedSPXPrimal.September1030.Fixings23Autocall.pairLeft.price DufetelleMath.Examples.ArchivedSPXPrimal.September1030.Fixings23Autocall.contract - DufetelleMath.Examples.ArchivedSPXPrimal.September1030.Fixings23Autocall.pairRight.price DufetelleMath.Examples.ArchivedSPXPrimal.September1030.Fixings23Autocall.contract) ≤ (1 / 100000 : ℚ) := by
  rw [DufetelleMath.Examples.ArchivedSPXPrimal.September1030.Fixings23Autocall.price_gap]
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
    (128297 / 144934),
    (197380 / 217401),
    (404629 / 434802),
    (2062621 / 2174010),
    (69083 / 72467),
    (424367 / 434802),
    (217118 / 217401),
    (148035 / 144934),
    (226987 / 217401),
    (463843 / 434802),
    (78952 / 72467),
    (483581 / 434802)]
  zero := by decide +kernel
  increasing := by unfold StrictMono; decide +kernel

def lastGrid : RationalCutGrid 13 where
  cut := ![
    0,
    (254293 / 289682),
    (645513 / 724205),
    (391220 / 434523),
    (802001 / 869046),
    (4088249 / 4345230),
    (136927 / 144841),
    (841123 / 869046),
    (430342 / 434523),
    (293415 / 289682),
    (449903 / 434523),
    (919367 / 869046),
    (156488 / 144841),
    (958489 / 869046)]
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
  | .inl ((), .inl false) => (1016507 / 1000000)
  | .inl ((), .inr (.inl (⟨3, _⟩, false))) => (52254761943 / 125000000000)
  | .inl ((), .inr (.inl (⟨4, _⟩, false))) => (801440742603 / 1000000000000)
  | .inl ((), .inr (.inl (⟨5, _⟩, true))) => (160288148521 / 1000000000000)
  | .inl ((), .inr (.inr (.inl ⟨2, _⟩))) => (52254761943 / 125000000000)
  | .inl ((), .inr (.inr (.inl ⟨3, _⟩))) => (-240432222781 / 250000000000)
  | .inl ((), .inr (.inr (.inl ⟨4, _⟩))) => (160288148521 / 1000000000000)
  | .inl ((), .inr (.inr (.inl ⟨5, _⟩))) => (-645998747193 / 1000000000000)
  | .inl ((), .inr (.inr (.inr ⟨0, _⟩))) => (4480007979359 / 1000000000000)
  | .inl ((), .inr (.inr (.inr ⟨1, _⟩))) => (-7176409417173 / 1000000000000)
  | .inl ((), .inr (.inr (.inr ⟨2, _⟩))) => (4254967911209 / 1000000000000)
  | .inl ((), .inr (.inr (.inr ⟨3, _⟩))) => (-388195180147 / 125000000000)
  | .inl ((), .inr (.inr (.inr ⟨4, _⟩))) => (225249055147 / 250000000000)
  | .inl ((), .inr (.inr (.inr ⟨6, _⟩))) => (71409097211 / 500000000000)
  | .inl ((), .inr (.inr (.inr ⟨7, _⟩))) => (125795138193 / 250000000000)
  | .inr (.inl ((), .inl (1, true))) => (60503197357 / 1000000000000)
  | .inr (.inl ((), .inl (2, false))) => (60503197357 / 1000000000000)
  | .inr (.inl ((), .inl (2, true))) => (50419331131 / 500000000000)
  | .inr (.inl ((), .inl (3, false))) => (50419331131 / 500000000000)
  | .inr (.inl ((), .inl (3, true))) => (40146468149 / 1000000000000)
  | .inr (.inl ((), .inl (4, false))) => (40146468149 / 1000000000000)
  | .inr (.inl ((), .inl (4, true))) => (17052843747 / 250000000000)
  | .inr (.inl ((), .inl (5, false))) => (17052843747 / 250000000000)
  | .inr (.inl ((), .inl (5, true))) => (37613800849 / 500000000000)
  | .inr (.inl ((), .inl (6, false))) => (37613800849 / 500000000000)
  | .inr (.inl ((), .inl (6, true))) => (40406926423 / 1000000000000)
  | .inr (.inl ((), .inl (7, false))) => (40406926423 / 1000000000000)
  | .inr (.inl ((), .inl (7, true))) => (646660139 / 25000000000)
  | .inr (.inl ((), .inl (8, false))) => (646660139 / 25000000000)
  | .inr (.inl ((), .inl (8, true))) => (11325884697 / 1000000000000)
  | .inr (.inl ((), .inl (9, false))) => (11325884697 / 1000000000000)
  | .inr (.inl ((), .inr (0, true))) => (257350348563 / 250000000000)
  | .inr (.inl ((), .inr (1, true))) => (257350348563 / 250000000000)
  | .inr (.inl ((), .inr (2, true))) => (257350348563 / 250000000000)
  | .inr (.inl ((), .inr (3, true))) => (257350348563 / 250000000000)
  | .inr (.inl ((), .inr (4, false))) => (371349176471 / 1000000000000)
  | .inr (.inl ((), .inr (4, true))) => (645998747193 / 1000000000000)
  | .inr (.inl ((), .inr (5, false))) => (371349176471 / 1000000000000)
  | .inr (.inl ((), .inr (5, true))) => (645998747193 / 1000000000000)
  | .inr (.inl ((), .inr (6, false))) => (371349176471 / 1000000000000)
  | .inr (.inl ((), .inr (6, true))) => (645998747193 / 1000000000000)
  | .inr (.inl ((), .inr (7, false))) => (1016507 / 1000000)
  | .inr (.inl ((), .inr (8, false))) => (1016507 / 1000000)
  | .inr (.inl ((), .inr (9, false))) => (1016507 / 1000000)
  | .inr (.inl ((), .inr (10, false))) => (1016507 / 1000000)
  | .inr (.inl ((), .inr (11, false))) => (1016507 / 1000000)
  | .inr (.inl ((), .inr (12, false))) => (1016507 / 1000000)
  | _ => 0

def certificate : UpperCertificate Row ℚ where
  multiplier := multipliers
  rowCap i := ((data.linearProblem.rows i).support (multipliers i)).getD 0
  residualBound := (62091 / 144841000000000000)

def bound : ℚ := (10607817364192984447787 / 10496192747000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : data.verifyTransportUpper certificate bound = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem payoff_pieces : ∀ h, (payout h).verifyPieces firstGrid.cell lastGrid.cell = true := by
  decide +kernel

theorem witness_gap :
    0 ≤ bound - (DufetelleMath.Examples.ArchivedSPXPrimal.September1030.Fixings23Memory.highLaw.price DufetelleMath.Examples.ArchivedSPXPrimal.September1030.Fixings23Memory.contract) ∧ bound - (DufetelleMath.Examples.ArchivedSPXPrimal.September1030.Fixings23Memory.highLaw.price DufetelleMath.Examples.ArchivedSPXPrimal.September1030.Fixings23Memory.contract) ≤ (1 / 100000 : ℚ) := by
  rw [DufetelleMath.Examples.ArchivedSPXPrimal.September1030.Fixings23Memory.high_price]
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
  | .inl ((), .inl false) => (-1016507 / 1000000)
  | .inl ((), .inr (.inl (⟨5, _⟩, true))) => (1304406000001 / 1000000000000)
  | .inl ((), .inr (.inl (⟨6, _⟩, false))) => (451400607103 / 500000000000)
  | .inl ((), .inr (.inr (.inl ⟨3, _⟩))) => (-1304406000001 / 1000000000000)
  | .inl ((), .inr (.inr (.inl ⟨4, _⟩))) => (2207207214207 / 1000000000000)
  | .inl ((), .inr (.inr (.inl ⟨5, _⟩))) => (-451400607103 / 500000000000)
  | .inl ((), .inr (.inr (.inr ⟨1, _⟩))) => (-1481328409091 / 500000000000)
  | .inl ((), .inr (.inr (.inr ⟨2, _⟩))) => (3950209090909 / 1000000000000)
  | .inl ((), .inr (.inr (.inr ⟨3, _⟩))) => (-1303568999999 / 1000000000000)
  | .inl ((), .inr (.inr (.inr ⟨4, _⟩))) => (1303568999999 / 1000000000000)
  | .inr (.inl ((), .inl (0, false))) => (2014783 / 2000000)
  | .inr (.inl ((), .inl (0, true))) => (70241772727 / 500000000000)
  | .inr (.inl ((), .inl (1, false))) => (70241772727 / 500000000000)
  | .inr (.inl ((), .inl (1, true))) => (254293 / 2000000)
  | .inr (.inl ((), .inl (2, false))) => (58683 / 2000000)
  | .inr (.inl ((), .inl (2, true))) => (58683 / 2000000)
  | .inr (.inl ((), .inl (3, false))) => (58683 / 2000000)
  | .inr (.inl ((), .inl (3, true))) => (58683 / 2000000)
  | .inr (.inl ((), .inl (4, false))) => (58683 / 2000000)
  | .inr (.inl ((), .inl (4, true))) => (58683 / 2000000)
  | .inr (.inl ((), .inl (5, true))) => (58683 / 2000000)
  | .inr (.inl ((), .inl (6, false))) => (58683 / 2000000)
  | .inr (.inl ((), .inr (0, false))) => (-2014783 / 2000000)
  | .inr (.inl ((), .inr (1, false))) => (-2014783 / 2000000)
  | .inr (.inl ((), .inr (2, false))) => (-2014783 / 2000000)
  | .inr (.inl ((), .inr (3, false))) => (-2014783 / 2000000)
  | .inr (.inl ((), .inr (4, false))) => (-2014783 / 2000000)
  | .inr (.inl ((), .inr (5, false))) => (-2073997 / 2000000)
  | .inr (.inl ((), .inr (6, false))) => (-2073997 / 2000000)
  | .inr (.inl ((), .inr (7, false))) => (-1016507 / 1000000)
  | .inr (.inl ((), .inr (8, false))) => (-1016507 / 1000000)
  | .inr (.inl ((), .inr (9, false))) => (-1016507 / 1000000)
  | .inr (.inl ((), .inr (10, false))) => (-1016507 / 1000000)
  | .inr (.inl ((), .inr (11, false))) => (-1016507 / 1000000)
  | .inr (.inl ((), .inr (12, false))) => (-1016507 / 1000000)
  | _ => 0

def certificate : UpperCertificate Row ℚ where
  multiplier := multipliers
  rowCap i := ((data.linearProblem.rows i).support (multipliers i)).getD 0
  residualBound := (3 / 5500000000000)

def bound : ℚ := (-113322490581003888070283 / 115458120217000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : data.verifyTransportUpper certificate bound = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem payoff_pieces : ∀ h, (payout h).verifyPieces firstGrid.cell lastGrid.cell = true := by
  decide +kernel

theorem witness_gap :
    0 ≤ bound - (-DufetelleMath.Examples.ArchivedSPXPrimal.September1030.Fixings23Memory.lowLaw.price DufetelleMath.Examples.ArchivedSPXPrimal.September1030.Fixings23Memory.contract) ∧ bound - (-DufetelleMath.Examples.ArchivedSPXPrimal.September1030.Fixings23Memory.lowLaw.price DufetelleMath.Examples.ArchivedSPXPrimal.September1030.Fixings23Memory.contract) ≤ (1 / 100000 : ℚ) := by
  rw [DufetelleMath.Examples.ArchivedSPXPrimal.September1030.Fixings23Memory.low_price]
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
  | .inl ((), .inl false) => (78149319 / 500000000000)
  | .inl ((), .inr (.inl (⟨4, _⟩, false))) => (303630317123 / 1000000000000)
  | .inl ((), .inr (.inl (⟨5, _⟩, true))) => (2429042537 / 40000000000)
  | .inl ((), .inr (.inl (⟨6, _⟩, false))) => (154774501561 / 250000000000)
  | .inl ((), .inr (.inr (.inl ⟨3, _⟩))) => (-91089095137 / 250000000000)
  | .inl ((), .inr (.inr (.inl ⟨4, _⟩))) => (679824069669 / 1000000000000)
  | .inl ((), .inr (.inr (.inl ⟨5, _⟩))) => (-804749505061 / 500000000000)
  | .inl ((), .inr (.inr (.inl ⟨10, _⟩))) => (-16868350951 / 1000000000000)
  | .inl ((), .inr (.inr (.inr ⟨0, _⟩))) => (12933895969 / 40000000000)
  | .inl ((), .inr (.inr (.inr ⟨1, _⟩))) => (-19038862667 / 62500000000)
  | .inl ((), .inr (.inr (.inr ⟨2, _⟩))) => (150886535761 / 500000000000)
  | .inl ((), .inr (.inr (.inr ⟨3, _⟩))) => (-404840422831 / 1000000000000)
  | .inl ((), .inr (.inr (.inr ⟨4, _⟩))) => (13494680761 / 200000000000)
  | .inl ((), .inr (.inr (.inr ⟨5, _⟩))) => (160249334037 / 500000000000)
  | .inl ((), .inr (.inr (.inr ⟨6, _⟩))) => (990401003877 / 1000000000000)
  | .inl ((), .inr (.inr (.inr ⟨10, _⟩))) => (16868350951 / 1000000000000)
  | .inr (.inl (false, .inl (0, false))) => (650176332953 / 500000000000)
  | .inr (.inl (false, .inl (0, true))) => (1016507 / 1000000)
  | .inr (.inl (false, .inl (1, false))) => (1016507 / 1000000)
  | .inr (.inl (false, .inl (1, true))) => (1016507 / 1000000)
  | .inr (.inl (false, .inl (2, false))) => (1109945143601 / 1000000000000)
  | .inr (.inl (false, .inl (2, true))) => (54931407503 / 50000000000)
  | .inr (.inl (false, .inl (3, false))) => (54931407503 / 50000000000)
  | .inr (.inl (false, .inl (3, true))) => (67270976253 / 62500000000)
  | .inr (.inl (false, .inl (4, false))) => (67270976253 / 62500000000)
  | .inr (.inl (false, .inl (4, true))) => (1058501596039 / 1000000000000)
  | .inr (.inl (false, .inl (5, false))) => (1103713836807 / 1000000000000)
  | .inr (.inl (false, .inl (5, true))) => (1099331267363 / 1000000000000)
  | .inr (.inl (false, .inl (6, false))) => (1097812536189 / 1000000000000)
  | .inr (.inl (false, .inl (6, true))) => (1068306033101 / 1000000000000)
  | .inr (.inl (false, .inl (7, false))) => (1068306033101 / 1000000000000)
  | .inr (.inl (false, .inl (7, true))) => (259699882503 / 250000000000)
  | .inr (.inl (false, .inl (8, false))) => (259699882503 / 250000000000)
  | .inr (.inl (false, .inl (8, true))) => (1016507 / 1000000)
  | .inr (.inl (false, .inl (9, false))) => (1016507 / 1000000)
  | .inr (.inl (false, .inl (9, true))) => (1016507 / 1000000)
  | .inr (.inl (false, .inl (10, false))) => (1016507 / 1000000)
  | .inr (.inl (false, .inl (10, true))) => (1016507 / 1000000)
  | .inr (.inl (false, .inl (11, false))) => (1016507 / 1000000)
  | .inr (.inl (false, .inl (11, true))) => (1016507 / 1000000)
  | .inr (.inl (false, .inl (12, false))) => (1016507 / 1000000)
  | .inr (.inl (false, .inl (12, true))) => (1016507 / 1000000)
  | .inr (.inl (false, .inl (13, false))) => (1016507 / 1000000)
  | .inr (.inl (false, .inr (0, false))) => (-650176332953 / 500000000000)
  | .inr (.inl (false, .inr (0, true))) => (81931229497 / 62500000000)
  | .inr (.inl (false, .inr (1, false))) => (-650176332953 / 500000000000)
  | .inr (.inl (false, .inr (1, true))) => (81931229497 / 62500000000)
  | .inr (.inl (false, .inr (2, false))) => (-650176332953 / 500000000000)
  | .inr (.inl (false, .inr (2, true))) => (81931229497 / 62500000000)
  | .inr (.inl (false, .inr (3, false))) => (-650176332953 / 500000000000)
  | .inr (.inl (false, .inr (3, true))) => (81931229497 / 62500000000)
  | .inr (.inl (false, .inr (4, false))) => (-491336175271 / 500000000000)
  | .inr (.inl (false, .inr (4, true))) => (990401003877 / 1000000000000)
  | .inr (.inl (false, .inr (5, false))) => (-491336175271 / 500000000000)
  | .inr (.inl (false, .inr (5, true))) => (990401003877 / 1000000000000)
  | .inr (.inl (false, .inr (6, false))) => (-491336175271 / 500000000000)
  | .inr (.inl (false, .inr (6, true))) => (990401003877 / 1000000000000)
  | .inr (.inl (false, .inr (12, false))) => (78149319 / 500000000000)
  | .inr (.inl (true, .inl (0, false))) => (9488956881 / 1000000000000)
  | .inr (.inl (true, .inl (0, true))) => (-26794343677 / 31250000000)
  | .inr (.inl (true, .inl (1, false))) => (-26794343677 / 31250000000)
  | .inr (.inl (true, .inl (1, true))) => (-870756043119 / 1000000000000)
  | .inr (.inl (true, .inl (2, false))) => (-6026213667 / 6250000000)
  | .inr (.inl (true, .inl (2, true))) => (-192353711363 / 200000000000)
  | .inr (.inl (true, .inl (3, false))) => (-192353711363 / 200000000000)
  | .inr (.inl (true, .inl (3, true))) => (-968561043119 / 1000000000000)
  | .inr (.inl (true, .inl (4, false))) => (-968561043119 / 1000000000000)
  | .inr (.inl (true, .inl (4, true))) => (-968561043119 / 1000000000000)
  | .inr (.inl (true, .inl (5, false))) => (-1013773283887 / 1000000000000)
  | .inr (.inl (true, .inl (5, true))) => (-506924610223 / 500000000000)
  | .inr (.inl (true, .inl (6, false))) => (-506924610223 / 500000000000)
  | .inr (.inl (true, .inl (6, true))) => (-1014228903239 / 1000000000000)
  | .inr (.inl (true, .inl (7, false))) => (-1014228903239 / 1000000000000)
  | .inr (.inl (true, .inl (7, true))) => (-1014608586033 / 1000000000000)
  | .inr (.inl (true, .inl (8, false))) => (-1014608586033 / 1000000000000)
  | .inr (.inl (true, .inl (8, true))) => (-507494134413 / 500000000000)
  | .inr (.inl (true, .inl (9, false))) => (-507494134413 / 500000000000)
  | .inr (.inl (true, .inl (9, true))) => (-50768397581 / 50000000000)
  | .inr (.inl (true, .inl (10, false))) => (-50768397581 / 50000000000)
  | .inr (.inl (true, .inl (10, true))) => (-1015747634413 / 1000000000000)
  | .inr (.inl (true, .inl (11, false))) => (-1015747634413 / 1000000000000)
  | .inr (.inl (true, .inl (11, true))) => (-1016127317207 / 1000000000000)
  | .inr (.inl (true, .inl (12, false))) => (-1016127317207 / 1000000000000)
  | .inr (.inl (true, .inl (12, true))) => (-1016507 / 1000000)
  | .inr (.inl (true, .inl (13, false))) => (-1016507 / 1000000)
  | .inr (.inl (true, .inr (0, false))) => (-9488956881 / 1000000000000)
  | .inr (.inl (true, .inr (1, false))) => (-9488956881 / 1000000000000)
  | .inr (.inl (true, .inr (2, false))) => (-9488956881 / 1000000000000)
  | .inr (.inl (true, .inr (3, false))) => (-9488956881 / 1000000000000)
  | .inr (.inl (true, .inr (4, false))) => (-39095956881 / 1000000000000)
  | .inr (.inl (true, .inr (4, true))) => (16868350951 / 1000000000000)
  | .inr (.inl (true, .inr (5, false))) => (-39095956881 / 1000000000000)
  | .inr (.inl (true, .inr (5, true))) => (16868350951 / 1000000000000)
  | .inr (.inl (true, .inr (6, false))) => (-39095956881 / 1000000000000)
  | .inr (.inl (true, .inr (6, true))) => (16868350951 / 1000000000000)
  | .inr (.inl (true, .inr (7, false))) => (-18604456881 / 1000000000000)
  | .inr (.inl (true, .inr (7, true))) => (16868350951 / 1000000000000)
  | .inr (.inl (true, .inr (8, false))) => (-18604456881 / 1000000000000)
  | .inr (.inl (true, .inr (8, true))) => (16868350951 / 1000000000000)
  | .inr (.inl (true, .inr (9, false))) => (-18604456881 / 1000000000000)
  | .inr (.inl (true, .inr (9, true))) => (16868350951 / 1000000000000)
  | .inr (.inl (true, .inr (10, false))) => (-18604456881 / 1000000000000)
  | .inr (.inl (true, .inr (10, true))) => (16868350951 / 1000000000000)
  | .inr (.inl (true, .inr (11, false))) => (-18604456881 / 1000000000000)
  | .inr (.inl (true, .inr (11, true))) => (16868350951 / 1000000000000)
  | _ => 0

def certificate : UpperCertificate Row ℚ where
  multiplier := multipliers
  rowCap i := ((data.linearProblem.rows i).support (multipliers i)).getD 0
  residualBound := (149927 / 217401000000000000)

def bound : ℚ := (253478949883801946267 / 15744289120500000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem accepted : data.verifyTransportUpper certificate bound = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem payoff_pieces : ∀ h, (payout h).verifyPieces firstGrid.cell lastGrid.cell = true := by
  decide +kernel

theorem witness_gap :
    0 ≤ bound - (DufetelleMath.Examples.ArchivedSPXPrimal.September1030.Fixings23Memory.pairLeft.price DufetelleMath.Examples.ArchivedSPXPrimal.September1030.Fixings23Memory.contract - DufetelleMath.Examples.ArchivedSPXPrimal.September1030.Fixings23Memory.pairRight.price DufetelleMath.Examples.ArchivedSPXPrimal.September1030.Fixings23Memory.contract) ∧ bound - (DufetelleMath.Examples.ArchivedSPXPrimal.September1030.Fixings23Memory.pairLeft.price DufetelleMath.Examples.ArchivedSPXPrimal.September1030.Fixings23Memory.contract - DufetelleMath.Examples.ArchivedSPXPrimal.September1030.Fixings23Memory.pairRight.price DufetelleMath.Examples.ArchivedSPXPrimal.September1030.Fixings23Memory.contract) ≤ (1 / 100000 : ℚ) := by
  rw [DufetelleMath.Examples.ArchivedSPXPrimal.September1030.Fixings23Memory.price_gap]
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

end DufetelleMath.Examples.ArchivedSPXDual.September1030
