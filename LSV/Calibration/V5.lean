/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.V5.ModelDates
import LSV.Calibration.V5.JacobiTheorem
import LSV.Calibration.V5.JacobiDrivers
import LSV.Calibration.V5.BergomiTheorem
import LSV.Calibration.V5.BergomiGaussian
import LSV.Calibration.V5.MeanVariance
import LSV.Calibration.V5.ReciprocalCIR
import LSV.Calibration.V5.ThreeHalvesTheorem
import LSV.Calibration.V5.ThreeHalvesDensity
import LSV.Calibration.V5.ThreeHalvesTable
import LSV.Calibration.V5.SABRTheorem
import LSV.Calibration.V5.CallPrices
import LSV.Calibration.V5.Obstructions
import LSV.Calibration.V5.ExampleStrong
import LSV.Calibration.V5.MultiplicativeTheorem
import LSV.Calibration.V5.Theorem
import LSV.Calibration.V5.Analysis
import LSV.Calibration.V5.LocalExistence
import LSV.Calibration.V5.ScoredCoupling
import LSV.Calibration.V5.PowerEvolution
import LSV.Calibration.V5.Physical
import LSV.Calibration.V5.WeakSolution
import LSV.Calibration.V5.Selection
import LSV.Calibration.V5.StrongSolution
import LSV.Calibration.V5.JointDensity
import LSV.Calibration.V5.Scalar
import LSV.Calibration.V5.LogLimit
import LSV.Calibration.V5.Existence

/-!
# LSV calibration with relative variance and a variable correlation gap

The finite-rank construction, path law and Sobolev estimates use the V5 data.
The scalar score estimate uses spatial Lipschitz continuity under (H).
The price-first rotation requires only pointwise strict correlation.
See docs/CALIBRATION_V5.md for the precise scope of each declaration.
-/
