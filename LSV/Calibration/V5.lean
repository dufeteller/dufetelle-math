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
The scalar score estimate currently uses a second derivative in price.
The price-first rotation requires only pointwise strict correlation.
See docs/CALIBRATION_V5.md for the precise scope of each declaration.
-/
