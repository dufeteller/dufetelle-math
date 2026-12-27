/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.EntropyExamples
import LSV.TimeEntropy
import LSV.WholeSpaceSources
import LSV.WeakEntropyIdentification
import LSV.UnboundedMixedFluxConvergence
import LSV.SameFluxWeakIdentification
import LSV.ActualFactorLawUniformBudgets
import LSV.ActualLocalEntropySource
import LSV.GlobalEntropyWithTerminalTrace
import LSV.ActualDensityFactorDissipation
import LSV.OriginalScalarScoreBudget
import LSV.OriginalScalarRegularization
import LSV.OriginalScalarH1Family
import LSV.OriginalScalarH2Family
import LSV.OriginalScalarContinuousJetFamily
import LSV.OriginalNonlinearGridScores
import LSV.ScalarNormalizedCharacteristicSteps
import LSV.ScalarApproximationStability
import LSV.ScalarEulerOccupationL2
import LSV.ScalarEulerParametrixDensity
import LSV.ScalarLipschitzRepresentativeWeakDerivatives
import LSV.Classical.ActualEntropyEntryAssembly
import LSV.LocalizedLocalDriverContinuousIntegral
import LSV.CommonMarginalCenteredDerivative
import LSV.LocalizedBrownianReconstruction
import LSV.Classical.OriginalLocalizedMartingaleApproximations
import LSV.Classical.OriginalLocalizedSDEApproximations
import LSV.Classical.OriginalLocalizedWeakSolutions
import LSV.Classical.OriginalLocalizedKilledApproximations
import LSV.Classical.WholeSpaceGaussianStrongContinuity
import LSV.Classical.WholeSpaceGaussianEulerExteriorInflow
import LSV.Classical.WholeSpaceGaussianEulerKernelDensity
import LSV.Classical.WholeSpaceGaussianKilledSubsequence
import LSV.PlanarTruncatedDiffusionIntegral
import LSV.LocalizedStoppedIntegralApproximation
import LSV.Classical.WholeSpaceGaussianStochasticResidual
import LSV.Classical.OriginalGlobalPathLaw
import LSV.ConditionalVarianceMultiplier
import LSV.MainTheorems.CalibratedWeakExistence
import LSV.MainTheorems.HestonCalibratedWeakExistence
import LSV.PositiveFactor
import LSV.Calibration.FluxEstimates
import LSV.Interval.GeneralTheorem

/-!
# Local stochastic volatility

The broad entry point for the analytic and probabilistic LSV development.
Use the domain entry points in `LSV.MainTheorems`, `LSV.Scalar`,
`LSV.Interval.GeneralTheorem`, `LSV.Periodic`, `LSV.Calibration`, `LSV.Analysis` and `LSV.Time`
when a more focused import is sufficient.
-/
