/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.Comparison.AffineTail
import LSV.Calibration.Comparison.ApproximateReference
import LSV.Calibration.Comparison.BlowUp
import LSV.Calibration.Comparison.BoundaryDiffusion
import LSV.Calibration.Comparison.Coercivity
import LSV.Calibration.Comparison.CriticalWeight
import LSV.Calibration.Comparison.CriticalProxy
import LSV.Calibration.Comparison.EntropySplit
import LSV.Calibration.Comparison.EulerBoundary
import LSV.Calibration.Comparison.ExponentialTails
import LSV.Calibration.Comparison.FluxStability
import LSV.Calibration.Comparison.FluxVariation
import LSV.Calibration.Comparison.FactorResolvent
import LSV.Calibration.Comparison.Frequency
import LSV.Calibration.Comparison.Fredholm
import LSV.Calibration.Comparison.ForcedEnergy
import LSV.Calibration.Comparison.HeatPotential
import LSV.Calibration.Comparison.InitialTrace
import LSV.Calibration.Comparison.LawComparison
import LSV.Calibration.Comparison.LevelCorrection
import LSV.Calibration.Comparison.LevelMetric
import LSV.Calibration.Comparison.LogCorrelation
import LSV.Calibration.Comparison.LogLevel
import LSV.Calibration.Comparison.LogVariance
import LSV.Calibration.Comparison.MovingCorrelation
import LSV.Calibration.Comparison.MovingPriceWeight
import LSV.Calibration.Comparison.MomentObstruction
import LSV.Calibration.Comparison.OneSidedTail
import LSV.Calibration.Comparison.ParabolicMetric
import LSV.Calibration.Comparison.PastPotential
import LSV.Calibration.Comparison.PointCumulative
import LSV.Calibration.Comparison.PowerTail
import LSV.Calibration.Comparison.PriceFeedback
import LSV.Calibration.Comparison.ProfilePerturbation
import LSV.Calibration.Comparison.PrimitivePairing
import LSV.Calibration.Comparison.RadialComparison
import LSV.Calibration.Comparison.RadonNikodym
import LSV.Calibration.Comparison.RankOne
import LSV.Calibration.Comparison.ReferenceMetric
import LSV.Calibration.Comparison.SpectralEnergy
import LSV.Calibration.Comparison.SplitPrice
import LSV.Calibration.Comparison.StationaryDissipation
import LSV.Calibration.Comparison.TailCDF
import LSV.Calibration.Comparison.TailIdentity
import LSV.Calibration.Comparison.SymmetricTail
import LSV.Calibration.Comparison.ThreeLevel
import LSV.Calibration.Comparison.ThreeLevelMetric
import LSV.Calibration.Comparison.TotalVariation
import LSV.Calibration.Comparison.TransportProxy
import LSV.Calibration.Comparison.UnboundedLevel
import LSV.Calibration.Comparison.V5Flux
import LSV.Calibration.Comparison.VariableDiffusion

/-! Comparison of calibrated laws, local coercivity and conditional initial estimates.
The scope and separate analytical inputs are described in `docs/FLUX_COMPARISON.md`. -/
