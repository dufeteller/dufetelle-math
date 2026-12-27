/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.SmallBall
import LSV.Calibration.CIR.EdgeLimit
import LSV.Calibration.CIR.Global
import LSV.Calibration.CIR.Plain
import LSV.Calibration.CIR.WeightedGrowth
import LSV.Calibration.CIR.WeightedSource
import LSV.Calibration.CIR.PriceSquare
import LSV.Calibration.CIR.Curvature
import LSV.Calibration.CIR.EnergyIdentity
import LSV.Calibration.CIR.PlainBarrier
import LSV.Calibration.CIR.WeightedBarrier
import LSV.Calibration.CIR.TimePrice
import LSV.Calibration.CIR.MeanCost
import LSV.Calibration.CIR.WeightedUniform
import LSV.Calibration.CIR.PlainUniform
import LSV.Calibration.CIR.LowMass
import LSV.Calibration.CIR.StripTranslation
import LSV.Calibration.CIR.LimitCurve
import LSV.Calibration.CIR.Equation
import LSV.Calibration.CIR.WeakExistence
import LSV.Calibration.CIR.WeakEnergy
import LSV.Calibration.CIR.Realization
import LSV.Calibration.CIR.Criterion
import LSV.Calibration.CIR.SmoothProbe
import LSV.Calibration.CIR.RootConvergence
import LSV.Calibration.CIR.Residual
import LSV.Calibration.CIR.RelativeProfile
import LSV.Calibration.CIR.FisherUniform
import LSV.Calibration.CIR.StrongSecond
import LSV.Calibration.CIR.Corollary
import LSV.Calibration.CIR.StrongFlux
import LSV.Calibration.CIR.TaylorBands
import LSV.Calibration.CIR.StrongHolder
import LSV.Calibration.CIR.WaveObstruction
import LSV.Calibration.CIR.LayerObstruction
import LSV.Calibration.CIR.CouplingTheorem
import LSV.Calibration.CIR.DynamicReduction
import LSV.Calibration.CIR.ChainLog
import LSV.Calibration.CIR.LogFamily
import LSV.Calibration.CIR.SignedInequality
import LSV.Calibration.CIR.QuadraticConstruction
import LSV.Calibration.CIR.DynamicSeparation
import LSV.Calibration.CIR.DynamicTelescope
import LSV.Calibration.CIR.DynamicDensity
import LSV.Calibration.CIR.DynamicEstimates
import LSV.Calibration.CIR.DynamicEight
import LSV.Calibration.CIR.DynamicEquations
import LSV.Calibration.CIR.DynamicIncrement
import LSV.Calibration.CIR.DynamicEnergy
import LSV.Calibration.CIR.InteriorEnergy
import LSV.Calibration.CIR.FamilyCalibration
import LSV.Calibration.CIR.FamilyMarginal
import LSV.Calibration.CIR.FamilyEnergy
import LSV.Calibration.CIR.TheoremFour
import LSV.Calibration.CIR.TheoremDispersion
import LSV.Calibration.CIR.FixedExistence
import LSV.Calibration.CIR.CurveWeightedCriteria
import LSV.Calibration.CIR.LinearFamily
import LSV.Calibration.CIR.DirectCriterion
import LSV.Calibration.CIR.LoadingBracket
import LSV.Calibration.CIR.GainBudget
import LSV.Calibration.CIR.LogLemmaFive
import LSV.Calibration.CIR.FluxAllScales
import LSV.Calibration.CIR.FluxTranslation
import LSV.Calibration.CIR.DensityCover
import LSV.Calibration.CIR.InteriorHigh
import LSV.Calibration.CIR.DualBudget
import LSV.Calibration.CIR.DualWindow
import LSV.Calibration.CIR.InteriorLp
import LSV.Calibration.CIR.GainScales
import LSV.Calibration.CIR.GainThreshold
import LSV.Calibration.CIR.HolderObstruction
import LSV.Calibration.CIR.MomentTelescope
import LSV.Calibration.CIR.LocalisedPair
import LSV.Calibration.CIR.LocalisedTime
import LSV.Calibration.CIR.LocalisedFlux
import LSV.Calibration.CIR.LocalisedSourceBudget
import LSV.Calibration.CIR.ManyCalibration
import LSV.Calibration.CIR.HomogeneousChain
import LSV.Calibration.CIR.MassEvolution
import LSV.Calibration.CIR.MassPairing
import LSV.Calibration.CIR.MassExistence
import LSV.Calibration.CIR.FirstLimit
import LSV.Calibration.CIR.FirstApproximation
import LSV.Calibration.CIR.RigidityState
import LSV.Calibration.CIR.YoungLimit
import LSV.Calibration.CIR.YoungRigidity
import LSV.Calibration.CIR.YoungCriterion
import LSV.Calibration.CIR.ProjectionLimit
import LSV.Calibration.CIR.CompensationCompact
import LSV.Calibration.CIR.CenteredIdentity
import LSV.Calibration.CIR.JointExistence
import LSV.Calibration.CIR.JointPaths
import LSV.Calibration.CIR.InteriorEstimate
import LSV.Calibration.CIR.InteriorSpatial
import LSV.Calibration.CIR.FirstDensity

/-!
# LSV calibration with a CIR factor on the closed half-line

The factor equation, trace obstruction and compensated mass estimates
are independent of any strict Feller inequality. See docs/CALIBRATION_CIR.md.
-/
