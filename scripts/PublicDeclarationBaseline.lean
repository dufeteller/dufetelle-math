/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import VerificationImports

open Lean Elab Command

-- Macro-generated binder names carry their source module in a hygiene scope.
-- Translate only that module component when checking a relocated interface
-- against its historical fingerprint. Keep every user name and binder kind.
private def historicalModule (origin : Name) : Name :=
  match origin with
  | `Foundations.Analysis.VolterraComparison => `LSV.ScalarVolterraUniqueness
  | `Foundations.Analysis.AbsolutelyContinuousExp => `LSV.AbsolutelyContinuousExp
  | `Foundations.Analysis.EntropyEntryAC => `LSV.EntropyEntryAC
  | `Foundations.Analysis.EntropyEntryBV => `LSV.EntropyEntryBV
  | `Foundations.Analysis.BVIntervalIntegrability => `LSV.BVIntervalIntegrability
  | `Foundations.Analysis.BVEntropyMeasureInequality => `LSV.BVEntropyMeasureInequality
  | `Foundations.Analysis.BVEntropyEnergyEntry => `LSV.BVEntropyEnergyEntry
  | `Foundations.Analysis.CompactFiniteApproximation => `LSV.CompactFiniteApproximation
  | `Foundations.Analysis.BVEndpointTraces => `LSV.BVEntropyEndpointTraces
  | `Foundations.Analysis.RiccatiComparison => `LSV.RiccatiUniformEntry
  | `Foundations.Analysis.PlanarWeakTests => `LSV.SmoothWeakDerivative
  | `Foundations.Analysis.AERealDivision => `LSV.NonlinearSources
  | `Foundations.Analysis.PlanarMollifier => `LSV.MollifierApproximation
  | `Foundations.Analysis.PlanarWeakMollification => `LSV.WeakMollification
  | `Foundations.Analysis.RootRegularization => `LSV.RootRegularization
  | `Foundations.Analysis.RootWeakLimit => `LSV.RootWeakLimit
  | `Foundations.Analysis.SmoothRootChain => `LSV.SmoothRootChain
  | `Foundations.Analysis.RootGradientMoments => `LSV.RootGradientMoments
  | `Foundations.Analysis.RegularizedCompositionLimits => `LSV.RegularizedCompositionLimits
  | `Foundations.Analysis.WeakRootComposition => `LSV.WeakRootComposition
  | `Foundations.Analysis.WeakDensityZeroSet => `LSV.WeakDensityZeroSet
  | `Foundations.Analysis.PlanarWeakRootChain => `LSV.ClosedWeakRootChain
  | `Foundations.Analysis.WeakScalarComposition => `LSV.WeakScalarComposition
  | `Foundations.Analysis.WeakDominatedTransfer => `LSV.WeakDominatedTransfer
  | `Foundations.Analysis.WeakSquareProduct => `LSV.WeakSquareProduct
  | `Foundations.Analysis.WeakTruncation => `LSV.WeakTruncation
  | `Foundations.Analysis.WeakProductRule => `LSV.WeakProductRule
  | `Foundations.Analysis.WeakInverseQuotient => `LSV.WeakInverseQuotient
  | `Foundations.Analysis.WeakMarginalDerivative => `LSV.WeakMarginalDerivative
  | `Foundations.Analysis.QuadraticDissipation => `LSV.WeakDissipation
  | `Foundations.MeasureTheory.PositiveMoments => `LSV.ProbabilityVarianceMoments
  | `Foundations.MeasureTheory.NormalizedRatioMoments => `LSV.ProbabilityCalibratedRatioMoments
  | `Foundations.MeasureTheory.CalibratedFluxConvergence => `LSV.CalibratedFluxConvergence
  | `Foundations.MeasureTheory.CalibratedMass => `LSV.CalibratedMass
  | `Foundations.MeasureTheory.MarginalConvergence => `LSV.MarginalConvergence
  | `Foundations.MeasureTheory.NonnegativeL1Convergence => `LSV.MollifierApproximation
  | `Foundations.MeasureTheory.MixedDensityConvergence => `LSV.MixedFluxConvergence
  | `Foundations.MeasureTheory.StrongWeightedProducts => `LSV.StrongWeightedProducts
  | `Foundations.MeasureTheory.UnboundedMixedDensityConvergence => `LSV.UnboundedMixedFluxConvergence
  | `Foundations.MeasureTheory.BorelCompletedCalibration => `LSV.BorelCompletedCalibration
  | `Foundations.MeasureTheory.GlobalL1Exhaustion => `LSV.GlobalL1Exhaustion
  | `Foundations.MeasureTheory.EntropyTails => `LSV.SpatialEntropyTails
  | `Foundations.MeasureTheory.GlobalEntropyConvergence => `LSV.GlobalEntropyConvergence
  | `Foundations.MeasureTheory.EntropyVitali => `LSV.EntropyVitali
  | `Foundations.MeasureTheory.LpDuality.SignedMeasure => `LSV.LpFunctionalSignedMeasure
  | `Foundations.MeasureTheory.LpDuality.BoundedRepresentation => `LSV.LpFunctionalBoundedRepresentation
  | `Foundations.MeasureTheory.LpDuality.DualPower => `LSV.LpFunctionalDualPower
  | `Foundations.MeasureTheory.LpDuality.FiniteMeasure => `LSV.LpFunctionalRepresentation
  | `Foundations.MeasureTheory.LpDuality.ZeroExtension => `LSV.LpZeroExtension
  | `Foundations.MeasureTheory.LpDuality.LocalCompatibility => `LSV.LpFunctionalLocalCompatibility
  | `Foundations.MeasureTheory.LpDuality.DensityGluing => `LSV.LpLocalDensityGluing
  | `Foundations.MeasureTheory.LpDuality.Global => `LSV.LpFunctionalGlobalRepresentation
  | `Foundations.MeasureTheory.BoundedMultiplier => `LSV.NonlinearSources
  | `Foundations.MeasureTheory.WeightedProducts => `LSV.WeightedProducts
  | `Foundations.MeasureTheory.PowerIntegrability => `LSV.WeightedHolderBudgets
  | `Foundations.MeasureTheory.DensityRoots => `LSV.DensityRootStrongConvergence
  | `Foundations.Probability.ContinuousPathGridCompactness => `LSV.ContinuousPathGridCompactness
  | `Foundations.Probability.ContinuousPathTightness => `LSV.ContinuousPathMomentTightness
  | `Foundations.Probability.Tightness => `LSV.TightnessUniformApproximation
  | `Foundations.Probability.SupermartingaleExpectation => `LSV.SupermartingaleConstantExpectation
  | `Foundations.Probability.MartingaleMaximal => `LSV.ContinuousMartingaleMaximal
  | `Foundations.Probability.DoobL2Finite => `LSV.DoobL2Finite
  | `Foundations.Probability.DoobL2Continuous => `LSV.DoobL2Continuous
  | `LSV.Probability.LevyCharacterization => `LSV.LocalizedLevyCharacterization
  | `Foundations.Probability.FiniteIncrementReconstruction => `LSV.FiniteIncrementReconstruction
  | `Foundations.Probability.MartingaleQuadraticIncrement => `LSV.MartingaleQuadraticIncrement
  | `Foundations.Probability.QuadraticPartitionOrthogonality => `LSV.QuadraticPartitionOrthogonality
  | `Foundations.Probability.RelativeCompletion => `LSV.RelativeCompletedFiltration
  | `Foundations.Analysis.WeightedDerivativeStrongLimit => `LSV.WeightedDerivativeStrongLimit
  | `Foundations.Analysis.WeightedDistribution => `LSV.WeightedDistribution
  | `Foundations.Analysis.WeightedWeakDerivative => `LSV.WeightedWeakDerivative
  | `Foundations.MeasureTheory.QuadraticTesting => `LSV.WeakEntropyLimit
  | `Foundations.MeasureTheory.ProductAlmostEverywhere => `LSV.AEProductEquality
  | `Foundations.MeasureTheory.DensityIdentification => `LSV.DensityMapIdentification
  | `Foundations.MeasureTheory.FiniteWeightedL1Bound => `LSV.FiniteWeightedL1Bound
  | `Foundations.MeasureTheory.FiniteWeightedL1Error => `LSV.FiniteWeightedL1Error
  | `Foundations.MeasureTheory.IntervalAverageDifferentiation => `LSV.IntervalAverageDifferentiation
  | `Foundations.MeasureTheory.SpaceTimeL2Translations => `LSV.SpaceTimeL2Translations
  | `Foundations.MeasureTheory.DensityRootConvergence => `LSV.StrongExistence.EntropyRootConvergence
  | `Foundations.Probability.ConditionalInverseMoment => `LSV.StrongExistence.ConditionalInverseMoment
  | `Foundations.Probability.ConditionalPinsker => `LSV.StrongExistence.ConditionalPinsker
  | `Foundations.Analysis.ConvergingPairings => `LSV.ConvergingPairings
  | `Foundations.Analysis.DiscreteGronwall => `LSV.DiscreteGronwall
  | `Foundations.Analysis.CharacteristicTaylorBound => `LSV.CharacteristicTaylorBound
  | `Foundations.Analysis.PartialDerivativeContinuity => `LSV.PlanarPartialDerivativeContinuity
  | `Foundations.Analysis.CompactDerivativeBounds => `LSV.ScalarCompactC3Composition
  | `Foundations.Analysis.ContinuousSpatialDerivatives => `LSV.StrongExistence.ContinuousSpatialDerivatives
  | `Foundations.Analysis.HilbertProjection => `LSV.StrongExistence.EnergyFourierProjection
  | `Foundations.Analysis.HilbertModeContinuity => `LSV.StrongExistence.EnergyHilbertTrace
  | `Foundations.Analysis.WeakHilbertCompactness => `LSV.StrongExistence.EntropyWeakCompactness
  | `Foundations.Analysis.SmoothTimeScaledSeries => `LSV.StrongExistence.SmoothTimeScaledSeries
  | `DufetelleMath.Probability.PeriodicPathLift => `LSV.StrongExistence.PeriodicPathLift
  | `DufetelleMath.StochasticCalculus.CovarianceFactorization => `LSV.StrongExistence.FactorFirstCovariance
  | `DufetelleMath.StochasticDifferentialEquations.LinearAdditive => `LSV.StrongExistence.OrnsteinUhlenbeckFactor
  | `DufetelleMath.NumericalAnalysis.PlanarCholesky => `LSV.PlanarEllipticCholesky
  | `LSV.Calibration.ConditionalSobolev.Regularity => `LSV.StrongExistence.Lemma153
  | `DufetelleMath.PartialDifferentialEquations.MarginalFluxCoercivity => `LSV.StrongExistence.Lemma156
  | `LSV.Periodic.Entropy.FourierAdmissibility => `LSV.StrongExistence.Lemma1512
  | `LSV.StrongExistence.FixedMomentRealization => `LSV.StrongExistence.Proposition151
  | `LSV.StrongExistence.CalibratedExponentialRealization => `LSV.StrongExistence.Proposition154
  | `LSV.StrongExistence.CalibratedLogRealization => `LSV.StrongExistence.Proposition154Exact
  | `LSV.Periodic.CommonMarginal.PeriodicFlux => `LSV.StrongExistence.Proposition157PeriodicFlux
  | `LSV.Periodic.CommonMarginal.Energy => `LSV.StrongExistence.Proposition157Energy
  | `LSV.Periodic.CommonMarginal.FourierEnergy => `LSV.StrongExistence.Proposition157FourierEnergy
  | `LSV.Periodic.CommonMarginal.Flux => `LSV.StrongExistence.Proposition157Flux
  | `LSV.Periodic.CommonMarginal.ScalarProjection => `LSV.StrongExistence.Proposition157Scalar
  | `LSV.Periodic.CommonMarginal.OneTimeLaws => `LSV.StrongExistence.Proposition157Rectangle
  | `LSV.Periodic.CommonMarginal.Divergence => `LSV.StrongExistence.Proposition157Divergence
  | `LSV.Periodic.CommonMarginal.WeakEnergyBridge => `LSV.StrongExistence.Proposition157Bridge
  | `LSV.Periodic.CommonMarginal.Assembly => `LSV.StrongExistence.Proposition157Assembly
  | `LSV.Periodic.CommonMarginal.Marginal => `LSV.StrongExistence.Proposition157Marginal
  | `LSV.Periodic.CommonMarginal.Uniqueness => `LSV.StrongExistence.Proposition157
  | `LSV.Periodic.Entropy.ClassicalUniqueness => `LSV.StrongExistence.Proposition1510
  | `LSV.Periodic.Entropy.FourierComparison => `LSV.StrongExistence.Proposition1513Fourier
  | `LSV.Periodic.Entropy.WeakStrongEstimate => `LSV.StrongExistence.Proposition1513
  | `LSV.Periodic.Entropy.WeakStrongUniqueness => `LSV.StrongExistence.Proposition1513General
  | `DufetelleMath.Probability.GaussianCharacteristic => `LSV.GaussianCharacteristicIndependence
  | `DufetelleMath.StochasticCalculus.BrownianCharacterization => `LSV.FiniteHorizonBrownian
  | `DufetelleMath.Probability.FiniteHorizonBrownian => `LSV.FiniteHorizonBrownian
  | `DufetelleMath.Probability.BrownianFiltrationCompletion => `LSV.RelativeCompletedFiltration
  | `DufetelleMath.StochasticCalculus.BrownianMartingales => `LSV.FiniteHorizonBrownianMartingales
  | `DufetelleMath.StochasticCalculus.DeterministicRestart => `LSV.StrongExistence.StochasticTimeRestart
  | `Foundations.Analysis.ContractiveRecurrence => `LSV.CharacteristicIteration
  | `Foundations.Analysis.UniformIntervalSubdivision => `LSV.UniformIntervalSubdivision
  | `Foundations.MeasureTheory.MomentErrorBounds => `LSV.ScalarMomentErrorBounds
  | `DufetelleMath.StochasticCalculus.CharacteristicMoments => `LSV.MartingaleCharacteristicMoments
  | `DufetelleMath.StochasticCalculus.CharacteristicStep => `LSV.MartingaleCharacteristicStep
  | `DufetelleMath.StochasticCalculus.CharacteristicPartition => `LSV.MartingaleCharacteristicPartition
  | `DufetelleMath.StochasticCalculus.GaussianMartingaleCharacteristic => `LSV.MartingaleGaussianCharacteristic
  | _ => origin

-- Imported macro scopes contain module names separated by numeric scopes.
private def historicalImportedScopes (origin previous imported : Name) : Name :=
  let rec normalize : Name → Name → Name
    | .anonymous, trailing => trailing.replacePrefix origin previous
    | .str parent part, trailing =>
        normalize parent (Name.appendCore (.str .anonymous part) trailing)
    | .num parent scope, trailing =>
        Name.appendCore (.num (normalize parent .anonymous) scope)
          (trailing.replacePrefix origin previous)
  normalize imported .anonymous

private def historicalBinder (origin previous name : Name) : Name :=
  if origin == previous || !name.hasMacroScopes then name
  else
    let scopes := extractMacroScopes name
    { scopes with imported := historicalImportedScopes origin previous scopes.imported,
                  ctx := scopes.ctx.replacePrefix origin previous }.review

-- Lean's Expr.hash omits binder names and binder information. Those matter to callers.
-- Large dependent types share subexpressions. Reuse a digest only for a
-- structurally identical expression, including binder names and annotations.
private def interfaceHash (binderName : Name → Name) (root : Expr) : UInt64 :=
  (visit root).run' {}
where
  visit (e : Expr) : StateM (ExprStructMap UInt64) UInt64 := do
    if let some previous := (← get)[ExprStructEq.mk e]? then return previous
    let digest ← match e with
      | .app f a => pure (mixHash 1 (mixHash (← visit f) (← visit a)))
      | .lam n t b i => pure (mixHash 2 (mixHash (hash (binderName n, i))
          (mixHash (← visit t) (← visit b))))
      | .forallE n t b i => pure (mixHash 3 (mixHash (hash (binderName n, i))
          (mixHash (← visit t) (← visit b))))
      | .letE n t v b q => pure (mixHash 4 (mixHash (hash (binderName n, q))
          (mixHash (← visit t) (mixHash (← visit v) (← visit b)))))
      | .mdata _ b => visit b
      | .proj n i obj => pure (mixHash 5 (mixHash (hash (n, i)) (← visit obj)))
      | _ => pure (mixHash 6 e.hash)
    modify fun cache => cache.insert (ExprStructEq.mk e) digest
    return digest

private def declarationKind : ConstantInfo → String
  | .axiomInfo _ => "axiom"
  | .defnInfo _ => "definition"
  | .thmInfo _ => "theorem"
  | .opaqueInfo _ => "opaque"
  | .quotInfo _ => "quotient"
  | .inductInfo _ => "inductive"
  | .ctorInfo _ => "constructor"
  | .recInfo _ => "recursor"

set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let allModules := env.allImportedModuleNames
  let declarations := env.constants.toList.filter fun (name, _) =>
    privateToUserName name == name && !name.isInternalDetail &&
      match env.getModuleIdxFor? name with
      | some index =>
          let moduleName := allModules[index.toNat]!
          (`LSV).isPrefixOf moduleName || (`Foundations).isPrefixOf moduleName ||
            (`FixedPointTheorems).isPrefixOf moduleName || (`DufetelleMath).isPrefixOf moduleName
      | none => false
  let declarations := declarations.mergeSort fun a b => Name.quickLt a.1 b.1
  let allowed := [`Classical.choice, `propext, `Quot.sound]
  let mut rows := ["name\tkind\tuniverse_parameters\ttype_fingerprint\ttransitive_axioms"]
  let mut unscoped := ["name\ttype_fingerprint"]
  for (name, info) in declarations do
    let axioms ← collectAxioms name
    for dependency in axioms do
      unless allowed.contains dependency do
        logError m!"{name} uses an unexpected axiom: {dependency}"
    let some index := env.getModuleIdxFor? name | throwError "Missing module for {name}"
    let origin := allModules[index.toNat]!
    -- Congruence lemmas can first be generated in an importing module.
    -- For these relocated declarations, the binder scopes come from their definitions.
    let binderOrigin :=
      if name == `LSV.weightedTestMap.congr_simp then
        `Foundations.Analysis.WeightedWeakDerivative
      else if name == `LSV.FiniteHorizonBrownian.congr_simp then
        `DufetelleMath.Probability.FiniteHorizonBrownian
      else origin
    let fingerprint := interfaceHash
      (historicalBinder binderOrigin (historicalModule binderOrigin)) info.type
    rows := s!"{name}\t{declarationKind info}\t{info.levelParams}\t{fingerprint}\t{axioms.toList}" :: rows
    let unscopedFingerprint := interfaceHash Name.eraseMacroScopes info.type
    unscoped := s!"{name}\t{unscopedFingerprint}" :: unscoped
  let output := "verification/local/public-declaration-baseline.tsv"
  IO.FS.createDirAll "verification/local"
  let modules := allModules.toList.map Name.toString
  IO.FS.writeFile "verification/local/loaded-modules.txt" (String.intercalate "\n" modules ++ "\n")
  IO.FS.writeFile output <| String.intercalate "\n" rows.reverse ++ "\n"
  IO.FS.writeFile "verification/local/public-unscoped-types.tsv" <|
    String.intercalate "\n" unscoped.reverse ++ "\n"
  logInfo m!"Recorded {declarations.length} public declaration types and axiom sets in {output}"
