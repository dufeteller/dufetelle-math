/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.PeriodicShortTimeDataExtension

/-! Source restriction in any short coordinates that represent the same fields. -/

open MeasureTheory Set
open scoped Ring

namespace DufetelleMath.MathematicalFinance

private abbrev Z {T : ℝ} (hT : 0 ≤ T) (s : ℕ) := PeriodicSobolevTimeAlgebra hT s
private noncomputable abbrev Y (T : ℝ) (s : ℕ) :=
  Lp (periodicSobolevHn 1 1 s) 2 (volume.restrict (Ioc 0 T))

set_option maxHeartbeats 1800000 in
set_option synthInstance.maxHeartbeats 150000 in
set_option backward.isDefEq.respectTransparency false in
/-- If the short state and data assemble the restricted increments,
the physical source formed from them is the restriction of the original source. -/
theorem periodicSourceOnSumIncrements_initialRestriction_eq
    {τ T : ℝ} {hτ : 0 ≤ τ} {hT : 0 ≤ T} {s : ℕ} [Fact (4 ≤ s)] (hτT : τ ≤ T)
    {D E : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (K : D →L[ℝ] Fin 5 → PeriodicSobolevTimeAlgebra hT s) (hK : ∀ d, ‖K d‖ ≤ ‖d‖)
    (Kτ : E →L[ℝ] Fin 5 → PeriodicSobolevTimeAlgebra hτ s)
    (a v p ρ η b sqrtc : PeriodicSobolevTimeAlgebra hT s) {R : ℝ}
    (hR : PeriodicPhysicalSourceRadius a v p R)
    (ha : IsUnit a) (hv : IsUnit v) (hq : IsUnit (periodicPriceFibreAverage p))
    (hA : IsUnit (periodicPriceFibreAverage (v*p)))
    (z : PeriodicStateDataIncrements hT s D) (hz : ‖z‖ ≤ R)
    (zτ : PeriodicStateDataIncrements hτ s E)
    (hδ : ∀ i : Fin 6, periodicTimeAlgebraInitialRestriction (hτ := hτ) (hT := hT) (s := s) hτT
      (periodicSumNormIncrements K z i) = periodicSumNormIncrements Kτ zτ i) :
    let L : PeriodicSobolevTimeAlgebra hT s →ₐ[ℝ] PeriodicSobolevTimeAlgebra hτ s :=
      periodicTimeAlgebraInitialRestriction hτT
    Analysis.initialIntervalLpRestriction (periodicSobolevHn 1 1 s) hτT
      (periodicSourceOnSumIncrements K a v p ρ η b sqrtc z) =
      periodicSourceOnSumIncrements Kτ (L a) (L v) (L p) (L ρ) (L η) (L b) (L sqrtc) zτ := by
  intro L
  let F : (Fin 6 → Z hτ s) → Y τ s :=
    @periodicPhysicalNonlinearSourceOnIncrements τ hτ s ‹Fact (4 ≤ s)›
      (L a) (L v) (L p) (L ρ) (L η) (L b) (L sqrtc)
  let δ : Fin 6 → Z hT s := periodicSumNormIncrements K z
  let δτ : Fin 6 → Z hτ s := periodicSumNormIncrements Kτ zτ
  let re : Y T s →L[ℝ] Y τ s := Analysis.initialIntervalLpRestriction (periodicSobolevHn 1 1 s) hτT
  let A : PeriodicStateDataIncrements hT s D → Y T s :=
    periodicSourceOnSumIncrements K a v p ρ η b sqrtc
  have hδ' : (fun i => L (δ i)) = δτ := funext hδ
  have hs : re (A z) = F (fun i => L (δ i)) :=
    @periodicSourceOnSumIncrements_initialRestriction τ T hτ hT s ‹Fact (4 ≤ s)› D
      (inferInstance : NormedAddCommGroup D) (inferInstance : NormedSpace ℝ D)
      hτT K hK a v p ρ η b sqrtc R hR ha hv hq hA z hz
  change re (A z) = F δτ
  exact hs.trans (congrArg F hδ')

private noncomputable abbrev D (T : ℝ) (s : ℕ) := PeriodicContinuousDataIncrements T s
private noncomputable abbrev X {T : ℝ} (hT : 0 ≤ T) (s : ℕ) :=
  periodicRenormalizedHigherEnergyGraph hT s

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxHeartbeats 165000 in
set_option backward.isDefEq.respectTransparency false in
/-- The physical source on the short graph uses the data with their
short-horizon normalization. -/
theorem periodicSourceOnContinuousData_native_initialRestriction {τ T : ℝ}
    (hτ : 0 ≤ τ) (hτT : τ ≤ T) {s : ℕ} [Fact (4 ≤ s)]
    (a v p ρ η b sqrtc : Z (hτ.trans hτT) s) {R : ℝ}
    (hR : PeriodicPhysicalSourceRadius a v p R)
    (ha : IsUnit a) (hv : IsUnit v) (hq : IsUnit (periodicPriceFibreAverage p))
    (hA : IsUnit (periodicPriceFibreAverage (v*p)))
    (u : X (hτ.trans hτT) s) (d : D τ s)
    (hz : ‖u‖ + (periodicContinuousDataScale T s / periodicContinuousDataScale τ s) * ‖d‖ ≤ R) :
    let L := periodicTimeAlgebraInitialRestriction (hτ := hτ) (hT := hτ.trans hτT) (s := s) hτT
    let z := (WithLp.toLp 1 (u, periodicEncodedInitialExtension hτ T s d) :
      PeriodicStateDataIncrements (hτ.trans hτT) s (D T s))
    let zτ := (WithLp.toLp 1 (periodicRenormalizedInitialGraphRestriction (hτ := hτ) hτT s u,d) :
      PeriodicStateDataIncrements hτ s (D τ s))
    Analysis.initialIntervalLpRestriction (periodicSobolevHn 1 1 s) hτT
      (periodicSourceOnContinuousData a v p ρ η b sqrtc z) =
        periodicSourceOnContinuousData (L a) (L v) (L p) (L ρ) (L η) (L b) (L sqrtc) zτ := by
  intro L z zτ
  let K : D T s →L[ℝ] Fin 5 → Z (hτ.trans hτT) s := periodicContinuousDataCoordinates
  let Kτ : D τ s →L[ℝ] Fin 5 → Z hτ s := periodicContinuousDataCoordinates
  have hK (e : D T s) : ‖K e‖ ≤ ‖e‖ :=
    norm_periodicContinuousDataCoordinates_apply_le (hT := hτ.trans hτT) e
  have hzn : ‖z‖ ≤ R := by
    have hn : ‖z‖ = ‖u‖ + ‖periodicEncodedInitialExtension hτ T s d‖ :=
      WithLp.prod_norm_eq_of_L1 z
    exact (hn.trans (congrArg (‖u‖ + ·)
      (norm_periodicEncodedInitialExtension hτ hτT d))).trans_le hz
  have hd (i : Fin 6) : L (periodicSumNormIncrements K z i) = periodicSumNormIncrements Kτ zτ i :=
    periodicContinuousSumIncrements_initialRestriction hτ hτT u d i
  exact @periodicSourceOnSumIncrements_initialRestriction_eq τ T hτ (hτ.trans hτT) s
    (inferInstance : Fact (4 ≤ s)) hτT (D T s) (D τ s)
    (inferInstance : NormedAddCommGroup (D T s)) (inferInstance : NormedSpace ℝ (D T s))
    (inferInstance : NormedAddCommGroup (D τ s)) (inferInstance : NormedSpace ℝ (D τ s))
    K hK Kτ a v p ρ η b sqrtc R hR ha hv hq hA z hzn zτ hd

end DufetelleMath.MathematicalFinance
