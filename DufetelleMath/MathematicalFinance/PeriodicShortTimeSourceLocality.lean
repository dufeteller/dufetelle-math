/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.PeriodicTimeAlgebraInitialRestriction
import DufetelleMath.MathematicalFinance.PeriodicPhysicalReferenceBranch
import DufetelleMath.MathematicalFinance.PeriodicUnforcedReference
import DufetelleMath.MathematicalFinance.PeriodicNonlinearMass

/-! The physical recalibration equation and mass on the shorter time interval. -/

open MeasureTheory Set LSV.CommonMarginal intervalIntegral
open scoped Ring BigOperators

namespace DufetelleMath.MathematicalFinance

private abbrev Time (T : ℝ) := ↥(Icc 0 T)
private noncomputable abbrev H (s : ℕ) := periodicSobolevHn 1 1 s
private noncomputable abbrev μ (T : ℝ) := volume.restrict (Ioc 0 T)

variable {τ T : ℝ} {hτ : 0 ≤ τ} {hT : 0 ≤ T} {s : ℕ} [Fact (4 ≤ s)]

set_option maxHeartbeats 4700000 in
set_option synthInstance.maxHeartbeats 145000 in
set_option backward.isDefEq.respectTransparency false in
/-- The state-and-data radius gives locality of the exact source after
restricting the perturbation and each reference field. -/
theorem periodicSourceOnSumIncrements_initialRestriction
    {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] (hτT : τ ≤ T)
    (K : D →L[ℝ] Fin 5 → PeriodicSobolevTimeAlgebra hT s) (hK : ∀ d, ‖K d‖ ≤ ‖d‖)
    (a v p ρ η b sqrtc : PeriodicSobolevTimeAlgebra hT s) {R : ℝ}
    (hR : PeriodicPhysicalSourceRadius a v p R)
    (ha : IsUnit a) (hv : IsUnit v) (hq : IsUnit (periodicPriceFibreAverage p))
    (hA : IsUnit (periodicPriceFibreAverage (v*p)))
    (z : PeriodicStateDataIncrements hT s D) (hz : ‖z‖ ≤ R) :
    let L : PeriodicSobolevTimeAlgebra hT s →ₐ[ℝ] PeriodicSobolevTimeAlgebra hτ s :=
      periodicTimeAlgebraInitialRestriction hτT
    let δ := periodicSumNormIncrements K z
    Analysis.initialIntervalLpRestriction (H s) hτT (periodicSourceOnSumIncrements K a v p ρ η b sqrtc z) =
      periodicPhysicalNonlinearSource (L a) (L v) (L p) (L ρ) (L η) (L b) (L sqrtc)
        (L (δ 1)) (L (δ 2)) (L (δ 0)) (L (δ 3)) (L (δ 4)) (L (δ 5)) := by
  intro L δ
  let E := PeriodicStateDataIncrements hT s D
  let W := Fin 6 → PeriodicSobolevTimeAlgebra hT s
  let A : E →L[ℝ] W := periodicSumNormIncrements K
  have hAnorm : ContinuousLinearMap.opNorm (𝕜 := ℝ) (𝕜₂ := ℝ) (E := E) (F := W) A ≤ 1 :=
    norm_periodicSumNormIncrements_le_one K hK
  have hδ (i : Fin 6) : ‖δ i‖ ≤ R :=
    (norm_le_pi_norm (A z) i).trans (((A.le_of_opNorm_le hAnorm z).trans_eq (one_mul _)).trans hz)
  have hx (i : Fin 4) : ‖periodicPhysicalRelativePriceIncrements a v p (δ 1) (δ 2) (δ 0) i‖ ≤ 1/2 := by
    change ‖periodicRelativePriceIncrements p v a⁻¹ʳ v⁻¹ʳ (periodicPriceFibreAverage p)⁻¹ʳ
      (periodicPriceFibreAverage (v*p))⁻¹ʳ (δ 0) (δ 1) (δ 2) i‖ ≤ 1/2
    exact norm_periodicRelativePriceIncrements_le_half p v _ _ _ _ (δ 0) (δ 1) (δ 2)
      hR.le_one (hδ 0) (hδ 1) (hδ 2) hR.local_variance hR.factor_variance hR.density_average hR.weighted_average i
  exact periodicPhysicalNonlinearSource_initialRestriction hτT a v p ρ η b sqrtc
    (δ 1) (δ 2) (δ 0) (δ 3) (δ 4) (δ 5) ha hv hq hA hx

private noncomputable abbrev Path (T : ℝ) (s : ℕ) :=
  C(↥(Icc 0 T), periodicSobolevHn 1 1 (s+2))

/-- Extend each physical path constantly at its last value, then encode it
in the data norm of the auxiliary interval. The ratio reflects the two
horizon-dependent normalizations of the uniform coefficient norms. -/
theorem norm_periodicContinuousDataOfFields_initial_extension
    {τ T : ℝ} (hτ : 0 ≤ τ) (hτT : τ ≤ T) {s : ℕ} (d : Fin 5 → Path τ s) :
    ‖periodicContinuousDataOfFields (fun i => Analysis.continuousInitialIntervalExtension hτ T (d i))‖ =
      (periodicContinuousDataScale T s / periodicContinuousDataScale τ s) * ‖periodicContinuousDataOfFields d‖ := by
  rw [norm_periodicContinuousDataOfFields, norm_periodicContinuousDataOfFields]
  simp_rw [Analysis.norm_continuousInitialIntervalExtension hτ hτT]
  have hp : periodicContinuousDataScale τ s ≠ 0 := by
    unfold periodicContinuousDataScale
    positivity
  field_simp [hp]

/-- The extension is the given path at every time of the shorter cylinder. -/
theorem periodicContinuousInitialExtension_eval
    {τ T : ℝ} (hτ : 0 ≤ τ) (hτT : τ ≤ T) {s : ℕ} (d : Path τ s) (t : ↥(Icc 0 τ)) :
    Analysis.continuousInitialIntervalExtension hτ T d ⟨t.val, ⟨t.prop.1,t.prop.2.trans hτT⟩⟩ = d t :=
  congrArg d (Analysis.clampTimeInterval_apply_of_mem hτ t.prop)


set_option maxHeartbeats 2300000 in
set_option synthInstance.maxHeartbeats 145000 in
/-- The extension of a continuous coefficient path, embedded on the
auxiliary cylinder, restricts to its original short time-algebra element. -/
theorem periodicContinuousDataToTimeAlgebra_initialExtension (hτT : τ ≤ T) (g : Path τ s) :
    periodicTimeAlgebraInitialRestriction (hτ := hτ) hτT
      (periodicContinuousDataToTimeAlgebra hT s (Analysis.continuousInitialIntervalExtension hτ T g)) =
        periodicContinuousDataToTimeAlgebra hτ s g := by
  apply PeriodicSobolevTimeAlgebra.ext_eval
  intro ⟨t,z⟩
  let q := periodicShortTimeInclusion hτT t
  have he : Analysis.continuousInitialIntervalExtension hτ T g q = g t :=
    periodicContinuousInitialExtension_eval hτ hτT g t
  let E := periodicUnitSobolevToContinuous (show 2 ≤ s+1 by have hs : 4 ≤ s := Fact.out; omega)
  let J := periodicSobolevHnRestrict 1 1 (Nat.le_succ (s+1))
  change E (J (Analysis.continuousInitialIntervalExtension hτ T g q)) z = E (J (g t)) z
  rw [he]

set_option maxHeartbeats 2800000 in
set_option synthInstance.maxHeartbeats 145000 in
/-- The time-algebra coordinate of the state restricts to the coordinate of
the shorter zero-trace parabolic graph. -/
theorem periodicHigherGraphToTimeAlgebra_initialRestriction (hτT : τ ≤ T)
    (u : periodicHigherEnergyGraph 1 1 T s) :
    periodicTimeAlgebraInitialRestriction (hτ := hτ) hτT (periodicHigherGraphToTimeAlgebra hT s u) =
      periodicHigherGraphToTimeAlgebra hτ s (periodicHigherInitialGraphRestriction hτT s u) := by
  apply PeriodicSobolevTimeAlgebra.ext_eval
  intro ⟨t,z⟩
  let q := periodicShortTimeInclusion hτT t
  let E := periodicUnitSobolevToContinuous (show 2 ≤ s+1 by have hs : 4 ≤ s := Fact.out; omega)
  change E (periodicHigherContinuousTrace hT s u q) z =
    E (periodicHigherContinuousTrace hτ s (periodicHigherInitialGraphRestriction hτT s u) t) z
  have he := periodicHigherContinuousTrace_initialRestriction hτ hτT s u
  exact congrArg (fun tr : C(Time τ,H (s+1)) => E (tr t) z) he.symm

private noncomputable abbrev M (s : ℕ) :=
  periodicHigherFourierCoefficient zero_lt_one zero_lt_one s (fun _ => 0)

set_option maxHeartbeats 4500000 in
set_option synthInstance.maxHeartbeats 150000 in
set_option backward.isDefEq.respectTransparency false in
/-- The state increment on an initial unforced interval has zero total
mass at every time, including the two endpoints. -/
theorem periodicRecalibration_initial_mass_increment_eq_zero
    {τ T : ℝ} {hT : 0 ≤ T} (hτ : 0 ≤ τ) (hτT : τ ≤ T) {s : ℕ} [Fact (4 ≤ s)]
    {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    (K : D →L[ℝ] Fin 5 → PeriodicSobolevTimeAlgebra hT s)
    (a v p ρ η b sqrtc : PeriodicSobolevTimeAlgebra hT s)
    (u : periodicRenormalizedHigherEnergyGraph hT s) (d : D)
    (hr : periodicRenormalizedRate hT s u =ᵐ[μ τ]
      periodicSourceOnSumIncrements K a v p ρ η b sqrtc (WithLp.toLp 1 (u,d))) :
    ∀ t : ↥(Icc 0 τ),
      let w := periodicHigherContinuousTrace hτ s
        (periodicHigherInitialGraphRestriction hτT s (periodicRenormalizedToOriginal hT s u)) t
      (∫ z, w.val ⟨(0,0),by simp⟩ z ∂((cellMeasure 1).prod (cellMeasure 1))) = 0 := by
  let N := periodicSourceOnSumIncrements K a v p ρ η b sqrtc (WithLp.toLp 1 (u,d))
  let U := periodicRenormalizedToOriginal hT s u
  let V := periodicHigherInitialGraphRestriction hτT s U
  let R := Analysis.initialIntervalLpRestriction (H s) hτT
  let C := M s
  have hN0 : C.compLpL 2 (μ T) N = 0 := periodicSourceOnSumIncrements_zero_mode K a v p ρ η b sqrtc _
  have hcoef := C.coeFn_compLpL N
  rw [hN0] at hcoef
  have hN : (fun t => C (N t)) =ᵐ[μ T] (0 : ℝ → ℂ) := hcoef.symm.trans (Lp.coeFn_zero (E := ℂ) (p := 2) (μ := μ T))
  have hzero : C.compLpL 2 (μ τ) V.val.2 = 0 := by
    change C.compLpL 2 (μ τ) (R (periodicRenormalizedRate hT s u)) = 0
    apply Lp.ext
    have hi := Analysis.initialIntervalLpRestriction_ae hτT (periodicRenormalizedRate hT s u)
    have hC := C.coeFn_compLpL (R (periodicRenormalizedRate hT s u))
    have hN' := ae_mono (Measure.restrict_mono_set _ (Ioc_subset_Ioc_right hτT)) hN
    filter_upwards [hC,hi,hr,hN',Lp.coeFn_zero (E := ℂ) (p := 2) (μ := μ τ)] with t ht htR htN ht0 htZ
    change (R (periodicRenormalizedRate hT s u)) t = (periodicRenormalizedRate hT s u) t at htR
    change (periodicRenormalizedRate hT s u) t = N t at htN
    exact ht.trans ((congrArg C (htR.trans htN)).trans (ht0.trans htZ.symm))
  intro t w
  exact (periodicHigherFourierCoefficient_zero_iff_mean_zero (s+1) w).mp
    (periodicHigherContinuousTrace_zero_mode_of_rate (hT := hτ) V hzero t)


set_option maxHeartbeats 4700000 in
set_option synthInstance.maxHeartbeats 150000 in
set_option backward.isDefEq.respectTransparency false in
/-- The compensating source yields the unforced primitive with the genuine
short-interval physical quotient and a mass-preserving state increment. -/
theorem periodicStationaryRecalibration_unforced_initialPrimitive_physical
    (hτT : τ ≤ T) {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    (K : D →L[ℝ] Fin 5 → PeriodicSobolevTimeAlgebra hT s) (hK : ∀ d, ‖K d‖ ≤ ‖d‖)
    (a v p ρ η b sqrtc : PeriodicSobolevTimeAlgebra hT s) {R : ℝ}
    (hR : PeriodicPhysicalSourceRadius a v p R)
    (ha : IsUnit a) (hv : IsUnit v) (hq : IsUnit (periodicPriceFibreAverage p))
    (hA : IsUnit (periodicPriceFibreAverage (v*p)))
    (g : C(Time T,H s)) (f : Lp (H s) 2 (μ T))
    (u : periodicRenormalizedHigherEnergyGraph hT s) (d : D)
    (hz : ‖(WithLp.toLp 1 (u,d) : PeriodicStateDataIncrements hT s D)‖ ≤ R)
    (hp : ∀ (t : Time T) (z : PeriodicUnitCell), PeriodicSobolevTimeAlgebra.evalAlgHom (t,z) p =
      PeriodicSobolevTimeAlgebra.evalAlgHom (⟨0,left_mem_Icc.mpr hT⟩,z) p)
    (hg : periodicSourceOnSumIncrements K a v p ρ η b sqrtc 0 =ᵐ[μ T]
      fun t => g (Analysis.clampTimeInterval hT t))
    (hf : f =ᵐ[μ T] (Ioc 0 τ).indicator (fun t => g (Analysis.clampTimeInterval hT t)))
    (hzero : Analysis.centeredSourceResidual (periodicRenormalizedRate hT s)
      (periodicSourceOnSumIncrements K a v p ρ η b sqrtc) u d = f) :
    let L : PeriodicSobolevTimeAlgebra hT s →ₐ[ℝ] PeriodicSobolevTimeAlgebra hτ s :=
      periodicTimeAlgebraInitialRestriction hτT
    let δ := periodicSumNormIncrements K (WithLp.toLp 1 (u,d))
    let w := L (p + periodicRenormalizedState hT s u)
    let src := periodicPhysicalNonlinearSource (L a) (L v) (L p) (L ρ) (L η) (L b) (L sqrtc)
      (L (δ 1)) (L (δ 2)) (L (δ 0)) (L (δ 3)) (L (δ 4)) (L (δ 5))
    let p₀ := periodicSobolevHnRestrict 1 1 (Nat.le_succ s) (p.toGraph.val.1 ⟨0,left_mem_Icc.mpr hT⟩)
    (∀ᵐ t ∂μ τ,
      periodicSobolevHnRestrict 1 1 (Nat.le_add_right s 2) (w.toGraph.val.2 t) =
        p₀ + ∫ r in 0..t, src r ∂μ τ) ∧
      ∀ t : Time τ,
        let z := periodicHigherContinuousTrace hτ s
          (periodicHigherInitialGraphRestriction hτT s (periodicRenormalizedToOriginal hT s u)) t
        (∫ y, z.val ⟨(0,0),by simp⟩ y ∂((cellMeasure 1).prod (cellMeasure 1))) = 0 := by
  intro L δ w src p₀
  let X := periodicRenormalizedHigherEnergyGraph hT s
  let Y := Lp (H s) 2 (μ T)
  let N := periodicSourceOnSumIncrements K a v p ρ η b sqrtc
  let r : X →L[ℝ] Y := periodicRenormalizedRate hT s
  let z : PeriodicStateDataIncrements hT s D := WithLp.toLp 1 (u,d)
  have hs : Analysis.initialIntervalLpRestriction (H s) hτT (N z) = src :=
    periodicSourceOnSumIncrements_initialRestriction (hτ := hτ) hτT K hK a v p ρ η b sqrtc hR ha hv hq hA z hz
  have hw := @periodicStationaryRecalibration_unforced_initialPrimitive T hT s (inferInstance : Fact (4 ≤ s))
    τ hτT D (inferInstance : NormedAddCommGroup D) (inferInstance : NormedSpace ℝ D)
    K a v p ρ η b sqrtc g f u d hp hg hf hzero
  have hr := @Analysis.rate_eq_of_centeredSourceResidual_initial_cutoff (H s)
    (inferInstance : NormedAddCommGroup (H s)) (inferInstance : NormedSpace ℝ (H s)) X D
    (inferInstance : NormedAddCommGroup X) (inferInstance : NormedSpace ℝ X)
    (inferInstance : NormedAddCommGroup D) (inferInstance : NormedSpace ℝ D)
    T τ hT hτT g r N f u d hg hf hzero
  refine ⟨?_,periodicRecalibration_initial_mass_increment_eq_zero hτ hτT K a v p ρ η b sqrtc u d hr⟩
  change ∀ᵐ t ∂μ τ, periodicSobolevHnRestrict 1 1 (Nat.le_add_right s 2) (w.toGraph.val.2 t) =
    p₀ + ∫ r in 0..t, (Analysis.initialIntervalLpRestriction (H s) hτT (N z)) r ∂μ τ at hw
  rwa [hs] at hw

end DufetelleMath.MathematicalFinance
