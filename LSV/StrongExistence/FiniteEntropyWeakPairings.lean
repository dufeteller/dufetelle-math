/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.StrongExistence.FiniteEntropySignedFields
import LSV.StrongExistence.EntropyRootConvergence

/-! Exact weak identities for the finite signed entropy numerators. -/

open MeasureTheory Set Filter
open scoped ContDiff ENNReal

noncomputable section

namespace LSV

/-- Smooth periodic slices identify a space-time weak derivative, even
when the slice changes discontinuously with time. -/
private theorem periodic_weak_derivative_of_smooth_slices (T Lx Ly : ℝ)
    (hx : 0 < Lx) (hy : 0 < Ly) (i : Fin 2)
    (F D : ℝ × (ℝ × ℝ) → ℝ) (hF : Integrable F (activeRectMeasure T Lx Ly))
    (hD : Integrable D (activeRectMeasure T Lx Ly))
    (hs : ∀ᵐ t ∂activeTimeMeasure T,
      ContDiff ℝ ∞ (fun z => F (t,z)) ∧ PeriodicXY (fun z => F (t,z)) Lx Ly ∧
        ∀ z, D (t,z) = coordinateDerivative i (fun v => F (t,v)) z) :
    HasPeriodicSpaceTimeWeakDerivative T Lx Ly F D (coordinateVector i) := by
  refine ⟨hF,hD,?_⟩
  intro φ
  have hd := periodicTimeTest_product_integrable _ _ _ _ hD _ φ.property.1.continuous
  have hf := periodicTimeTest_product_integrable _ _ _ _ hF _
    (periodicTimeTest_derivative_continuous φ (coordinateVector i))
  dsimp only [activeRectMeasure] at hd hf ⊢
  rw [integral_prod _ hd, integral_prod _ hf, ← integral_neg]
  apply integral_congr_ae
  filter_upwards [hs] with t hs
  obtain ⟨hF',hpF,he⟩ := hs
  simp only [he, periodicTimeTest_coordinate_slice]
  have hφ := periodicTimeTest_smooth_slice φ t
  have hpφ := φ.property.2 t
  unfold rectangleMeasure
  have hdx := rectIntegral_eq_product_integral Lx Ly
    (fun z => coordinateDerivative i (fun v => F (t,v)) z*φ (t,z))
    ((coordinateDerivative_continuous i _ hF').mul hφ.continuous)
  have hfx := rectIntegral_eq_product_integral Lx Ly
    (fun z => F (t,z)*coordinateDerivative i (fun v => φ (t,v)) z)
    (hF'.continuous.mul (coordinateDerivative_continuous i _ hφ))
  rw [← hdx,← hfx]
  by_cases hi : i = 0
  · simp only [coordinateDerivative,hi,ite_true]
    have h := smooth_rect_ibp_x Lx Ly hx _ _ hF' hφ hpF hpφ
    linarith only [h]
  · simp only [coordinateDerivative,hi,ite_false]
    have h := smooth_rect_ibp_y Lx Ly hy _ _ hF' hφ hpF hpφ
    linarith only [h]

namespace ClassicalSelectedFiniteDensitySequence

variable {g : ClassicalPeriodicScalarCurve} (S : ClassicalSelectedFiniteDensitySequence g)

local notation "μ" => activeRectMeasure g.T g.initial.Lx g.initial.Ly

theorem finiteEntropyPrice_inverseWeight_nonnegative (hg : g.SmoothFactorTimeProfile) (n : ℕ) :
    0 ≤ᵐ[μ] S.centeredPriceInverseDensity n := by
  have ht : ∀ᵐ w : ℝ × (ℝ × ℝ) ∂μ, w.1 ∈ Ioc 0 g.T :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)
  filter_upwards [ht] with w hw
  rw [← g.total_grid_time (n+1) (Nat.succ_pos n)] at hw
  obtain ⟨i,hi⟩ := gridTimeCell_cover _ _ hw
  rw [(S.centeredPrice_fields_on_cell hg n i w.1 hi w.2).2.2]
  let d := (S.trajectory n).D i.succ
  exact div_nonneg (mul_nonneg (d.w_pos w.2).le (d.pp w.2).le) (d.pa w.2.1).le

theorem finiteEntropyFactor_inverseWeight_nonnegative (n : ℕ) (w : ℝ × (ℝ × ℝ)) :
    0 ≤ S.factorInverseDensity n w := by
  unfold factorInverseDensity
  exact finiteCellStep_nonnegative (g.tau (n+1)) _
    (fun i => div_nonneg (((S.trajectory n).D i.succ).pp w.2).le (sq_nonneg _)) _

/-- The actual grid price numerator with the centering term restored is
the price derivative of the actual calibrated density. -/
theorem finiteEntropyPrice_weak (hg : g.SmoothFactorTimeProfile) (n : ℕ) :
    HasPeriodicSpaceTimeWeakDerivative g.T g.initial.Lx g.initial.Ly (S.centeredPriceDensity n)
      (fun w => S.finiteEntropyPriceField n w*Real.sqrt (S.centeredPriceInverseDensity n w)+
        S.centeredPriceShift n w*S.centeredPriceDensity n w) (1,0) := by
  let F := S.centeredPriceDensity n
  let D := fun w => S.finiteEntropyPriceField n w*Real.sqrt (S.centeredPriceInverseDensity n w)+
    S.centeredPriceShift n w*F w
  have hr := density_sqrt_memLp_two (S.centeredPriceInverseDensity_integrable hg n)
    (S.finiteEntropyPrice_inverseWeight_nonnegative hg n)
  have hN := ((S.finiteEntropyPriceField_memLp n).mul (r := 1) hr).integrable (by norm_num)
  change HasPeriodicSpaceTimeWeakDerivative _ _ _ F D (coordinateVector 0)
  apply periodic_weak_derivative_of_smooth_slices _ _ _ g.initial.hLx g.initial.hLy _
    F D (S.centeredPriceDensity_integrable hg n) (hN.add (S.centeredPriceShiftFlux_integrable hg n))
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  change t ∈ Ioc 0 g.T at ht
  rw [← g.total_grid_time (n+1) (Nat.succ_pos n)] at ht
  obtain ⟨j,hj⟩ := gridTimeCell_cover _ _ ht
  let d := (S.trajectory n).D j.succ
  have he : (fun z => F (t,z)) = d.calibratedDensity := by
    funext z
    exact (S.centeredPrice_fields_on_cell hg n j t hj z).1
  refine ⟨he.symm ▸ d.smooth_calibratedDensity,?_,?_⟩
  · have hpx : d.Lx = g.initial.Lx := (S.trajectory n).profile j.succ |>.1
    have hpy : d.Ly = g.initial.Ly := (S.trajectory n).profile j.succ |>.2.1
    rw [he,← hpx,← hpy]
    exact d.per_calibratedDensity
  · intro z
    have hc := S.centeredPrice_fields_on_cell hg n j t hj z
    change S.finiteEntropyPriceField n (t,z)*Real.sqrt (S.centeredPriceInverseDensity n (t,z))+
      S.centeredPriceShift n (t,z)*S.centeredPriceDensity n (t,z) =
        coordinateDerivative 0 (fun z => F (t,z)) z
    rw [hc.1,hc.2.1,hc.2.2,he]
    simp only [finiteEntropyPriceField,finiteCellStep_on_cell _ (g.tau_positive _ (Nat.succ_pos n)) _ j t hj]
    change d.priceEntropyScore z*Real.sqrt (d.calibratedDensity z/d.a z.1)+
      d.centeredPriceShift z*d.calibratedDensity z = partialX d.calibratedDensity z
    rw [d.priceEntropyScore_numerator,sub_add_cancel]

/-- The factor numerator is the raw derivative of the same grid density. -/
theorem finiteEntropyFactor_weak (hg : g.SmoothFactorTimeProfile) (n : ℕ) :
    HasPeriodicSpaceTimeWeakDerivative g.T g.initial.Lx g.initial.Ly (S.density n)
      (fun w => S.finiteEntropyFactorField n w*Real.sqrt (S.factorInverseDensity n w)) (0,1) := by
  let D := fun w => S.finiteEntropyFactorField n w*Real.sqrt (S.factorInverseDensity n w)
  have hr := density_sqrt_memLp_two (S.factorInverseDensity_integrable hg n)
    (ae_of_all _ (S.finiteEntropyFactor_inverseWeight_nonnegative n))
  have hi := ((S.finiteEntropyFactorField_memLp n).mul (r := 1) hr).integrable (by norm_num)
  change HasPeriodicSpaceTimeWeakDerivative _ _ _ (S.density n) D (coordinateVector 1)
  apply periodic_weak_derivative_of_smooth_slices _ _ _ g.initial.hLx g.initial.hLy _
    (S.density n) D (S.density_active_rect_integrable n) hi
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  change t ∈ Ioc 0 g.T at ht
  rw [← g.total_grid_time (n+1) (Nat.succ_pos n)] at ht
  obtain ⟨j,hj⟩ := gridTimeCell_cover _ _ ht
  let d := (S.trajectory n).D j.succ
  have he : (fun z => S.density n (t,z)) = d.p :=
    (S.trajectory n).gridDensity_on_cell j t hj
  refine ⟨he.symm ▸ d.sp,?_,?_⟩
  · have hpx : d.Lx = g.initial.Lx := (S.trajectory n).profile j.succ |>.1
    have hpy : d.Ly = g.initial.Ly := (S.trajectory n).profile j.succ |>.2.1
    rw [he,← hpx,← hpy]
    exact d.per_p
  · intro z
    change S.finiteEntropyFactorField n (t,z)*Real.sqrt (S.factorInverseDensity n (t,z)) =
      coordinateDerivative 1 (fun z => S.density n (t,z)) z
    rw [he]
    simp only [finiteEntropyFactorField,factorInverseDensity,
      finiteCellStep_on_cell _ (g.tau_positive _ (Nat.succ_pos n)) _ j t hj]
    exact d.factorEntropyScore_numerator z

end ClassicalSelectedFiniteDensitySequence

end LSV
