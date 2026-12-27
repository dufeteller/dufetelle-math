/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.PositiveFactor.Scaffold.PrimitiveFluxBudgets

/-! all four physical fluxes on the primitive common law. The
record at index zero carries only a, ell and rho; its eta is never used
as the target diffusion. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology ContDiff BoundedContinuousFunction
set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace LSV.PositiveFactor.Scaffold
noncomputable section
open LSV.Heston LSV.HestonPreparation OriginalLSVCoefficientValues
variable {A : LocalVariance} {P : PositiveParameters}
variable (F : PositiveInput A P) (μ : ProbabilityMeasure (ℝ × ℝ)) (I : PositiveInitialData P μ)
variable {q : Icc (0 : ℝ) A.T → ProbabilityMeasure ℝ}

def PositiveInput.outerPrice (n : ℕ) : PositiveSpaceTime → ℝ :=
  (F.coefficients n).wholeSpaceEffectiveVariance (F.outerDensity μ I n)

def PositiveInput.targetPrice (p : PositiveSpaceTime → ℝ) : PositiveSpaceTime → ℝ :=
  (F.coefficients 0).wholeSpaceEffectiveVariance p

def PositiveInput.outerFactor (n : ℕ) (w : PositiveSpaceTime) : ℝ :=
  positivePhysicalVariance (F.s (w.1,Real.exp w.2.2)) (epsilon n) (Real.exp w.2.2)

def PositiveInput.targetFactor (w : PositiveSpaceTime) : ℝ :=
  F.s (w.1,Real.exp w.2.2)^2*Real.exp w.2.2

def PositiveInput.physicalDriftOnLog (w : PositiveSpaceTime) : ℝ :=
  F.mu (w.1,Real.exp w.2.2)

theorem PositiveInput.outerFactor_eq (n : ℕ) (w : PositiveSpaceTime) :
    F.outerFactor n w = (F.logEta n (w.1,w.2.2))^2*(Real.exp w.2.2)^2 := by
  unfold PositiveInput.outerFactor PositiveInput.logEta positivePhysicalVariance
  rw [positiveLogEta_sq _ _ _ (Real.exp_pos _) (epsilon_pos n).le]
  ring

theorem PositiveInput.targetPrice_pos (p : PositiveSpaceTime → ℝ) (w : PositiveSpaceTime)
    (ht : w.1 ∈ Icc 0 A.T) : 0 < F.targetPrice p w := by
  change 0 < A.a (w.1,w.2.1)*Real.exp (F.logV w)/(F.coefficients 0).wholeSpaceConditionalMoment p (w.1,w.2.1)
  exact div_pos (mul_pos (A.amin_pos.trans_le (A.bounds w.1 ht w.2.1).1) (Real.exp_pos _))
    (positive_model_moment_pos (F.coefficients 0) p _)

theorem PositiveInput.primitive_price_flux (C : PrimitiveCommon F μ I q) :
    FluxConvergesL1 A.T
      (fun n w => F.outerPrice μ I (C.index n) w*F.outerDensity μ I (C.index n) w)
      (fun w => F.targetPrice C.density w*C.density w) := by
  let dn := fun n => F.coefficients (C.index n)
  let d := F.coefficients 0
  let pn := fun n => F.outerDensity μ I (C.index n)
  have hV : FluxConvergesL1 A.T (fun n w => Real.exp ((dn n).ell w)*pn n w)
      (fun w => Real.exp (d.ell w)*C.density w) := F.primitive_variance_flux μ I C
  have h := positive_completed_flux_L1 A.T dn d pn C.density C.measurable
    (fun n => (F.selected μ I F.sourceDerivatives (C.index n)).curve.measurable)
    C.nonnegative (fun n => (F.selected μ I F.sourceDerivatives (C.index n)).curve.nonnegative)
    (F.primitive_density_L1 μ I C) hV
  apply positive_price_flux_L1 A.T dn d pn C.density (fun _ => rfl) A.amax _ h
  filter_upwards [positive_cylinder_time A.T] with w hw
  change |A.a (w.1,w.2.1)| ≤ A.amax
  rw [abs_of_pos (A.amin_pos.trans_le (A.bounds w.1 hw w.2.1).1)]
  exact (A.bounds w.1 hw w.2.1).2

theorem PositiveInput.primitive_factor_flux (C : PrimitiveCommon F μ I q) :
    FluxConvergesL1 A.T
      (fun n w => F.outerFactor (C.index n) w*F.outerDensity μ I (C.index n) w)
      (fun w => F.targetFactor w*C.density w) := by
  have hm : Measurable (fun w : PositiveSpaceTime => F.s (w.1,Real.exp w.2.2)) :=
    F.s_measurable.comp (measurable_fst.prodMk measurable_snd.snd.exp)
  have hn (n : ℕ) : Measurable (F.outerFactor n) := by
    unfold PositiveInput.outerFactor positivePhysicalVariance
    exact ((hm.pow_const 2).mul (measurable_snd.snd.exp.pow_const 2)).div
      (measurable_snd.snd.exp.add_const _)
  have htarget : Measurable F.targetFactor := (hm.pow_const 2).mul measurable_snd.snd.exp
  apply F.primitive_square_envelope_L1 μ I C F.outerFactor F.targetFactor 0 2 (P.sPlus^4)
    (by linarith [P.nu_gt_one]) (by linarith [P.nu_gt_one]) (by positivity) hn htarget
  · exact ae_of_all _ (fun w => positive_physical_variance_tendsto _ _ (Real.exp_pos _)
      (fun n => epsilon (C.index n)) (positive_epsilon_tendsto_zero.comp C.strict_index.tendsto_atTop))
  · intro n t ht z
    let y := Real.exp z.2
    have hb := positive_physical_variance_bound (F.s (t,y)) P.sPlus (epsilon n) y
      (F.s_pos t ht y (Real.exp_pos _)).le (F.P2_values t ht y (Real.exp_pos _)).2
      (Real.exp_pos _) (epsilon_pos n).le
    have hsq := pow_le_pow_left₀ hb.1 hb.2 2
    change (positivePhysicalVariance (F.s (t,y)) (epsilon n) y)^2 ≤ _
    have he : Real.exp (2*z.2) = y^2 := by
      rw [show (2:ℝ)*z.2 = z.2+z.2 by ring,Real.exp_add]
      dsimp [y]
      ring
    rw [zero_mul,Real.exp_zero,he]
    calc
      _ ≤ (P.sPlus^2*y)^2 := hsq
      _ = P.sPlus^4*y^2 := by ring
      _ ≤ P.sPlus^4*(1+y^2) := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (by positivity)

theorem PositiveInput.primitive_drift_flux (C : PrimitiveCommon F μ I q) :
    FluxConvergesL1 A.T
      (fun n w => F.physicalDriftOnLog w*F.outerDensity μ I (C.index n) w)
      (fun w => F.physicalDriftOnLog w*C.density w) := by
  have hm : Measurable F.physicalDriftOnLog :=
    F.mu_measurable.comp (measurable_fst.prodMk measurable_snd.snd.exp)
  apply F.primitive_square_envelope_L1 μ I C (fun _ => F.physicalDriftOnLog) F.physicalDriftOnLog
    0 2 (2*P.Cmu^2) (by linarith [P.nu_gt_one]) (by linarith [P.nu_gt_one]) (by positivity)
    (fun _ => hm) hm (ae_of_all _ (fun _ => tendsto_const_nhds))
  intro n t ht z
  let y := Real.exp z.2
  have hb := (F.P1 t ht y (Real.exp_pos _)).2
  have hsq := pow_le_pow_left₀ (abs_nonneg _) hb 2
  rw [sq_abs] at hsq
  change (F.mu (t,y))^2 ≤ _
  have he : Real.exp (2*z.2) = y^2 := by
    rw [show (2:ℝ)*z.2 = z.2+z.2 by ring,Real.exp_add]
    dsimp [y]
    ring
  rw [zero_mul,Real.exp_zero,he]
  calc
    _ ≤ (P.Cmu*(1+y))^2 := hsq
    _ = P.Cmu^2*(1+y)^2 := by ring
    _ ≤ P.Cmu^2*(2*(1+y^2)) := mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (y-1)]) (sq_nonneg _)
    _ = _ := by ring

theorem PositiveInput.primitive_mixed_flux (C : PrimitiveCommon F μ I q) :
    FluxConvergesL1 A.T
      (fun n w => F.logRho w*Real.sqrt (F.outerPrice μ I (C.index n) w)*
        Real.sqrt (F.outerFactor (C.index n) w)*F.outerDensity μ I (C.index n) w)
      (fun w => F.logRho w*Real.sqrt (F.targetPrice C.density w)*Real.sqrt (F.targetFactor w)*C.density w) := by
  apply positive_mixed_flux_L1 A.T _ _ _ (fun _ => F.logRho) _ _ _ F.logRho C.nonnegative
    (fun n => (F.selected μ I F.sourceDerivatives (C.index n)).curve.nonnegative)
  · intro n
    filter_upwards [positive_cylinder_time A.T] with w hw
    exact ((F.selected μ I F.sourceDerivatives (C.index n)).curve.effectiveVariance_positive
      (F.selected μ I F.sourceDerivatives (C.index n)).fluxes w hw).le
  · intro n
    exact ae_of_all _ (fun w => by
      rw [F.outerFactor_eq]
      positivity)
  · exact (positive_cylinder_time A.T).mono (fun w hw => (F.targetPrice_pos C.density w hw).le)
  · exact ae_of_all _ (fun w => by unfold PositiveInput.targetFactor; positivity)
  · exact F.primitive_price_flux μ I C
  · exact F.primitive_factor_flux μ I C
  · exact fun _ => (F.coefficients 0).rho_measurable
  · exact (F.coefficients 0).rho_measurable
  · intro n
    exact (positive_cylinder_time A.T).mono (fun w hw =>
      (F.P4_values w.1 hw w.2.1 _ (Real.exp_pos _)).trans P.rhoStar_lt_one.le)
  · exact ae_of_all _ (fun _ => tendsto_const_nhds)

/-- Package the exact physical generator convergence, for each compact test,
without claiming the approximate martingale observations yet. -/
theorem PositiveInput.primitive_generator_flux (C : PrimitiveCommon F μ I q)
    (φ : ℝ×ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    FluxConvergesL1 A.T (fun n w => positiveGenerator (F.outerPrice μ I (C.index n))
      (F.outerFactor (C.index n)) (fun w => F.logRho w*Real.sqrt (F.outerPrice μ I (C.index n) w)*
        Real.sqrt (F.outerFactor (C.index n) w)) F.physicalDriftOnLog φ w*
        F.outerDensity μ I (C.index n) w)
      (fun w => positiveGenerator (F.targetPrice C.density) F.targetFactor
        (fun w => F.logRho w*Real.sqrt (F.targetPrice C.density w)*Real.sqrt (F.targetFactor w))
        F.physicalDriftOnLog φ w*C.density w) :=
  positive_generator_flux_L1 A.T _ _ _ _ _ _ _ _ _ _
    (F.primitive_price_flux μ I C) (F.primitive_factor_flux μ I C)
    (F.primitive_mixed_flux μ I C) (F.primitive_drift_flux μ I C) φ hφ hc

end
end LSV.PositiveFactor.Scaffold
