/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRHeavyWeakTestWeight
import DufetelleMath.MathematicalFinance.CIRWeightedHardy

/-! The heavy value pivot controls the light square-root-factor state. -/

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal RealInnerProductSpace

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 2300000

namespace DufetelleMath.MathematicalFinance

variable {ν rate : ℝ} (hν : 1 < ν) (hr : 0 < rate) (j : ℝ)

local notation "μ₀" => cirEnergyMeasure ν rate j false
local notation "μ₁" => cirEnergyMeasure ν rate j true
local notation "H₀" => (Lp ℝ 2 μ₀ : Type)
local notation "H₁" => (Lp ℝ 2 μ₁ : Type)

include hν hr

private theorem lightEnergy_ac_heavy : μ₀ ≪ μ₁ := Measure.absolutelyContinuous_of_le (by
  rw [cirLightEnergyMeasure_eq_prod]
  exact cirLightMeasure_le hν hr j true)

private theorem heavyPivotSquare (f : H₁) : Integrable (fun z : ℝ × ℝ => (1+z.2)*(f z)^2) μ₀ ∧
    ∫ z, (1+z.2)*(f z)^2 ∂μ₀ = ‖f‖^2 := by
  let w (z : ℝ × ℝ) := ENNReal.ofReal (1+z.2)
  have hw : Measurable w := by dsimp [w]; fun_prop
  have hw' : ∀ᵐ z ∂μ₀, w z < ⊤ := ae_of_all _ fun _ => ENNReal.ofReal_lt_top
  let s (z : ℝ × ℝ) := (f z)^2
  have hs : Integrable s μ₁ := (Lp.memLp f).integrable_sq
  have hμ : μ₁ = (μ₀).withDensity w := cirHeavyEnergyMeasure_eq_withDensity (lt_trans zero_lt_one hν) hr j
  have hs₀ : Integrable s ((μ₀).withDensity w) := hμ ▸ hs
  have hWeight : (fun z => (w z).toReal • s z) =ᵐ[μ₀] fun z => (1+z.2)*(f z)^2 := by
    filter_upwards [cirEnergyMeasure_ae_factor_pos (rate := rate) hν j false] with z hz
    change (ENNReal.ofReal (1+z.2)).toReal*((f z)^2) = _
    rw [ENNReal.toReal_ofReal (by linarith)]
  refine ⟨((integrable_withDensity_iff_integrable_smul' hw hw').mp hs₀).congr hWeight,?_⟩
  calc
    _ = ∫ z, (w z).toReal • s z ∂μ₀ := integral_congr_ae hWeight.symm
    _ = ∫ z, s z ∂((μ₀).withDensity w) := (integral_withDensity_eq_integral_toReal_smul hw hw' s).symm
    _ = ∫ z, s z ∂μ₁ := congrArg (fun μ : Measure (ℝ × ℝ) => ∫ z, s z ∂μ) hμ.symm
    _ = ‖f‖^2 := by
      rw [← real_inner_self_eq_norm_sq,L2.inner_def]
      apply integral_congr_ae
      exact ae_of_all _ fun _ => by simp [s,pow_two]

private theorem memLp_heavyPivotSqrtFactor (f : H₁) : MemLp (fun z : ℝ × ℝ => Real.sqrt z.2*f z) 2 μ₀ := by
  have hAC := lightEnergy_ac_heavy hν hr j
  have hm := (Real.continuous_sqrt.comp continuous_snd).aestronglyMeasurable.mul ((Lp.aestronglyMeasurable f).mono_ac hAC)
  apply (memLp_two_iff_integrable_sq hm).mpr
  refine (heavyPivotSquare hν hr j f).1.mono' (hm.pow 2) ?_
  filter_upwards [cirEnergyMeasure_ae_factor_pos (rate := rate) hν j false] with z hz
  change ‖(Real.sqrt z.2*f z)^2‖ ≤ (1+z.2)*(f z)^2
  rw [Real.norm_of_nonneg (sq_nonneg _),mul_pow,Real.sq_sqrt hz.le]
  exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)

private noncomputable def heavyPivotSqrtValue (f : H₁) : H₀ :=
  (memLp_heavyPivotSqrtFactor hν hr j f).toLp (fun z => Real.sqrt z.2*f z)

private theorem heavyPivotSqrtValue_ae (f : H₁) :
    heavyPivotSqrtValue hν hr j f =ᵐ[μ₀] fun z => Real.sqrt z.2*f z :=
  (memLp_heavyPivotSqrtFactor hν hr j f).coeFn_toLp

private theorem norm_heavyPivotSqrtValue_le (f : H₁) : ‖heavyPivotSqrtValue hν hr j f‖ ≤ ‖f‖ := by
  let u := heavyPivotSqrtValue hν hr j f
  have hU : (∫ z, (u z)^2 ∂μ₀) = ‖u‖^2 := by
    rw [← real_inner_self_eq_norm_sq,L2.inner_def]
    exact integral_congr_ae (ae_of_all _ fun _ => by simp [pow_two])
  have hI : Integrable (fun z => (Real.sqrt z.2*f z)^2) μ₀ :=
    (memLp_heavyPivotSqrtFactor hν hr j f).integrable_sq
  have hh := heavyPivotSquare hν hr j f
  have he : ‖u‖^2 = ∫ z, (Real.sqrt z.2*f z)^2 ∂μ₀ :=
    hU.symm.trans (integral_congr_ae ((heavyPivotSqrtValue_ae hν hr j f).mono fun _ hz => congrArg (·^2) hz))
  have hle : (∫ z, (Real.sqrt z.2*f z)^2 ∂μ₀) ≤ ∫ z, (1+z.2)*(f z)^2 ∂μ₀ := by
    apply integral_mono_ae hI hh.1
    filter_upwards [cirEnergyMeasure_ae_factor_pos (rate := rate) hν j false] with z hz
    rw [mul_pow,Real.sq_sqrt hz.le]
    exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (he.le.trans (hle.trans hh.2.le))

/-- Multiplication by `√y` maps the heavy pivot contractedly to the
light pivot. This estimate needs no control of a factor gradient. -/
noncomputable def cirHeavyPivotSqrtFactor : H₁ →L[ℝ] H₀ := by
  let Q : H₁ →ₗ[ℝ] H₀ := {
    toFun := heavyPivotSqrtValue hν hr j
    map_add' f g := by
      apply Lp.ext
      have hAC := lightEnergy_ac_heavy hν hr j
      filter_upwards [heavyPivotSqrtValue_ae hν hr j (f+g),heavyPivotSqrtValue_ae hν hr j f,
        heavyPivotSqrtValue_ae hν hr j g,hAC.ae_eq (Lp.coeFn_add f g),
        Lp.coeFn_add (heavyPivotSqrtValue hν hr j f) (heavyPivotSqrtValue hν hr j g)] with z hfg hf hg ha hh
      rw [hfg,hh,Pi.add_apply,ha,Pi.add_apply,hf,hg,mul_add]
    map_smul' c f := by
      apply Lp.ext
      have hAC := lightEnergy_ac_heavy hν hr j
      filter_upwards [heavyPivotSqrtValue_ae hν hr j (c • f),heavyPivotSqrtValue_ae hν hr j f,
        hAC.ae_eq (Lp.coeFn_smul c f),Lp.coeFn_smul c (heavyPivotSqrtValue hν hr j f)] with z hcf hf hs hh
      change heavyPivotSqrtValue hν hr j (c • f) z = (c • heavyPivotSqrtValue hν hr j f) z
      rw [hcf,hh,hs,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,hf]
      ring }
  exact Q.mkContinuous 1 fun f => (norm_heavyPivotSqrtValue_le hν hr j f).trans_eq (one_mul _).symm

theorem cirHeavyPivotSqrtFactor_ae (f : H₁) :
    cirHeavyPivotSqrtFactor hν hr j f =ᵐ[μ₀] fun z => Real.sqrt z.2*f z :=
  heavyPivotSqrtValue_ae hν hr j f

theorem norm_cirHeavyPivotSqrtFactor_le : ‖cirHeavyPivotSqrtFactor hν hr j‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f =>
    (norm_heavyPivotSqrtValue_le hν hr j f).trans_eq (one_mul _).symm

end DufetelleMath.MathematicalFinance
