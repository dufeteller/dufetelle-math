/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRClosedTransportEnergy
import DufetelleMath.MathematicalFinance.CIRFiniteEnergyMeasure
import DufetelleMath.MathematicalFinance.CIRPriceShiftWeight
import Foundations.Analysis.WeightedDistribution

/-! Price integration by parts on the light CIR graph, including tests at zero factor. -/

open Filter InnerProductSpace MeasureTheory ProbabilityTheory
open scoped ContDiff ENNReal RealInnerProductSpace

set_option autoImplicit false

namespace DufetelleMath.MathematicalFinance

private theorem cirPriceAdjoint_weight_deriv (j x : ℝ) :
    HasDerivAt (cirPriceBandWeight j) (cirPriceBandWeight j x * cirPriceBandScore j x) x := by
  have hd := (cirPriceBandWeight_logDeriv j x).1.exp
  have he : (fun t => Real.exp (Real.log (cirPriceBandWeight j t))) = cirPriceBandWeight j :=
    funext fun _ => Real.exp_log (Real.exp_pos _)
  rw [he, Real.exp_log (show 0 < cirPriceBandWeight j x from Real.exp_pos _)] at hd
  exact hd

local notation "κ[" j "]" => volume.withDensity (ENNReal.ofReal ∘ cirPriceBandWeight j)

private theorem integral_cirPriceAdjoint_slice (j : ℝ) (v : cirInteriorTests)
    (f g : ℝ × ℝ → ℝ) (hf : Continuous f) (hg : Continuous g)
    (hd : ∀ x y, HasDerivAt (fun r => f (r,y)) (g (x,y)) x)
    (y a : ℝ) (ha : 0 ≤ a) :
    (∫ x, v.val (x,y) * (a * (g (x,y) + cirPriceBandScore j x * f (x,y))) ∂κ[j]) =
      -(∫ x, (Real.sqrt a * fderiv ℝ v.val (x,y) (1,0)) * (Real.sqrt a * f (x,y)) ∂κ[j]) := by
  let U (x : ℝ) := v.val (x,y)
  let W := cirPriceBandWeight j
  let F (x : ℝ) := W x * (a * f (x,y))
  let G (x : ℝ) := W x * (a * (g (x,y) + cirPriceBandScore j x * f (x,y)))
  have hU : ContDiff ℝ 1 U := (v.prop.1.of_le (by simp)).comp (contDiff_id.prodMk contDiff_const)
  have cU : HasCompactSupport U := v.prop.2.1.comp_isClosedEmbedding
    (g := fun x : ℝ => (x,y)) ⟨isEmbedding_prodMkLeft y, (isClosedMap_prodMk_right y).isClosed_range⟩
  have dU (x : ℝ) : deriv U x = fderiv ℝ v.val (x,y) (1,0) :=
    ((v.prop.1.differentiable (by simp) (x,y)).hasFDerivAt.comp_hasDerivAt x
      ((hasDerivAt_id x).prodMk (hasDerivAt_const x y))).deriv
  have hW : Continuous W := (contDiff_cirPriceBandWeight j).continuous
  have hxy : Continuous (fun x : ℝ => (x,y)) := continuous_id.prodMk continuous_const
  have hF : Continuous F := hW.mul (continuous_const.mul (hf.comp hxy))
  have hG : Continuous G := hW.mul (continuous_const.mul
    ((hg.comp hxy).add ((cirPriceBandScore_lipschitz j).continuous.mul (hf.comp hxy))))
  have dF (x : ℝ) : HasDerivAt F (G x) x := by
    refine ((cirPriceAdjoint_weight_deriv j x).fun_mul ((hd x y).const_mul a)).congr_deriv ?_
    dsimp only [G,W]
    ring
  have hparts := integral_mul_deriv_eq_deriv_mul_of_integrable
    (fun x _ => (hU.differentiable (by simp) x).hasDerivAt) (fun x _ => dF x)
    ((hU.continuous.mul hG).integrable_of_hasCompactSupport cU.mul_right)
    ((hU.continuous_deriv_one.mul hF).integrable_of_hasCompactSupport cU.deriv.mul_right)
    ((hU.continuous.mul hF).integrable_of_hasCompactSupport cU.mul_right)
  have hLeb (b : ℝ → ℝ) : (∫ x, b x ∂κ[j]) = ∫ x, W x * b x :=
    LSV.integral_weighted_measure W b hW.aemeasurable (ae_of_all _ fun _ => Real.exp_nonneg _)
  rw [hLeb,hLeb]
  refine Eq.trans (integral_congr_ae (ae_of_all _ fun x => ?_)) (hparts.trans ?_)
  · exact mul_left_comm _ _ _
  · apply congrArg Neg.neg
    apply integral_congr_ae
    exact ae_of_all _ fun x => by
      dsimp only [F]
      rw [dU,mul_mul_mul_comm (Real.sqrt a) _ (Real.sqrt a),Real.mul_self_sqrt ha]
      ring

variable {ν rate : ℝ} (hν : 1 < ν) (hr : 0 < rate) (j : ℝ)

local notation "μ" => cirEnergyMeasure ν rate j false

include hν hr in
private theorem integral_cirPriceAdjoint_prod (A B : ℝ × ℝ → ℝ)
    (hA : Integrable A μ) (hB : Integrable B μ)
    (hs : ∀ y, 0 ≤ y → (∫ x, A (x,y) ∂κ[j]) = -(∫ x, B (x,y) ∂κ[j])) :
    (∫ z, A z ∂μ) = -(∫ z, B z ∂μ) := by
  let : IsFiniteMeasure κ[j] := cirPriceBandMeasure_finite j
  let : IsProbabilityMeasure (gammaMeasure ν rate) :=
    isProbabilityMeasure_gammaMeasure (zero_lt_one.trans hν) hr
  rw [cirLightEnergyMeasure_eq_prod] at hA hB ⊢
  rw [integral_prod_symm A hA, integral_prod_symm B hB, ← integral_neg]
  exact integral_congr_ae ((ae_nonneg_gammaMeasure ν rate).mono hs)

variable [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j false)]

local notation "S[" i "]" => cirClosedEnergyGraph_component ν rate μ i
local notation "V" => (cirClosedEnergyGraph ν rate μ : Type)

private theorem continuous_cirPriceAdjoint_pair (i : Fin 3) {p : ℝ × ℝ → ℝ} (hp : MemLp p 2 μ) :
    Continuous (fun u : V => ∫ z, S[i] u z * p z ∂μ) := by
  have hc : Continuous (fun u : V => ⟪S[i] u,hp.toLp p⟫_ℝ) :=
    (S[i]).continuous.inner continuous_const
  refine hc.congr fun u => ?_
  rw [L2.inner_def]
  exact integral_congr_ae (hp.coeFn_toLp.mono fun z hz => by simp only [Real.inner_apply,hz])

include hν hr in
/-- The price derivative on the closed light graph is adjoint to the negative
score-corrected derivative, even for tests reaching the zero-factor boundary. -/
theorem integral_cirClosedPriceAdjoint_eq_flux (u : V) (f g : ℝ × ℝ → ℝ)
    (hf : Continuous f) (hg : Continuous g) (cf : HasCompactSupport f) (cg : HasCompactSupport g)
    (hd : ∀ x y, HasDerivAt (fun r => f (r,y)) (g (x,y)) x) :
    (∫ z, S[0] u z * ((rate*z.2/ν) * (g z + cirPriceBandScore j z.1 * f z)) ∂μ) =
      -(∫ z, S[1] u z * (Real.sqrt (rate*z.2/ν) * f z) ∂μ) := by
  let p (z : ℝ × ℝ) := (rate*z.2/ν) * (g z + cirPriceBandScore j z.1 * f z)
  let q (z : ℝ × ℝ) := Real.sqrt (rate*z.2/ν) * f z
  have hm : Continuous (fun z : ℝ × ℝ => rate*z.2/ν) := by fun_prop
  have hscore := (cirPriceBandScore_lipschitz j).continuous.comp (continuous_fst (Y := ℝ))
  have hp : MemLp p 2 μ := (hm.mul (hg.add (hscore.mul hf))).memLp_of_hasCompactSupport
    (cg.add cf.mul_left).mul_left
  have hq : MemLp q 2 μ := ((Real.continuous_sqrt.comp hm).mul hf).memLp_of_hasCompactSupport cf.mul_left
  have hc := isClosed_eq (continuous_cirPriceAdjoint_pair j 0 hp) (continuous_cirPriceAdjoint_pair j 1 hq).neg
  refine (denseRange_cirInteriorTestOnGraph ν rate μ).induction_on u hc ?_
  intro v
  let U := cirInteriorTestOnGraph ν rate μ v
  let X (z : ℝ × ℝ) := Real.sqrt (rate*z.2/ν) * fderiv ℝ v.val z (1,0)
  have h₀ : S[0] U =ᵐ[μ] v.val := cirClosedEnergyGraph_component_on_test ν rate μ 0 v
  have h₁ : S[1] U =ᵐ[μ] X := cirClosedEnergyGraph_component_on_test ν rate μ 1 v
  change (∫ z, S[0] U z * p z ∂μ) = -(∫ z, S[1] U z * q z ∂μ)
  rw [integral_congr_ae (h₀.mono fun z hz => congrArg (· * p z) hz),
    integral_congr_ae (h₁.mono fun z hz => congrArg (· * q z) hz)]
  exact integral_cirPriceAdjoint_prod hν hr j (fun z => v.val z * p z) (fun z => X z * q z)
    (((Lp.memLp _).ae_eq h₀).integrable_mul hp) (((Lp.memLp _).ae_eq h₁).integrable_mul hq)
    (fun y hy => integral_cirPriceAdjoint_slice j v f g hf hg hd y (rate*y/ν)
      (div_nonneg (mul_nonneg hr.le hy) (zero_lt_one.trans hν).le))

end DufetelleMath.MathematicalFinance
