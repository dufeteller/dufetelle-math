/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Probability.Distributions.Gaussian.Real

/-! Terminal densities and scores for monotone images of a standard Gaussian. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal Topology

set_option autoImplicit false

namespace DufetelleMath.MathematicalFinance

/-- The standard Gaussian integration-by-parts weight in its Gaussian
coordinate, expressed using the value and first derivative of its input. -/
def gaussianIntegrationByPartsWeight (g value slope : ℝ) : ℝ := g*value-slope

/-- Density of a monotone terminal image of a standard Gaussian. -/
noncomputable def gaussianTransportDensity (g J : ℝ) : ℝ := gaussianPDFReal 0 1 g/J

/-- The Gaussian transport density integrates bounded Borel payoffs in
terminal coordinates by one-dimensional change of variables. -/
theorem integral_gaussian_terminal_transport (F : ℝ ≃o ℝ) (J : ℝ → ℝ)
    (hF : ∀ x, HasDerivAt F (J x) x) (hJ : ∀ x, 0 < J x) (payoff : ℝ → ℝ) :
    (∫ x,payoff (F x) ∂gaussianReal 0 1) =
      ∫ y,gaussianTransportDensity (F.symm y) (J (F.symm y))*payoff y := by
  let Q := fun y => gaussianTransportDensity (F.symm y) (J (F.symm y))*payoff y
  have h := integral_image_eq_integral_abs_deriv_smul (s := univ) MeasurableSet.univ
    (fun x _ => (hF x).hasDerivWithinAt) F.injective.injOn Q
  have hS : F '' (univ : Set ℝ) = univ := by rw [image_univ,F.surjective.range_eq]
  rw [hS,setIntegral_univ,setIntegral_univ] at h
  rw [integral_gaussianReal_eq_integral_smul (by norm_num : (1 : ℝ≥0) ≠ 0),h]
  apply integral_congr_ae
  refine ae_of_all _ (fun x => ?_)
  simp only [smul_eq_mul,Q,gaussianTransportDensity,abs_of_pos (hJ x),F.symm_apply_apply]
  field_simp [(hJ x).ne']

private theorem hasDerivAt_standard_gaussian_pdf (x : ℝ) :
    HasDerivAt (gaussianPDFReal 0 1) (-(x*gaussianPDFReal 0 1 x)) x := by
  have hSq : HasDerivAt (fun y : ℝ => -(y^2)/2) (-(2*x)/2) x := by
    have h := (((hasDerivAt_id x).pow 2).neg).div_const 2
    convert h using 1
    · rfl
    · norm_num
  have hE := hSq.exp.const_mul (Real.sqrt (2*Real.pi))⁻¹
  convert hE using 1
  · funext y
    simp only [gaussianPDFReal,NNReal.coe_one,sub_zero,mul_one]
  · simp only [gaussianPDFReal,NNReal.coe_one,sub_zero,mul_one]
    ring

/-- At a fixed terminal coordinate the height derivative of the
transported Gaussian density is the Gaussian score of Zₖ/J. -/
theorem hasDerivAt_gaussianTransportDensity_score
    {g j : ℝ → ℝ} {θ J Zk Jk Jg : ℝ} (hJ : 0 < J) (hj : j θ = J)
    (hg : HasDerivAt g (-Zk/J) θ)
    (hDj : HasDerivAt j (Jk-Jg*Zk/J) θ) :
    HasDerivAt (fun u => gaussianTransportDensity (g u) (j u))
      (gaussianTransportDensity (g θ) J*
        gaussianIntegrationByPartsWeight (g θ) (Zk/J) ((Jk*J-Zk*Jg)/J^2)) θ := by
  have he := ((hasDerivAt_standard_gaussian_pdf (g θ)).comp θ hg).div hDj (hj.symm ▸ hJ.ne')
  convert he using 1
  · rfl
  · simp only [hj,gaussianTransportDensity,gaussianIntegrationByPartsWeight,Function.comp_apply]
    field_simp [hJ.ne']

/-- At a fixed terminal coordinate the negative derivative of a transported
Gaussian flux is its Gaussian integration-by-parts weight. -/
theorem hasDerivAt_gaussianTransportDensity_flux
    {g j b : ℝ → ℝ} {r J Jg Bg : ℝ} (hJ : 0 < J) (hj : j r = J)
    (hg : HasDerivAt g J⁻¹ r)
    (hDj : HasDerivAt j (Jg/J) r) (hDb : HasDerivAt b (Bg/J) r) :
    HasDerivAt (fun y => gaussianTransportDensity (g y) (j y)*b y)
      (-(gaussianTransportDensity (g r) J*
        gaussianIntegrationByPartsWeight (g r) (b r/J) ((Bg*J-b r*Jg)/J^2))) r := by
  have hQ := ((hasDerivAt_standard_gaussian_pdf (g r)).comp r hg).div hDj (hj.symm ▸ hJ.ne')
  have h := hQ.mul hDb
  convert h using 1
  · rfl
  · simp only [hj,gaussianTransportDensity,gaussianIntegrationByPartsWeight,Function.comp_apply,Pi.div_apply]
    field_simp [hJ.ne']
    ring

/-- The mixed terminal flux expands the derivative of the product
inside the Gaussian integration-by-parts weight. -/
theorem gaussianTransport_mixed_flux_identity
    {g J Zk Zl Zkl Jk Jl Jg : ℝ} (hJ : J ≠ 0) :
    gaussianIntegrationByPartsWeight g (Zk/J) ((Jk*J-Zk*Jg)/J^2)*Zl
        +(Zkl-Jl*Zk/J) =
      Zkl+gaussianIntegrationByPartsWeight g (Zk*Zl/J) (((Jk*Zl+Zk*Jl)*J-Zk*Zl*Jg)/J^2) := by
  dsimp only [gaussianIntegrationByPartsWeight]
  field_simp [hJ]
  ring


/-- A terminal response with a uniform positive derivative is onto and
has a differentiable inverse, whose derivative is the reciprocal Jacobian. -/
theorem exists_gaussianTerminal_orderIso {F J : ℝ → ℝ}
    (hF : ∀ x, HasDerivAt F (J x) x) {m : ℝ} (hm : 0 < m) (hJ : ∀ x, m ≤ J x) :
    ∃ A : ℝ ≃o ℝ, (A : ℝ → ℝ) = F ∧ ∀ r, HasDerivAt A.symm ((J (A.symm r))⁻¹) r := by
  have hFC : Continuous F := continuous_iff_continuousAt.mpr (fun x => (hF x).continuousAt)
  have hMono : StrictMono F := strictMono_of_hasDerivAt_pos hF (fun x => hm.trans_le (hJ x))
  let G := fun x : ℝ => F x-m*x
  have hG (x : ℝ) : HasDerivAt G (J x-m) x := by
    have hM : HasDerivAt (fun y : ℝ => m*y) m x := by
      simpa only [id_eq,mul_one] using (hasDerivAt_id x).const_mul m
    exact (hF x).sub hM
  have hGM : Monotone G := monotone_of_deriv_nonneg
    (fun x => (hG x).differentiableAt) (fun x => by rw [(hG x).deriv]; exact sub_nonneg.mpr (hJ x))
  have hSurj : Function.Surjective F := by
    intro r
    let x := (|r-F 0|+1)/m
    have hx : 0 < x := div_pos (by positivity) hm
    have hLo := hGM (show -x ≤ 0 by linarith only [hx])
    have hHi := hGM hx.le
    have hEx : m*x = |r-F 0|+1 := by dsimp only [x]; field_simp
    have hLeft : F (-x) ≤ r := by
      change F (-x)-m*(-x) ≤ F 0-m*0 at hLo
      linarith only [hLo,hEx,neg_abs_le (r-F 0)]
    have hRight : r ≤ F x := by
      change F 0-m*0 ≤ F x-m*x at hHi
      linarith only [hHi,hEx,le_abs_self (r-F 0)]
    obtain ⟨y,_,hy⟩ := intermediate_value_Icc (show -x ≤ x by linarith only [hx])
      hFC.continuousOn ⟨hLeft,hRight⟩
    exact ⟨y,hy⟩
  let A := hMono.orderIsoOfSurjective F hSurj
  refine ⟨A,rfl,?_⟩
  intro r
  exact (hF (A.symm r)).of_local_left_inverse A.symm.continuous.continuousAt
    (hm.trans_le (hJ (A.symm r))).ne' (Eventually.of_forall A.apply_symm_apply)


end DufetelleMath.MathematicalFinance
