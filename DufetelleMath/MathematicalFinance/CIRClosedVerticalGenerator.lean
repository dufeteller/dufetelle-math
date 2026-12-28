/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRGammaVerticalCoreAdjoint
import DufetelleMath.MathematicalFinance.CIRFiniteEnergyMeasure

/-! Return the weak vertical CIR flux to the generator for a closed energy density. -/

open Filter Function InnerProductSpace MeasureTheory ProbabilityTheory Set
open scoped ContDiff ENNReal RealInnerProductSpace

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 2600000

namespace DufetelleMath.MathematicalFinance

/-- The factor-direction derivative of a joint price-factor field. -/
noncomputable def cirFactorPartial (f : (ℝ × ℝ) → ℝ) (z : ℝ × ℝ) : ℝ :=
  fderiv ℝ f z (0,1)

private theorem contDiff_cirFactorPartial {f : (ℝ × ℝ) → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (cirFactorPartial f) :=
  ((contDiff_infty_iff_fderiv.mp hf).2).clm_apply contDiff_const

private theorem hasCompactSupport_cirFactorPartial {f : (ℝ × ℝ) → ℝ} (hfC : HasCompactSupport f) :
    HasCompactSupport (cirFactorPartial f) := by
  apply (hfC.fderiv (𝕜 := ℝ)).mono'
  intro z hz
  by_contra hn
  exact hz (by simp [cirFactorPartial,image_eq_zero_of_notMem_tsupport hn])

private theorem cirFactorPartial_eq_deriv (f : (ℝ × ℝ) → ℝ) (hf : Differentiable ℝ f) (x y : ℝ) :
    cirFactorPartial f (x,y) = deriv (fun v => f (x,v)) y := by
  have h := (hf (x,y)).hasFDerivAt.comp_hasDerivAt y ((hasDerivAt_const y x).prodMk (hasDerivAt_id y))
  exact h.deriv.symm

private theorem compact_smooth_core_slice (u : cirInteriorTests) (x : ℝ) :
    HasCompactSupport (fun y => u.val (x,y)) ∧ tsupport (fun y => u.val (x,y)) ⊆ Ioi 0 := by
  have hs : tsupport (fun y => u.val (x,y)) ⊆ (fun y : ℝ => (x,y)) ⁻¹' tsupport u.val := by
    apply closure_minimal _ ((isClosed_tsupport _).preimage (continuous_const.prodMk continuous_id))
    intro y hy
    exact subset_tsupport _ hy
  constructor
  · have hs' : tsupport (fun y => u.val (x,y)) ⊆ Prod.snd '' tsupport u.val :=
      fun y hy => ⟨(x,y),hs hy,rfl⟩
    exact (u.prop.2.1.image continuous_snd).of_isClosed_subset (isClosed_tsupport _) hs'
  · exact fun y hy => u.prop.2.2 (hs hy)

noncomputable local instance cirVerticalGeneratorGraphGroup (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedAddCommGroup ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedAddCommGroup

noncomputable local instance cirVerticalGeneratorGraphSpace (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedSpace ℝ ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedSpace

variable {ν rate : ℝ} (hν : 0 < ν) (hr : 0 < rate) (j : ℝ)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j false)]

local notation "μ" => cirEnergyMeasure ν rate j false
local notation "C[" i "]" => cirClosedEnergyGraph_component ν rate μ i
local notation "V" => (cirClosedEnergyGraph ν rate μ : Type)

include hν hr in
/-- The equilibrium vertical weak current is the physical CIR generator
on the full closed light graph. The compact smooth test may reach zero. -/
theorem integral_cirClosedVerticalGenerator_eq_flux (u : V) (v : (ℝ × ℝ) → ℝ)
    (hv : ContDiff ℝ ∞ v) (hvC : HasCompactSupport v) :
    (∫ z, C[0] u z*((ν-rate*z.2)*cirFactorPartial v z+z.2*cirFactorPartial (cirFactorPartial v) z) ∂μ) =
      -(∫ z, C[2] u z*(Real.sqrt z.2*cirFactorPartial v z) ∂μ) := by
  let p (z : ℝ × ℝ) := (ν-rate*z.2)*cirFactorPartial v z+z.2*cirFactorPartial (cirFactorPartial v) z
  let q (z : ℝ × ℝ) := Real.sqrt z.2*cirFactorPartial v z
  have hV := (contDiff_cirFactorPartial hv).continuous
  have hV₂ := (contDiff_cirFactorPartial (contDiff_cirFactorPartial hv)).continuous
  have hVc := hasCompactSupport_cirFactorPartial hvC
  have hp : MemLp p 2 μ := by
    have hc : Continuous p := ((show Continuous (fun z : ℝ × ℝ => ν-rate*z.2) by fun_prop).mul hV).add
      (continuous_snd.mul hV₂)
    exact hc.memLp_of_hasCompactSupport (hVc.mul_left.add (hasCompactSupport_cirFactorPartial hVc).mul_left)
  have hq : MemLp q 2 μ := ((Real.continuous_sqrt.comp continuous_snd).mul hV).memLp_of_hasCompactSupport hVc.mul_left
  let p₂ := hp.toLp p
  let q₂ := hq.toLp q
  have hCore (w : cirInteriorTests) :
      let U := cirInteriorTestOnGraph ν rate μ w
      ⟪C[0] U,p₂⟫_ℝ = -⟪C[2] U,q₂⟫_ℝ := by
    intro U
    rw [L2.inner_def,L2.inner_def]
    simp only [Real.inner_apply]
    let A (z : ℝ × ℝ) := w.val z*p z
    let B (z : ℝ × ℝ) := (Real.sqrt z.2*cirFactorPartial w.val z)*q z
    have hA : (∫ z, C[0] U z*p₂ z ∂μ) = ∫ z, A z ∂μ := by
      apply integral_congr_ae
      filter_upwards [cirClosedEnergyGraph_component_on_test ν rate μ 0 w,hp.coeFn_toLp] with z h₀ h₁
      change C[0] U z = w.val z at h₀
      rw [h₀,h₁]
    have hB : (∫ z, C[2] U z*q₂ z ∂μ) = ∫ z, B z ∂μ := by
      apply integral_congr_ae
      filter_upwards [cirClosedEnergyGraph_component_on_test ν rate μ 2 w,hq.coeFn_toLp] with z h₀ h₁
      change C[2] U z = Real.sqrt z.2*cirFactorPartial w.val z at h₀
      rw [h₀,h₁]
    rw [hA,hB]
    let κ := volume.withDensity (ENNReal.ofReal ∘ cirPriceBandWeight j)
    let γ := gammaMeasure ν rate
    let _ : IsProbabilityMeasure γ := isProbabilityMeasure_gammaMeasure hν hr
    let _ : IsFiniteMeasure κ := cirPriceBandMeasure_finite j
    have hμ : μ = κ.prod γ := cirLightEnergyMeasure_eq_prod ν rate j
    have hiA : Integrable A μ := by
      refine (Lp.memLp (C[0] U)).integrable_mul (Lp.memLp p₂) |>.congr ?_
      filter_upwards [cirClosedEnergyGraph_component_on_test ν rate μ 0 w,hp.coeFn_toLp] with z h₀ h₁
      change C[0] U z = w.val z at h₀
      change C[0] U z*p₂ z = A z
      rw [h₀,h₁]
    have hiB : Integrable B μ := by
      refine (Lp.memLp (C[2] U)).integrable_mul (Lp.memLp q₂) |>.congr ?_
      filter_upwards [cirClosedEnergyGraph_component_on_test ν rate μ 2 w,hq.coeFn_toLp] with z h₀ h₁
      change C[2] U z = Real.sqrt z.2*cirFactorPartial w.val z at h₀
      change C[2] U z*q₂ z = B z
      rw [h₀,h₁]
    rw [hμ] at hiA hiB ⊢
    rw [integral_prod A hiA,integral_prod B hiB,← integral_neg]
    apply integral_congr_ae (ae_of_all _ fun x => ?_)
    let Uₓ (y : ℝ) := w.val (x,y)
    let Vₓ (y : ℝ) := v (x,y)
    have hUₓ : ContDiff ℝ ∞ Uₓ := w.prop.1.comp (contDiff_const.prodMk contDiff_id)
    have hVₓ : ContDiff ℝ ∞ Vₓ := hv.comp (contDiff_const.prodMk contDiff_id)
    have hUw (y : ℝ) : cirFactorPartial w.val (x,y) = deriv Uₓ y :=
      cirFactorPartial_eq_deriv _ (w.prop.1.differentiable (by simp)) x y
    have hVw (y : ℝ) : cirFactorPartial v (x,y) = deriv Vₓ y :=
      cirFactorPartial_eq_deriv _ (hv.differentiable (by simp)) x y
    have hVVw (y : ℝ) : cirFactorPartial (cirFactorPartial v) (x,y) = deriv (deriv Vₓ) y :=
      (cirFactorPartial_eq_deriv _ ((contDiff_cirFactorPartial hv).differentiable (by simp)) x y).trans
        (congrArg (fun g : ℝ → ℝ => deriv g y) (funext hVw))
    obtain ⟨hC,hS⟩ := compact_smooth_core_slice w x
    have he := integral_cirGammaVerticalGenerator_eq_coreGradient hν hr Uₓ Vₓ hUₓ hC hS hVₓ
    dsimp only at he
    rw [← integral_neg] at he
    rw [← show (fun y => A (x,y)) = (fun y => Uₓ y*((ν-rate*y)*deriv Vₓ y+y*deriv (deriv Vₓ) y)) by
      funext y; simp only [A,p,Uₓ,hVw,hVVw],
      ← show (fun y => -B (x,y)) = (fun y => -((Real.sqrt y*deriv Uₓ y)*(Real.sqrt y*deriv Vₓ y))) by
      funext y; simp only [B,q,hUw,hVw]] at he
    simpa only [integral_neg] using he
  have hClosed : IsClosed {g : V | ⟪C[0] g,p₂⟫_ℝ = -⟪C[2] g,q₂⟫_ℝ} :=
    isClosed_eq ((C[0]).continuous.inner continuous_const) ((C[2]).continuous.inner continuous_const).neg
  have hu : ⟪C[0] u,p₂⟫_ℝ = -⟪C[2] u,q₂⟫_ℝ :=
    (denseRange_cirInteriorTestOnGraph ν rate μ).induction_on u hClosed hCore
  rw [L2.inner_def,L2.inner_def] at hu
  simp only [Real.inner_apply] at hu
  have hP : (∫ z, C[0] u z*p₂ z ∂μ) = ∫ z, C[0] u z*p z ∂μ :=
    integral_congr_ae (hp.coeFn_toLp.mono fun z hz => congrArg (C[0] u z*·) hz)
  have hQ : (∫ z, C[2] u z*q₂ z ∂μ) = ∫ z, C[2] u z*q z ∂μ :=
    integral_congr_ae (hq.coeFn_toLp.mono fun z hz => congrArg (C[2] u z*·) hz)
  rw [hP,hQ] at hu
  exact hu

end DufetelleMath.MathematicalFinance
