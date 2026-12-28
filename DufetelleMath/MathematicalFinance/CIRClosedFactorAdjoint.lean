/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRClosedTransportEnergy
import DufetelleMath.MathematicalFinance.CIRFiniteEnergyMeasure

/-! The adjoint of the weighted CIR factor gradient for tests smooth along factor fibres. -/

open Filter Function InnerProductSpace MeasureTheory ProbabilityTheory Set
open scoped ContDiff ENNReal RealInnerProductSpace

set_option autoImplicit false
set_option quotPrecheck false

namespace DufetelleMath.MathematicalFinance

private theorem integral_gamma_factor_balance {ν rate : ℝ} (hν : 0 < ν) (hr : 0 < rate)
    (F : ℝ → ℝ) (hF : ContDiff ℝ ∞ F) (hC : HasCompactSupport F)
    (hS : tsupport F ⊆ Ioi 0) :
    (∫ y, y * deriv F y + (ν - rate*y) * F y ∂gammaMeasure ν rate) = 0 := by
  let γ := gammaMeasure ν rate
  let _ : IsProbabilityMeasure γ := isProbabilityMeasure_gammaMeasure hν hr
  have iD : Integrable (fun y => y * deriv F y) γ :=
    (continuous_id.mul (contDiff_infty_iff_deriv.mp hF).2.continuous).integrable_of_hasCompactSupport
      hC.deriv.mul_left
  have iF : Integrable F γ := hF.continuous.integrable_of_hasCompactSupport hC
  have iM : Integrable (fun y => rate*y/ν * F y) γ :=
    (((continuous_const.mul continuous_id).div_const _).mul hF.continuous).integrable_of_hasCompactSupport
      hC.mul_left
  have iN : Integrable (fun y => ν * (rate*y/ν * F y - F y)) γ := (iM.sub iF).const_mul ν
  have h := integral_gamma_verticalMoment_eq hν hr F hF hC hS
  dsimp only at h
  rw [← integral_sub iM iF, ← integral_const_mul, ← sub_eq_zero,
    ← integral_sub iD iN] at h
  refine Eq.trans (integral_congr_ae (ae_of_all _ fun y => ?_)) h
  rw [mul_sub ν, ← mul_assoc ν, mul_div_cancel₀ _ hν.ne']
  ring

private theorem integral_gamma_factor_adjoint_core {ν rate : ℝ} (hν : 0 < ν) (hr : 0 < rate)
    (u d f g : ℝ → ℝ) (hu : ContDiff ℝ ∞ u) (hc : HasCompactSupport u)
    (hs : tsupport u ⊆ Ioi 0) (hu' : ∀ y, HasDerivAt u (d y) y)
    (hf : ContDiff ℝ ∞ f) (hf' : ∀ y, HasDerivAt f (g y) y) :
    (∫ y, u y * ((ν - rate*y) * f y + y * g y) +
      (Real.sqrt y * d y) * (Real.sqrt y * f y) ∂gammaMeasure ν rate) = 0 := by
  have he := integral_gamma_factor_balance hν hr (fun y => u y * f y) (hu.mul hf)
    hc.mul_right (tsupport_mul_subset_left.trans hs)
  refine Eq.trans (integral_congr_ae ?_) he
  filter_upwards [ae_nonneg_gammaMeasure ν rate] with y hy
  rw [((hu' y).fun_mul (hf' y)).deriv, mul_mul_mul_comm (Real.sqrt y), Real.mul_self_sqrt hy]
  ring

private theorem integral_cirFactor_adjoint_slice {ν rate : ℝ} (hν : 0 < ν) (hr : 0 < rate)
    (w : cirInteriorTests) (f g : ℝ × ℝ → ℝ)
    (hs : ∀ x, ContDiff ℝ ∞ (fun y => f (x,y)))
    (hd : ∀ x y, HasDerivAt (fun r => f (x,r)) (g (x,y)) y) (x : ℝ) :
    (∫ y, w.val (x,y) * ((ν - rate*y) * f (x,y) + y * g (x,y)) +
      (Real.sqrt y * fderiv ℝ w.val (x,y) (0,1)) * (Real.sqrt y * f (x,y))
      ∂gammaMeasure ν rate) = 0 := by
  let u (y : ℝ) := w.val (x,y)
  have hu : ContDiff ℝ ∞ u := w.prop.1.comp (contDiff_const.prodMk contDiff_id)
  have ht : tsupport u ⊆ Prod.snd '' tsupport w.val := by
    apply closure_minimal _ (w.prop.2.1.image continuous_snd).isClosed
    exact fun y hy => ⟨(x,y), subset_tsupport _ hy, rfl⟩
  have hc : HasCompactSupport u :=
    (w.prop.2.1.image continuous_snd).of_isClosed_subset (isClosed_tsupport _) ht
  have hpos : tsupport u ⊆ Ioi 0 := ht.trans (by
    rintro _ ⟨z, hz, rfl⟩
    exact w.prop.2.2 hz)
  refine integral_gamma_factor_adjoint_core hν hr u (fun y => fderiv ℝ w.val (x,y) (0,1))
    (fun y => f (x,y)) (fun y => g (x,y)) hu hc hpos ?_ (hs x) (hd x)
  intro y
  exact (w.prop.1.differentiable (by simp) (x,y)).hasFDerivAt.comp_hasDerivAt y
    ((hasDerivAt_const y x).prodMk (hasDerivAt_id y))

noncomputable local instance cirFactorAdjointGraphGroup (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedAddCommGroup ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedAddCommGroup

noncomputable local instance cirFactorAdjointGraphSpace (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedSpace ℝ ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedSpace

variable {ν rate : ℝ} (hν : 1 < ν) (hr : 0 < rate) (j : ℝ)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j false)]

local notation "μ" => cirEnergyMeasure ν rate j false
local notation "S[" i "]" => cirClosedEnergyGraph_component ν rate μ i
local notation "V" => (cirClosedEnergyGraph ν rate μ : Type)

private theorem continuous_cirFactorAdjoint_pair (i : Fin 3)
    {p : ℝ × ℝ → ℝ} (hp : MemLp p 2 μ) :
    Continuous (fun u : V => ∫ z, S[i] u z * p z ∂μ) := by
  have he (u : V) : ⟪S[i] u, hp.toLp p⟫_ℝ = ∫ z, S[i] u z * p z ∂μ := by
    rw [L2.inner_def]
    simp only [Real.inner_apply]
    exact integral_congr_ae (hp.coeFn_toLp.mono fun z hz => congrArg (S[i] u z * ·) hz)
  simp_rw [← he]
  exact (S[i]).continuous.inner continuous_const

include hν hr in
private theorem integral_cirFactor_adjoint_test (w : cirInteriorTests)
    (f g : ℝ × ℝ → ℝ)
    (hs : ∀ x, ContDiff ℝ ∞ (fun y => f (x,y)))
    (hd : ∀ x y, HasDerivAt (fun r => f (x,r)) (g (x,y)) y)
    (hp : MemLp (fun z => (ν - rate*z.2) * f z + z.2 * g z) 2 μ)
    (hq : MemLp (fun z => Real.sqrt z.2 * f z) 2 μ) :
    let U := cirInteriorTestOnGraph ν rate μ w
    (∫ z, S[0] U z * ((ν - rate*z.2) * f z + z.2 * g z) ∂μ) =
      -(∫ z, S[2] U z * (Real.sqrt z.2 * f z) ∂μ) := by
  intro U
  let A (z : ℝ × ℝ) := w.val z * ((ν - rate*z.2) * f z + z.2 * g z) +
    (Real.sqrt z.2 * fderiv ℝ w.val z (0,1)) * (Real.sqrt z.2 * f z)
  have i₀ : Integrable (fun z => S[0] U z * ((ν - rate*z.2) * f z + z.2 * g z)) μ :=
    (Lp.memLp (S[0] U)).integrable_mul hp
  have i₂ : Integrable (fun z => S[2] U z * (Real.sqrt z.2 * f z)) μ :=
    (Lp.memLp (S[2] U)).integrable_mul hq
  have he : (fun z => S[0] U z * ((ν - rate*z.2) * f z + z.2 * g z) +
      S[2] U z * (Real.sqrt z.2 * f z)) =ᵐ[μ] A := by
    filter_upwards [cirClosedEnergyGraph_component_on_test ν rate μ 0 w,
      cirClosedEnergyGraph_component_on_test ν rate μ 2 w] with z h₀ h₂
    change S[0] U z = w.val z at h₀
    change S[2] U z = Real.sqrt z.2 * fderiv ℝ w.val z (0,1) at h₂
    rw [h₀, h₂]
  have hi : Integrable A μ := (i₀.add i₂).congr he
  rw [← add_eq_zero_iff_eq_neg, ← integral_add i₀ i₂, integral_congr_ae he]
  have hν₀ := zero_lt_one.trans hν
  let _ := isProbabilityMeasure_gammaMeasure hν₀ hr
  let _ := cirPriceBandMeasure_finite j
  rw [cirLightEnergyMeasure_eq_prod] at hi ⊢
  rw [integral_prod A hi]
  exact (integral_congr_ae (ae_of_all _ (integral_cirFactor_adjoint_slice hν₀ hr w f g hs hd))).trans
    (integral_zero _ _)

include hν hr in
/-- The weighted CIR factor gradient is adjoint to the stationary divergence for a
continuous compactly supported test smooth in the factor. Its support may meet zero. -/
theorem integral_cirClosedFactorAdjoint_eq_flux (u : V) (f g : ℝ × ℝ → ℝ)
    (hf : Continuous f) (hg : Continuous g) (cf : HasCompactSupport f) (cg : HasCompactSupport g)
    (hs : ∀ x, ContDiff ℝ ∞ (fun y => f (x,y)))
    (hd : ∀ x y, HasDerivAt (fun r => f (x,r)) (g (x,y)) y) :
    (∫ z, S[0] u z * ((ν - rate*z.2) * f z + z.2 * g z) ∂μ) =
      -(∫ z, S[2] u z * (Real.sqrt z.2 * f z) ∂μ) := by
  let p (z : ℝ × ℝ) := (ν - rate*z.2) * f z + z.2 * g z
  let q (z : ℝ × ℝ) := Real.sqrt z.2 * f z
  have hp : MemLp p 2 μ := by
    have hc : Continuous p := ((continuous_const.sub (continuous_const.mul continuous_snd)).mul hf).add
      (continuous_snd.mul hg)
    exact hc.memLp_of_hasCompactSupport (cf.mul_left.add cg.mul_left)
  have hq : MemLp q 2 μ :=
    ((Real.continuous_sqrt.comp continuous_snd).mul hf).memLp_of_hasCompactSupport cf.mul_left
  have closed : IsClosed {v : V | (∫ z, S[0] v z * p z ∂μ) = -(∫ z, S[2] v z * q z ∂μ)} :=
    isClosed_eq (continuous_cirFactorAdjoint_pair j 0 hp) (continuous_cirFactorAdjoint_pair j 2 hq).neg
  exact (denseRange_cirInteriorTestOnGraph ν rate μ).induction_on u closed
    (fun w => integral_cirFactor_adjoint_test hν hr j w f g hs hd hp hq)

end DufetelleMath.MathematicalFinance
