/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRPriceCoefficientTaylor
import Mathlib.Analysis.Calculus.Deriv.Basic

/-! The operator-norm price derivative of a translated bounded coefficient. -/

open Filter MeasureTheory Asymptotics
open scoped ENNReal Topology

set_option autoImplicit false
set_option maxHeartbeats 1100000

namespace DufetelleMath.MathematicalFinance

/-- A bounded coefficient represented by a price-differentiable profile
with Lipschitz derivative has its usual price derivative as the strong
generator of coefficient translations in essential supremum norm. -/
theorem hasDerivAt_cirPriceShiftCoefficient_zero {ν rate : ℝ}
    (hν : 0 < ν) (hr : 0 < rate) (j : ℝ) (heavy : Bool)
    (b bₓ : Lp ℝ ⊤ (cirEnergyMeasure ν rate j heavy)) (f : ℝ × ℝ → ℝ)
    (hb : b =ᵐ[cirEnergyMeasure ν rate j heavy] f)
    (hbₓ : bₓ =ᵐ[cirEnergyMeasure ν rate j heavy] fun z => deriv (fun x => f (x,z.2)) z.1)
    (hf : ∀ y, Differentiable ℝ (fun x => f (x,y))) {K : ℝ} (hK : 0 ≤ K)
    (hLip : ∀ x t y, ‖deriv (fun s => f (s,y)) x-deriv (fun s => f (s,y)) t‖ ≤ K*|x-t|) :
    HasDerivAt (fun h => cirPriceShiftCoefficient hν hr j h heavy b) bₓ 0 := by
  let P (h : ℝ) := cirPriceShiftCoefficient hν hr j h heavy b
  have hP : P 0 = b := by
    apply Lp.ext
    simpa only [P,add_zero,Prod.mk.eta] using cirPriceShiftCoefficient_ae hν hr j 0 heavy b
  change HasDerivAt P bₓ 0
  rw [hasDerivAt_iff_isLittleO,Asymptotics.isLittleO_iff]
  intro c hc
  have hSmall : ∀ᶠ t : ℝ in 𝓝 0, K*|t| ≤ c := by
    have hcont : Continuous (fun t : ℝ => K*|t|) := continuous_const.mul continuous_abs
    have he : (fun t : ℝ => K*|t|) 0 < c := by simpa using hc
    exact (hcont.continuousAt.tendsto.eventually (gt_mem_nhds he)).mono fun _ ht => ht.le
  filter_upwards [hSmall] with t ht
  rw [hP,sub_zero,Real.norm_eq_abs]
  refine (norm_cirPriceShiftCoefficient_taylorRemainder_le hν hr j t heavy b bₓ f hb hbₓ hf hK hLip).trans ?_
  rw [pow_two,← mul_assoc]
  exact mul_le_mul_of_nonneg_right ht (abs_nonneg _)

end DufetelleMath.MathematicalFinance
