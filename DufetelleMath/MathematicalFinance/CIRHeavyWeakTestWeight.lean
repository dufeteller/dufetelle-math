/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIREnergyWeightRestriction
import Mathlib.Analysis.Calculus.Deriv.Inv

/-! Dividing a weak test by the extra heavy factor weight. -/

open Filter MeasureTheory ProbabilityTheory Topology
open scoped ENNReal ContDiff

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace DufetelleMath.MathematicalFinance

/-- The heavy weight is the light measure multiplied by (1+y). -/
theorem cirHeavyEnergyMeasure_eq_withDensity {ν rate : ℝ} (hν : 0 < ν) (hr : 0 < rate)
    (j : ℝ) :
    cirEnergyMeasure ν rate j true = (cirEnergyMeasure ν rate j false).withDensity
      (fun z => ENNReal.ofReal (1+z.2)) := by
  let γ := gammaMeasure ν rate
  let w := volume.withDensity (ENNReal.ofReal ∘ cirPriceBandWeight j)
  let : IsProbabilityMeasure γ := isProbabilityMeasure_gammaMeasure hν hr
  let : IsLocallyFiniteMeasure w := IsLocallyFiniteMeasure.withDensity_ofReal
    (by unfold cirPriceBandWeight; fun_prop)
  rw [cirLightEnergyMeasure_eq_prod]
  change w.prod (γ.withDensity (fun y => ENNReal.ofReal (1+y))) = _
  exact prod_withDensity_right (by fun_prop)

/-- Integrating the divided test under the heavy weight gives the same
integral as the original test under the light weight. -/
theorem cirHeavyEnergy_integral_div_weight {ν rate : ℝ} (hν : 1 < ν) (hr : 0 < rate)
    (j : ℝ) (f : ℝ × ℝ → ℝ) :
    (∫ z, f z/(1+z.2) ∂cirEnergyMeasure ν rate j true) = ∫ z, f z ∂cirEnergyMeasure ν rate j false := by
  rw [cirHeavyEnergyMeasure_eq_withDensity (by linarith : 0 < ν) hr,
    integral_withDensity_eq_integral_toReal_smul (by fun_prop : Measurable (fun z : ℝ × ℝ =>
      ENNReal.ofReal (1+z.2))) (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  filter_upwards [cirEnergyMeasure_ae_factor_pos (rate := rate) hν j false] with z hz
  rw [ENNReal.toReal_ofReal (by positivity), smul_eq_mul, mul_div_cancel₀ _ (by positivity)]

/-- The derivative of the divided weak test cancels the extra heavy
factor score. In the price direction only the inverse weight remains. -/
theorem cirHeavyDividedTest_jet {f : ℝ × ℝ → ℝ} {z : ℝ × ℝ}
    (hf : DifferentiableAt ℝ f z) (hz : 0 < z.2) :
    let g (w : ℝ × ℝ) := f w/(1+w.2)
    (1+z.2)*fderiv ℝ g z (1,0) = fderiv ℝ f z (1,0) ∧
      (1+z.2)*(fderiv ℝ g z (0,1)+(1+z.2)⁻¹*g z) = fderiv ℝ f z (0,1) := by
  intro g
  let e := ContinuousLinearMap.snd ℝ ℝ ℝ
  let d (w : ℝ × ℝ) := 1+w.2
  have hd : HasFDerivAt d e z := e.hasFDerivAt.const_add 1
  have hn : d z ≠ 0 := by dsimp [d]; positivity
  have hi : HasFDerivAt (fun w => (d w)⁻¹) ((-(d z ^ 2)⁻¹) • e) z :=
    (hasDerivAt_inv hn).comp_hasFDerivAt z hd
  let dg : (ℝ × ℝ) →L[ℝ] ℝ := f z • ((-(d z ^ 2)⁻¹) • e) + (d z)⁻¹ • fderiv ℝ f z
  have hg' : HasFDerivAt g dg z := by
    simpa only [g, d, dg, div_eq_mul_inv, Pi.mul_def] using (hf.hasFDerivAt.mul hi)
  have he₁ : e (1,0) = 0 := rfl
  have he₂ : e (0,1) = 1 := rfl
  have hdn : 1+z.2 ≠ 0 := by positivity
  constructor
  · rw [hg'.fderiv]
    simp only [dg, add_apply, smul_apply, smul_eq_mul, he₁, mul_zero, zero_add, d]
    field_simp
  · rw [hg'.fderiv]
    simp only [dg, add_apply, smul_apply, smul_eq_mul, he₂, mul_one, d, g]
    field_simp
    ring


/-- Dividing by the positive factor weight carries compact interior tests
to compact interior tests. The apparent pole at factor minus one lies
outside the support of every test. -/
noncomputable def cirHeavyDividedInteriorTest (u : cirInteriorTests) : cirInteriorTests := by
  let g (z : ℝ × ℝ) := u.val z/(1+z.2)
  have hu : ContDiff ℝ ∞ u.val ∧ HasCompactSupport u.val ∧ tsupport u.val ⊆ {z : ℝ × ℝ | 0 < z.2} := u.prop
  have hg : ContDiff ℝ ∞ g := by
    refine contDiff_iff_contDiffAt.mpr fun z => ?_
    by_cases hz : 1+z.2 = 0
    · have hz' : z ∉ tsupport u.val := by
        intro h
        have hp := hu.2.2 h
        change 0 < z.2 at hp
        linarith
      have hN : (tsupport u.val)ᶜ ∈ 𝓝 z := (isClosed_tsupport _).isOpen_compl.mem_nhds hz'
      have he : g =ᶠ[𝓝 z] fun _ => (0 : ℝ) := by
        filter_upwards [hN] with w hw
        have hw' : w ∉ Function.support u.val := fun h => hw (subset_closure h)
        simp only [g, Function.notMem_support.mp hw', zero_div]
      exact contDiffAt_const.congr_of_eventuallyEq he
    · exact hu.1.contDiffAt.div
        (contDiff_const.add contDiff_snd).contDiffAt hz
  have hg' : g = u.val * fun z => (1+z.2)⁻¹ := by
    funext z
    exact div_eq_mul_inv _ _
  exact ⟨g, hg, hg' ▸ hu.2.1.mul_right, hg' ▸ tsupport_mul_subset_left.trans hu.2.2⟩


/-- Pairing a local current with a divided compact test at the heavy
weight gives exactly its light-weight pairing with the original test.
The statement includes horizontal score and scalar reaction terms. -/
theorem cirHeavyDividedInteriorTest_localPairing {ν rate : ℝ}
    (hν : 1 < ν) (hr : 0 < rate) (j : ℝ)
    (F G L q : ℝ × ℝ → ℝ) (v : cirInteriorTests) :
    let g := (cirHeavyDividedInteriorTest v).val
    let f := v.val
    let m (z : ℝ × ℝ) := Real.sqrt (rate*z.2/ν)
    let y (z : ℝ × ℝ) := Real.sqrt z.2
    (∫ z, F z*(m z*fderiv ℝ g z (1,0)+L z*m z*g z) +
        G z*(y z*fderiv ℝ g z (0,1)+(1+z.2)⁻¹*y z*g z)+q z*g z
        ∂cirEnergyMeasure ν rate j true) =
      ∫ z, F z*(m z*fderiv ℝ f z (1,0)+L z*m z*f z)+
        G z*(y z*fderiv ℝ f z (0,1))+q z*f z ∂cirEnergyMeasure ν rate j false := by
  intro g f m y
  let P (z : ℝ × ℝ) := F z*(m z*fderiv ℝ f z (1,0)+L z*m z*f z)+
    G z*(y z*fderiv ℝ f z (0,1))+q z*f z
  rw [← cirHeavyEnergy_integral_div_weight hν hr j P]
  apply integral_congr_ae
  filter_upwards [cirEnergyMeasure_ae_factor_pos (rate := rate) hν j true] with z hz
  have hf : ContDiff ℝ ∞ f := v.prop.1
  have hd := cirHeavyDividedTest_jet (hf.differentiable (by simp) z) hz
  change (1+z.2)*fderiv ℝ g z (1,0) = fderiv ℝ f z (1,0) ∧
    (1+z.2)*(fderiv ℝ g z (0,1)+(1+z.2)⁻¹*g z) = fderiv ℝ f z (0,1) at hd
  have hh : 1+z.2 ≠ 0 := by positivity
  have hg : (1+z.2)*g z = f z := by
    change (1+z.2)*(f z/(1+z.2)) = f z
    exact mul_div_cancel₀ _ hh
  apply (eq_div_iff hh).2
  dsimp only [P]
  linear_combination F z*m z*hd.1+G z*y z*hd.2+(F z*L z*m z+q z)*hg


end DufetelleMath.MathematicalFinance
