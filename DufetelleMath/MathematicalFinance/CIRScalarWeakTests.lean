/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRWeakPriceDifference
import Foundations.MeasureTheory.LocalWeightedL2

/-! Compact distributional tests separate the stationary scalar CIR pivot. -/

open Filter MeasureTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace DufetelleMath.MathematicalFinance

/-- Compact interior distributional tests separate physical scalar
(L^2) classes at either stationary energy weight. -/
theorem cirScalarLp_eq_zero_of_weakTests {ν rate : ℝ} (hν : 1 < ν) (hr : 0 < rate)
    (j : ℝ) (heavy : Bool) (f : Lp ℝ 2 (cirEnergyMeasure ν rate j heavy))
    (h : ∀ φ : cirInteriorTests, (∫ z, f z*(φ.val z/cirEnergyDensity ν rate j heavy z)
      ∂cirEnergyMeasure ν rate j heavy) = 0) : f = 0 := by
  let U := {z : ℝ × ℝ | 0 < z.2}
  let μ := cirEnergyMeasure ν rate j heavy
  let d := cirEnergyDensity ν rate j heavy
  have hν₀ := lt_trans zero_lt_one hν
  have hU : IsOpen U := isOpen_lt continuous_const continuous_snd
  have hμ : μ = volume.withDensity (fun z => ENNReal.ofReal (d z)) :=
    cirEnergyMeasure_eq_withDensity ν rate j heavy
  obtain ⟨hdC,hdP⟩ := cirEnergyDensity_interior hν₀ hr j heavy
  have hMem : MemLp f 2 (volume.withDensity (fun z => ENNReal.ofReal (d z))) := hμ ▸ Lp.memLp f
  have hLoc : LocallyIntegrableOn (fun z => f z/1) U volume :=
    DufetelleMath.MeasureTheory.locallyIntegrableOn_div_of_weighted_memLp_two
      volume hU d (fun _ => 1) f (cirEnergyDensity_measurable ν rate j heavy)
      measurable_const (cirEnergyDensity_nonneg hν₀ hr j heavy) hdC continuous_const.continuousOn
      (fun z hz => ⟨hdP z hz,zero_lt_one⟩) hMem
  have hfLoc : LocallyIntegrableOn f U volume := by simpa only [div_one] using hLoc
  have he : ∀ᵐ z ∂volume, z ∈ U → f z = 0 := by
    apply hU.ae_eq_zero_of_integral_contDiff_smul_eq_zero hfLoc
    intro ψ hψ hComp hSupp
    let φ : cirInteriorTests := ⟨ψ,hψ,hComp,hSupp⟩
    have hz (z : ℝ × ℝ) (hz : z.2 ≤ 0) : ψ z = 0 :=
      image_eq_zero_of_notMem_tsupport (fun ht => (not_lt_of_ge hz) (hSupp ht))
    have e := cirEnergy_integral_div_density hν₀ hr j heavy (fun z => f z*ψ z)
      (fun z hz₀ => by rw [hz z hz₀,mul_zero])
    have h₀ := h φ
    change (∫ z, f z*(ψ z/d z) ∂μ) = 0 at h₀
    simp_rw [← mul_div_assoc] at h₀
    rw [h₀] at e
    calc
      _ = ∫ z, f z*ψ z := by
        apply integral_congr_ae
        exact ae_of_all _ fun z => mul_comm _ _
      _ = 0 := e.symm
  have hAC : μ ≪ volume := hμ.symm ▸ withDensity_absolutelyContinuous volume _
  have hZero : f =ᵐ[μ] (0 : ℝ × ℝ → ℝ) := by
    filter_upwards [hAC.ae_le he,cirEnergyMeasure_ae_factor_pos (rate := rate) hν j heavy]
      with z hz hp
    exact hz hp
  exact Lp.ext (hZero.trans (Lp.coeFn_zero ℝ 2 μ).symm)

end DufetelleMath.MathematicalFinance
