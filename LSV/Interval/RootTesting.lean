/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.SpaceTimeInverseRootChain
import LSV.WeakFisherRoot

/-!
# Testing spatial derivatives of roots in space and time

The test need not be a tensor product. A single almost-everywhere
statement for the spatial weak derivative allows the spatial test
to depend on the time coordinate.
-/

open MeasureTheory Set Real Filter
open scoped Topology
set_option autoImplicit false
namespace LSV.Interval
noncomputable section

variable {κ : Measure ℝ} [IsFiniteMeasure κ] {r : ℝ} {v : ℝ × ℝ}
  {p D : ℝ × (ℝ × ℝ) → ℝ}

private theorem compact_product {f g : ℝ × (ℝ × ℝ) → ℝ}
    (hr : 1 < r) (hf : MemLp f (ENNReal.ofReal r) (κ.prod volume))
    (hg : Continuous g) (hc : HasCompactSupport g) :
    Integrable (fun z => f z * g z) (κ.prod volume) := by
  have hi := hf.locallyIntegrable (ENNReal.one_le_ofReal.mpr hr.le)
  exact (integrableOn_iff_integrable_of_support_subset (subset_tsupport (f*g))).mp
    ((hi.mul_continuous hg).integrableOn_isCompact hc.mul_left)

theorem slice_testing (hr : 1 < r) (hp : MemLp p (ENNReal.ofReal r) (κ.prod volume))
    (hD : MemLp D (ENNReal.ofReal r) (κ.prod volume))
    (h : ∀ᵐ t ∂κ, HasWeakDirectionalDerivative (fun z => p (t,z)) (fun z => D (t,z)) v)
    (φ : smoothCompactSpaceTimeTests) :
    (∫ w, D w * φ w ∂κ.prod volume) =
      -(∫ w, p w * spaceTimeTestSpatialDerivative v φ w ∂κ.prod volume) := by
  have h₁ := compact_product hr hD φ.property.1.continuous φ.property.2
  have h₂ := compact_product hr hp (spaceTimeTestSpatialDerivative_smooth v φ).continuous
    (spaceTimeTestSpatialDerivative_compact v φ)
  rw [integral_prod _ h₁,integral_prod _ h₂,← integral_neg]
  refine integral_congr_ae ?_
  filter_upwards [h] with t ht
  let ψ : smoothCompactTests :=
    ⟨fun z => φ (t,z),φ.property.1.comp (contDiff_const.prodMk contDiff_id),
      HasCompactSupport.of_support_subset_isCompact
        (φ.property.2.image continuous_snd) (fun z hz => ⟨(t,z),subset_tsupport _ hz,rfl⟩)⟩
  have he : smoothTestDerivative v ψ = fun z => spaceTimeTestSpatialDerivative v φ (t,z) := by
    funext z
    change fderiv ℝ (fun u => φ (t,u)) z v = _
    simpa only [sub_zero] using spaceTimeTest_slice_translate_derivative φ t z 0 v
  have hw := ht.2.2 ψ
  rw [he] at hw
  exact hw

theorem root_testing (hr : 1 < r) (hp : Integrable p (κ.prod volume))
    (hp0 : ∀ w, 0 ≤ p w)
    (h : ∀ᵐ t ∂κ, Integrable (fun z => D (t,z)) volume ∧
      HasWeakDirectionalDerivative (fun z => p (t,z)) (fun z => D (t,z)) v)
    (hg : MemLp (fun w => rootGradient (1/r) (p w) (D w)) (ENNReal.ofReal r) (κ.prod volume))
    (hi : Integrable (fun w => |rootGradient (1/r) (p w) (D w)|^r) (κ.prod volume))
    (φ : smoothCompactSpaceTimeTests) :
    (∫ w, rootGradient (1/r) (p w) (D w) * φ w ∂κ.prod volume) =
      -(∫ w, (p w)^(1/r) * spaceTimeTestSpatialDerivative v φ w ∂κ.prod volume) := by
  refine slice_testing hr (density_root_memLp _ _ _ (zero_lt_one.trans hr) hp
    (ae_of_all _ hp0)) hg ?_ φ
  filter_upwards [hp.prod_right_ae,h,hi.prod_right_ae] with t h₁ h₂ h₃
  exact (weak_root_chain_from_power_moment _ _ h₁ h₂.1
    (ae_of_all _ fun _ => hp0 _) v h₂.2.2.2 r hr h₃).2.2

end
end LSV.Interval
