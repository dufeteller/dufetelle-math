/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.MeasureTheory.GlobalEntropyConvergence
import LSV.SpatialEntropyTails
import LSV.GlobalL1Exhaustion
import LSV.MarginalConvergence

open MeasureTheory Set Filter
open scoped Topology
namespace LSV
noncomputable section
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Instantiation on (δ,T)×R² (or any finite time measure), with exactly the
mass, fourth moments and m-moment available for the zero-extended tori. -/
theorem book_cylinder_entropy_L1 {Z : Type*} [MeasurableSpace Z]
    (κ : Measure Z) [IsFiniteMeasure κ]
    (pn : ℕ → Z × (ℝ × ℝ) → ℝ) (p : Z × (ℝ × ℝ) → ℝ)
    (m Cm Cmass Cx Cy : ℝ) (hmpos : 1 < m)
    (hpn : ∀ n, Integrable (pn n) (κ.prod volume)) (hp : Integrable p (κ.prod volume))
    (hpp : ∀ n, ∀ᵐ z ∂κ.prod volume, 0 ≤ pn n z)
    (hpae : ∀ᵐ z ∂κ.prod volume, Tendsto (fun n => pn n z) atTop (𝓝 (p z)))
    (hpm : ∀ n, Integrable (fun z => (pn n z)^m) (κ.prod volume))
    (hpmb : ∀ n, (∫ z, (pn n z)^m ∂κ.prod volume) ≤ Cm)
    (hmass : ∀ n, (∫ z, pn n z ∂κ.prod volume) ≤ Cmass)
    (hx : ∀ n, Integrable (fun z => z.2.1^4*pn n z) (κ.prod volume))
    (hy : ∀ n, Integrable (fun z => z.2.2^4*pn n z) (κ.prod volume))
    (hxb : ∀ n, (∫ z, z.2.1^4*pn n z ∂κ.prod volume) ≤ Cx)
    (hyb : ∀ n, (∫ z, z.2.2^4*pn n z ∂κ.prod volume) ≤ Cy) :
    Integrable (fun z => p z*Real.log (p z)) (κ.prod volume) ∧
    Tendsto (fun n => ∫ z, |pn n z*Real.log (pn n z)-p z*Real.log (p z)| ∂κ.prod volume)
      atTop (𝓝 0) := by
  have hw (n : ℕ) := position_moment_from_fourth κ (pn n) (hpn n) (hpp n) (hx n) (hy n)
  apply global_entropy_L1_of_integrable_reference (μ := κ.prod volume) pn p (fun z => spatialWeight z.2) m Cm
    (3*(Cmass+Cx+Cy)) hmpos hpn hp (spatialWeight_measurable.comp measurable_snd)
    (fun z => spatialWeight_one_le z.2)
    (integrable_time_spatial_reference κ) hpp hpae hpm hpmb (fun n => (hw n).1)
  intro n
  have hh := (hw n).2
  linarith [hmass n,hxb n,hyb n]

/-- Scalar marginal version, using its own fourth-order position bound.
No positive lower bound on q over R is required. -/
theorem book_price_entropy_L1 {Z : Type*} [MeasurableSpace Z]
    (κ : Measure Z) [IsFiniteMeasure κ]
    (qn : ℕ → Z × ℝ → ℝ) (q : Z × ℝ → ℝ) (m Cm Cw : ℝ) (hmpos : 1 < m)
    (hqn : ∀ n, Integrable (qn n) (κ.prod volume)) (hq : Integrable q (κ.prod volume))
    (hqpos : ∀ n, ∀ᵐ z ∂κ.prod volume, 0 ≤ qn n z)
    (hqt : ∀ᵐ z ∂κ.prod volume, Tendsto (fun n => qn n z) atTop (𝓝 (q z)))
    (hqm : ∀ n, Integrable (fun z => (qn n z)^m) (κ.prod volume))
    (hqmb : ∀ n, (∫ z, (qn n z)^m ∂κ.prod volume) ≤ Cm)
    (hWm : ∀ n, Integrable (fun z => (priceWeight z.2)^2*qn n z) (κ.prod volume))
    (hWmb : ∀ n, (∫ z, (priceWeight z.2)^2*qn n z ∂κ.prod volume) ≤ Cw) :
    Integrable (fun z => q z*Real.log (q z)) (κ.prod volume) ∧
    Tendsto (fun n => ∫ z, |qn n z*Real.log (qn n z)-q z*Real.log (q z)| ∂κ.prod volume)
      atTop (𝓝 0) :=
  global_entropy_L1_of_integrable_reference qn q (fun z => priceWeight z.2) m Cm Cw hmpos hqn hq
    (priceWeight_measurable.comp measurable_snd) (fun z => priceWeight_one_le z.2)
    (integrable_price_reference.comp_snd κ)
    hqpos hqt hqm hqmb hWm hWmb


/-- The scalar marginal's uniform upper bound and mass already imply its
m-moment. This does NOT impose a positive global lower bound on q. -/
theorem bounded_density_power_moment (q : Ω → ℝ) (m B : ℝ) (hmpos : 1 < m)
    (hq : Integrable q μ) (hpos : ∀ᵐ x ∂μ, 0 ≤ q x)
    (hb : ∀ᵐ x ∂μ, q x ≤ B) :
    Integrable (fun x => (q x)^m) μ ∧
    (∫ x, (q x)^m ∂μ) ≤ B^(m-1)*(∫ x, q x ∂μ) := by
  have hpoint : ∀ᵐ x ∂μ, (q x)^m ≤ B^(m-1)*q x := by
    filter_upwards [hpos,hb] with x hx hy
    have hh := Real.rpow_le_rpow hx hy (by linarith : 0 ≤ m-1)
    have he : (q x)^m = (q x)^(m-1)*q x := by
      have hi := Real.rpow_add_one' hx (by linarith : m-1+1 ≠ 0)
      convert hi using 1 <;> congr 1 <;> ring
    rw [he]
    exact mul_le_mul_of_nonneg_right hh hx
  have hi : Integrable (fun x => (q x)^m) μ := by
    apply (hq.const_mul (B^(m-1))).mono'
      ((Real.continuous_rpow_const (by linarith : 0 ≤ m)).comp_aestronglyMeasurable hq.aestronglyMeasurable)
    filter_upwards [hpos,hpoint] with x hx hy
    simpa only [Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg hx m)] using hy
  refine ⟨hi,?_⟩
  have hh := integral_mono_ae hi (hq.const_mul (B^(m-1))) hpoint
  rw [integral_const_mul] at hh
  exact hh

end
end LSV
