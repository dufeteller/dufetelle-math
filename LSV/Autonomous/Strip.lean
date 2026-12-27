/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Autonomous.FibreLog
import LSV.StrongExistence.GaussianMarginalStrips

/-!
# Removing the price density on compact strips
-/

open MeasureTheory Set Real Filter ProbabilityTheory
open scoped Topology ContDiff NNReal ENNReal
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace LSV.Interval
noncomputable section

variable {d : Model} {P : Potential d} {D : Directions d} {B : Bounds P D}
  {ι : Type} [Fintype ι] {r : ℝ} {μ : ProbabilityMeasure (ℝ × ℝ)} {A : Target d}

def ScalarRealization.StripLower (Z : ScalarRealization A μ) : Prop :=
  ∀ δ > 0, ∀ R > 0, ∃ k : ℝ≥0∞, 0 < k ∧
    ∀ t ∈ Icc δ d.T, ∀ x ∈ Icc (-R) R, k ≤ ENNReal.ofReal (Z.density.q (t,x))

theorem Target.realization_strip (H : Target d) (μ : ProbabilityMeasure (ℝ × ℝ))
    (hi : Integrable exp (μ.map Prod.fst : Measure ℝ)) :
    ∃ Z : ScalarRealization H μ, Z.StripLower := by
  obtain ⟨ν,_,_,_,h₀,hQ,_,_,_,rep,hk,hm,W,hw,_,_,_,hs⟩ :=
    H.scalarData.scalarEuler_exists_positive_gaussian_density d.T_pos 0 le_rfl μ
      H.ax H.axx (max H.K 0) (le_max_right _ _) H.mx H.mxx H.joint_derivatives H.weak H.continuous
  have hp := scalar_gaussian_price_expectation _ d.a rep.coefficient d.T H.amax
    d.T_pos.le d.ma (H.amin_pos.le.trans H.ordered) H.abs_le hQ hm (by rw [h₀]; exact hi)
  let Q := scalarPathMarginal d.T d.T_pos.le ν
  obtain ⟨_,hc,_,_,_,_,B,V,_,_,hB,hV,hbound,_⟩ := hk
  obtain ⟨C,hC,h⟩ := kernel_mixture_regular _ hV hB hbound
    (fun t ht => hc 0 t le_rfl ht.1 ht.2) (Q 0)
  let q : PriceDensity d.T Q := ⟨scalarParametrixInitialMixture rep.coefficient (Q 0),hm.1,
    fun t ht => (hm.2.2.1 t ht).2.2.2,fun t ht => (hm.2.2.1 t ht).1,
    fun t ht => (hm.2.2.1 t ht).2.2.1,hm.2.1,
    fun t ht => (h t ht).1,⟨C,hC,fun t ht => (h t ht).2⟩⟩
  exact ⟨⟨ν,W,hw,hs,h₀,hQ,q,hp⟩,(hm.local_density_bounds d.T_pos).2⟩

theorem Window.logSlope_measurable (W : Window P ι) (D : Directions d)
    (ψ : ι → PlaneTest d) {θ : ℝ → ι → ℝ} (hc : Continuous θ) :
    Measurable (fun w : ℝ × ℝ => (W.family w.1).logSlope ψ (θ w.1) D w.2) := by
  let g (z : Cylinder) := testDx
    (plane_potentialTest ψ (θ z.1.1) (W.family z.1.1).scale) (z.1.2,z.2)
  have hg : Measurable g := by
    simp only [g,plane_testDx_potential]
    exact W.plane_test_measurable (fun i => (ψ i).dx) hc
  have hw := (d.mV.comp W.current_measurable).div ((W.mean_measurable hc).comp measurable_fst)
  have hu := W.u_measurable hc
  have hl := D.ml.comp W.current_measurable
  simp only [Family.logSlope,Family.tiltedMean,Family.plane_firstMean,Fibre.average]
  exact ((hu.mul (hw.mul (hl.add hg))).stronglyMeasurable.integral_prod_right'.measurable).sub
    ((hu.mul hg).stronglyMeasurable.integral_prod_right'.measurable)

end
end LSV.Interval
