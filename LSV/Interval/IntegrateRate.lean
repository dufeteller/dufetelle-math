/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Interval.WindowRate

/-!
# Averaging the rate inequality

A nonnegative measurable term is first dominated by the other
integrable terms. This avoids inferring any integrability from a
formal inequality involving totalised integrals.
-/

open MeasureTheory Set Real Filter
open scoped Topology
set_option autoImplicit false
namespace LSV.Interval
noncomputable section

theorem integrate_rate {ν : Measure ℝ} {r g s R U : ℝ → ℝ} {c : ℝ}
    (hc : 0 < c) (hr : Integrable r ν) (hg : Measurable g)
    (hp : ∀ x, 0 ≤ g x) (hs : Integrable s ν) (hR : Integrable R ν)
    (hu : Integrable U ν) (C K L : ℝ)
    (h : ∀ᵐ x ∂ν, r x + c*g x ≤ C*s x + K*R x + L*U x) :
    Integrable g ν ∧
      (∫ x, r x ∂ν) + c*(∫ x, g x ∂ν) ≤
        C*(∫ x, s x ∂ν) + K*(∫ x, R x ∂ν) + L*(∫ x, U x ∂ν) := by
  have hi := (hs.const_mul C).fun_add (hR.const_mul K)
  have hj := hi.fun_add (hu.const_mul L)
  have hk : Integrable g ν := by
    refine ((hj.sub hr).div_const c).mono' hg.aestronglyMeasurable ?_
    filter_upwards [h] with x hx
    rw [Real.norm_of_nonneg (hp x)]
    exact (le_div_iff₀' hc).mpr (le_sub_iff_add_le'.mpr hx)
  have he := integral_mono_ae (hr.fun_add (hk.const_mul c)) hj h
  rw [integral_add hr (hk.const_mul _),integral_add hi (hu.const_mul _),
    integral_add (hs.const_mul _) (hR.const_mul _)] at he
  simp only [integral_const_mul] at he
  exact ⟨hk,he⟩

variable {d : Model} {P : Potential d} {D : Directions d} {B : Bounds P D}
  {H : Target d} {μ : ProbabilityMeasure (ℝ × ℝ)}

structure RegularTime (B : Bounds P D) (H : Target d) (t : ℝ) : Prop where
  price : B.PriceTime t
  derivative : SectionDerivative univ (fun x => d.a (t,x)) (fun x => H.ax (t,x))
  sections : ∀ᵐ x ∂volume, B.Good t x ∧ |H.ax (t,x)| ≤ H.K ∧
    ∀ ν : Measure ℝ, ν ≪ d.factor → B.OnSection t x ν

theorem Bounds.regular_times (B : Bounds P D) (H : Target d) :
    ∀ᵐ t ∂d.clock, RegularTime B H t := by
  filter_upwards [B.price_times,H.sections,B.ae_onSection] with t hp ha hl
  refine ⟨hp,ha.2.1,?_⟩
  filter_upwards [hp.1,ha.2.2.2,hl] with x hx hx' hx''
  exact ⟨hx,(le_add_of_nonneg_right (abs_nonneg _)).trans hx',hx''⟩

theorem ScalarRealization.ac_price (Z : ScalarRealization H μ) {t : ℝ}
    (ht : t ∈ Ioc 0 d.T) : (Z.Q t : Measure ℝ) ≪ volume := by
  rw [← Z.density.law _ ht]
  exact withDensity_absolutelyContinuous _ _

end
end LSV.Interval
