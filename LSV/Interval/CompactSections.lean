/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Interval.PriceCalculus

/-!
# Integral of the derivative of a compactly supported section

The measurable version and the absolutely continuous representative
may differ. The continuous representative vanishes off the closed
support of the former, which is sufficient for the fundamental theorem.
-/

open MeasureTheory Set Real Filter
open scoped Topology
set_option autoImplicit false
namespace LSV.Interval

theorem SectionDerivative.compact_integral {f F : ℝ → ℝ}
    (h : SectionDerivative univ f F) (hk : HasCompactSupport f) :
    Integrable F volume ∧ (∫ x, F x) = 0 := by
  obtain ⟨u,he,hc,ha,hd⟩ := h.line
  have hu : HasCompactSupport u := by
    have ho := hk.isClosed.isOpen_compl
    have hz : EqOn u (fun _ => 0) (tsupport f)ᶜ := by
      apply Measure.eqOn_of_ae_eq (μ := volume) _ hc.continuousOn continuousOn_const
      · rw [ho.interior_eq]
        exact subset_closure
      filter_upwards [ae_restrict_of_ae he,ae_restrict_mem ho.measurableSet] with x hx hx'
      exact hx.trans (image_eq_zero_of_notMem_tsupport hx')
    exact HasCompactSupport.intro hk (fun _ hx => hz hx)
  obtain ⟨r,hr,hs⟩ := hu.isBounded.subset_ball_lt 0 0
  have hs' : tsupport u ⊆ Ioo (-r) r := by
    simpa only [Real.ball_eq_Ioo,zero_sub,zero_add] using hs
  have h₁ : u (-r) = 0 := image_eq_zero_of_notMem_tsupport
    (fun hx => (lt_irrefl _) (hs' hx).1)
  have h₂ : u r = 0 := image_eq_zero_of_notMem_tsupport
    (fun hx => (lt_irrefl _) (hs' hx).2)
  have he' : deriv u =ᵐ[volume] F := hd.mono fun _ hx => hx.deriv
  have hs'' : Function.support (deriv u) ⊆ Ioc (-r) r :=
    support_deriv_subset.trans (hs'.trans Ioo_subset_Ioc_self)
  constructor
  · exact ((integrableOn_iff_integrable_of_support_subset hs'').mp
      (ha (-r) r).intervalIntegrable_deriv.1).congr he'
  rw [← integral_congr_ae he',← setIntegral_eq_integral_of_forall_compl_eq_zero
    (Function.support_subset_iff'.mp hs''),← intervalIntegral.integral_of_le (neg_le_self hr.le),
    (ha (-r) r).integral_deriv_eq_sub,h₁,h₂,sub_self]

end LSV.Interval
