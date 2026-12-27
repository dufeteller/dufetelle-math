/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.Variation

/-!
# Continuity of the weighted partition and moment integrals
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

namespace Variation
variable {X : Type*} [TopologicalSpace X] [FirstCountableTopology X]
  {S : X → Slice} {x : X} (H : Variation S x) {q : X → ℝ}

theorem gamma_linear {ν a : ℝ} (hν : 0 < ν) (ha : 0 < a) :
    Integrable (fun y => (1+y) * (y^(ν-1)*exp (-(a*y)))) ray := by
  have h := HestonPreparation.gamma_scaled_integrable _ _ hν ha
  have h' := HestonPreparation.gamma_scaled_integrable (ν+1) _ (by positivity) ha
  refine (h.add h').congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  have hp : 0 < y := hy
  simp only [Pi.add_apply,add_sub_cancel_right,rpow_sub_one hp.ne']
  field_simp

include H

theorem pairing (hq : ContinuousAt q x) (h : q x ∈ (S x).domain)
    (F : X → ℝ → ℝ) (hm : ∀ z, Measurable (F z))
    (hf : ∀ y > 0, ContinuousAt (fun z => F z y) x)
    {B : ℝ} (hb : ∀ z, ∀ y > 0, |F z y| ≤ B*(1+y)) :
    ContinuousAt (fun z => ∫ y, F z y * (S z).raw (q z) y ∂ray) x := by
  obtain ⟨A,a,hA,ha,he⟩ := H.envelope hq h
  have hi := ((gamma_linear (S x).shape ha).const_mul A).const_mul B
  refine tendsto_integral_filter_of_dominated_convergence _
    (Eventually.of_forall fun z => ((hm z).mul ((S z).raw_measurable _)).aestronglyMeasurable)
    ?_ hi ?_
  · filter_upwards [he] with z hz
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    rw [Real.norm_eq_abs,abs_mul,abs_of_pos ((S z).raw_pos _ hy)]
    have hu := hb z y hy
    exact (mul_le_mul hu (hz y hy) ((S z).raw_pos _ hy).le ((abs_nonneg _).trans hu)).trans_eq
      (by ring)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  exact (hf y hy).tendsto.mul (H.raw_limit hq y hy)

theorem mass (hq : ContinuousAt q x) (h : q x ∈ (S x).domain) :
    ContinuousAt (fun z => (S z).mass (q z)) x := by
  refine H.pairing hq h (fun z => (S z).mode.w) (fun z => (S z).mode.measurable)
    (fun y _ => ?_) (B := 1) (fun z y hy => ?_)
  · simp only [H.mode]
    exact continuousAt_const
  rw [abs_of_pos ((S z).mode.bounds hy).1,one_mul]
  exact ((S z).mode.bounds hy).2.trans (le_add_of_nonneg_right hy.le)

theorem psi : ContinuousAt (fun z => (S z).psi) x := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    obtain ⟨b,hb,hb'⟩ := smaller (S x).admissible
    let c := max a b
    have hc : c < (S x).psi := max_lt ha hb'
    have hc' := (S x).domain_mono hb (le_max_right a b)
    have hg : 1 < (S x).mass c := by
      exact ((S x).normalized.symm.trans_lt ((S x).strict hc' (S x).admissible hc))
    have hu := H.mass (q := fun _ => c) continuousAt_const hc'
    filter_upwards [hu.eventually (lt_mem_nhds hg),
      H.domain_eventually (q := fun _ => c) continuousAt_const hc'] with z hz hm
    have hlt : (S z).mass (S z).psi < (S z).mass c := (S z).normalized.trans_lt hz
    exact lt_of_le_of_lt (le_max_left a b)
      (lt_of_not_ge fun h => hlt.not_ge ((S z).strict.antitoneOn (S z).admissible hm h))
  intro a ha
  have hc' := (S x).domain_mono (S x).admissible ha.le
  have hg : (S x).mass a < 1 :=
    ((S x).strict (S x).admissible hc' ha).trans_eq (S x).normalized
  have hu := H.mass (q := fun _ => a) continuousAt_const hc'
  filter_upwards [hu.eventually (gt_mem_nhds hg),
    H.domain_eventually (q := fun _ => a) continuousAt_const hc'] with z hz hm
  have hlt : (S z).mass a < (S z).mass (S z).psi := LT.lt.trans_eq hz (S z).normalized.symm
  exact lt_of_not_ge fun h => hlt.not_ge ((S z).strict.antitoneOn hm (S z).admissible h)

theorem scale : ContinuousAt (fun z => (S z).L) x := by
  have ht := H.pairing H.psi (S x).admissible (fun _ _ => 1) (fun _ => measurable_const)
    (fun _ _ => continuousAt_const) (B := 1) (fun _ _ hy => by simp [hy.le])
  simp only [one_mul] at ht
  exact ht.inv₀ (inv_pos.mp (S x).L_pos).ne'

theorem mean (F : X → ℝ → ℝ) (hm : ∀ z, Measurable (F z))
    (hf : ∀ y > 0, ContinuousAt (fun z => F z y) x)
    {B : ℝ} (hb : ∀ z, ∀ y > 0, |F z y| ≤ B*(1+y)) :
    ContinuousAt (fun z => ∫ y, (S z).u y * F z y ∂ray) x := by
  have ht := H.scale.mul (H.pairing H.psi (S x).admissible F hm hf hb)
  simp only [Slice.u,mul_assoc,integral_const_mul]
  simpa only [Pi.mul_def,mul_comm (F _ _)] using ht

end Variation

end
end LSV.Calibration.CIR
