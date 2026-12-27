/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.StrongExistence.ConditionalMomentSections
import LSV.StrongExistence.ReciprocalMomentBudget

/-! Putting the reciprocal-moment budgets and the spatially weak moment
identity into the two mixed bounds of the chapter. -/

open MeasureTheory Set Filter
open scoped ENNReal Topology
set_option autoImplicit false
set_option maxHeartbeats 2600000

namespace LSV

/-- The conditional-moment Sobolev estimate on a compact price interval,
from the scalar weak identity and its conditional fibre bounds. The
approximation is only required to converge almost everywhere in the original
moments. The scalar marginal and all three energy terms keep their roles
from Lemma 15.3. -/
theorem conditional_moment_sobolev_of_fibre_bounds
    {E : Type*} [MeasurableSpace E] (ν : Measure E) [SFinite ν]
    {a b β : ℝ} (hab : a < b) (hβ : 1 < β)
    (M m n : ℕ → E × ℝ → ℝ) (Mlim : E × ℝ → ℝ)
    (hM : ∀ j, Measurable (M j)) (hm : ∀ j, Measurable (m j)) (hn : ∀ j, Measurable (n j))
    (hMlim : Measurable Mlim)
    (hweak : ∀ᵐ t ∂ν, ∀ j, HasWeakScalarDerivative (fun x => M j (t,x))
      (fun x => M j (t,x) * (m j (t,x) + n j (t,x))))
    (hpos : ∀ᵐ t ∂ν, ∀ j, ∀ᵐ x ∂volume.restrict (Icc a b), 0 < M j (t,x))
    (hposlim : ∀ᵐ t ∂ν, ∀ᵐ x ∂volume.restrict (Icc a b), 0 < Mlim (t,x))
    (hlim : ∀ᵐ t ∂ν, ∀ᵐ x ∂volume.restrict (Icc a b),
      Tendsto (fun j => M j (t,x)) atTop (𝓝 (Mlim (t,x))))
    (q D N P : ℕ → E × ℝ → ℝ≥0∞)
    (hq : ∀ j, Measurable (q j)) (hD : ∀ j, Measurable (D j))
    (hN : ∀ j, Measurable (N j)) (hP : ∀ j, Measurable (P j))
    (c CD CN CP : ℝ≥0∞) (hc₀ : c ≠ 0) (hcfin : c ≠ ∞)
    (hCD : CD ≠ ∞) (hCN : CN ≠ ∞) (hCP : CP ≠ ∞)
    (hc : ∀ j, ∀ᵐ t ∂ν, ∀ᵐ x ∂volume.restrict (Ioc a b), c ≤ q j (t,x)) :
    let μ := volume.restrict (Ioc a b)
    let Q := fun j t => μ.withDensity (fun x => q j (t,x))
    (∀ j, ∀ᵐ t ∂ν, Q j t Set.univ ≤ 1) →
    (∀ j, ∀ᵐ t ∂ν, ∀ᵐ x ∂Q j t,
      ENNReal.ofReal |m j (t,x) / Real.sqrt (M j (t,x))| ≤
        D j (t,x) ^ (1 / 2 : ℝ) * N j (t,x) ^ (1 / 2 : ℝ)) →
    (∀ j, ∀ᵐ t ∂ν, ∀ᵐ x ∂Q j t,
      (ENNReal.ofReal |n j (t,x) / Real.sqrt (M j (t,x))|)^2 ≤ P j (t,x)) →
    (∀ j, ∀ᵐ t ∂ν, ∀ᵐ x ∂Q j t,
      (ENNReal.ofReal |(Real.sqrt (M j (t,x)))⁻¹|)^2 ≤ N j (t,x)) →
    (∀ j, (∫⁻ t, (∫⁻ x, D j (t,x) ∂Q j t) ∂ν) ≤ CD) →
    (∀ j, ∀ᵐ t ∂ν, (∫⁻ x, N j (t,x)^β ∂Q j t) ≤ CN) →
    (∀ j, (∫⁻ t, (∫⁻ x, P j (t,x) ∂Q j t) ∂ν) ≤ CP) →
    let s := 2 * β / (1 + β)
    ∃ F G : E × ℝ → ℝ, Measurable F ∧ Measurable G ∧
      (∀ᵐ t ∂ν, AbsolutelyContinuousOnInterval (fun x => F (t,x)) a b ∧
        (fun x => (Real.sqrt (Mlim (t,x)))⁻¹) =ᵐ[volume.restrict (Icc a b)] (fun x => F (t,x)) ∧
        (fun x => G (t,x)) =ᵐ[μ] deriv (fun x => F (t,x))) ∧
      (∀ᵐ t ∂ν, (∫⁻ x, ENNReal.ofReal |F (t,x)| ^ s ∂μ) ≤ c⁻¹ * (1 + CN)) ∧
      (∫⁻ t, (∫⁻ x, ENNReal.ofReal |G (t,x)| ^ s ∂μ) ^ (2 / s) ∂ν) < ∞ := by
  intro μ Q hmass hmD hnP hFamp hCDt hCNt hCPt s
  have hβ₀ : 0 < β := zero_lt_one.trans hβ
  have hs₁ : 1 < s := (lt_div_iff₀ (by positivity : 0 < 1 + β)).2 (by linarith)
  have hs : 0 < s := zero_lt_one.trans hs₁
  let W := fun j w => M j w * (m j w + n j w)
  let A := fun j w => ENNReal.ofReal |m j w / Real.sqrt (M j w)|
  let B := fun j w => ENNReal.ofReal |n j w / Real.sqrt (M j w)|
  let K := fun j w => ENNReal.ofReal |-W j w / (2 * (Real.sqrt (M j w))^3)|
  let F₀ := fun j w => (Real.sqrt (M j w))⁻¹
  let f := fun w => (Real.sqrt (Mlim w))⁻¹
  have hW (j : ℕ) : Measurable (W j) := (hM j).mul ((hm j).add (hn j))
  have hA (j : ℕ) : Measurable (A j) := (continuous_abs.measurable.comp ((hm j).div (hM j).sqrt)).ennreal_ofReal
  have hB (j : ℕ) : Measurable (B j) := (continuous_abs.measurable.comp ((hn j).div (hM j).sqrt)).ennreal_ofReal
  have hKm (j : ℕ) : Measurable (K j) := (continuous_abs.measurable.comp
    ((hW j).neg.div (measurable_const.mul ((hM j).sqrt.pow_const 3)))).ennreal_ofReal
  have hF₀ (j : ℕ) : Measurable (F₀ j) := (hM j).sqrt.inv
  have hK (j : ℕ) : ∀ᵐ t ∂ν, ∀ᵐ x ∂Q j t, K j (t,x) ≤ A j (t,x) + B j (t,x) := by
    filter_upwards [hpos] with t ht
    have H := ae_restrict_of_ae_restrict_of_subset (μ := (volume : Measure ℝ)) Ioc_subset_Icc_self (ht j)
    have hp : ∀ᵐ x ∂Q j t, 0 < M j (t,x) := (withDensity_absolutelyContinuous _ _).ae_le H
    filter_upwards [hp] with x hx
    have h := ENNReal.ofReal_le_ofReal (inverse_root_gradient_abs_le (M j (t,x)) (m j (t,x)) (n j (t,x)) hx)
    rwa [ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)] at h
  let C := (c⁻¹ ^ (2 / s) * (4 * (2 : ℝ≥0∞) ^ (2 / s))) * (CD * CN ^ (1 / β) + CP)
  have hCfin : C ≠ ∞ := by
    have hc' : c⁻¹ ≠ ∞ := ENNReal.inv_ne_top.mpr hc₀
    apply ENNReal.mul_ne_top
    · exact ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by positivity) hc')
        (ENNReal.mul_ne_top (by norm_num) (ENNReal.rpow_ne_top_of_nonneg (by positivity) (by norm_num)))
    · exact ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top hCD
        (ENNReal.rpow_ne_top_of_nonneg (by positivity) hCN), hCP⟩
  have hC (j : ℕ) : (∫⁻ t, (∫⁻ x, K j (t,x)^s ∂μ) ^ (2 / s) ∂ν) ≤ C :=
    reciprocal_moment_mixed_gradient_budget ν μ (q j) (D j) (N j) (P j) (A j) (B j) (K j)
      (hq j) (hD j) (hN j) (hP j) (hA j) (hB j) (hKm j) β hβ c hc₀ hcfin
      (hc j) CD CN CP (hmass j) (hmD j) (hnP j) (hK j) (hCDt j) (hCNt j) (hCPt j)
  obtain ⟨F, G, hFm, hGm, hFsec, hE⟩ := mixed_inverse_root_closure_of_weak_moments
    ν hab hs₁ M W Mlim hM hW hMlim hweak hpos hposlim hlim C hCfin hC
  refine ⟨F, G, hFm, hGm, hFsec, ?_, hE.trans_lt (lt_top_iff_ne_top.mpr hCfin)⟩
  have hF₀bound (j : ℕ) : ∀ᵐ t ∂ν, (∫⁻ x, ENNReal.ofReal |F₀ j (t,x)| ^ s ∂μ) ≤ c⁻¹ * (1 + CN) := by
    filter_upwards [hc j, hmass j, hFamp j, hCNt j] with t hc hm ha hCN
    have hmap : Measurable (fun x : ℝ => (t,x)) := measurable_const.prodMk measurable_id
    exact reciprocal_moment_spatial_amplitude_budget μ (fun x => q j (t,x))
      (fun x => ENNReal.ofReal |F₀ j (t,x)|) (fun x => N j (t,x)) ((hq j).comp hmap)
      (continuous_abs.measurable.comp ((hF₀ j).comp hmap)).ennreal_ofReal c hc₀ hcfin hc β hβ CN hm ha hCN
  have hF₀lim : ∀ᵐ t ∂ν, ∀ᵐ x ∂μ, Tendsto (fun j => F₀ j (t,x)) atTop (𝓝 (f (t,x))) := by
    filter_upwards [hlim, hposlim] with t hlim hp
    filter_upwards [ae_restrict_of_ae_restrict_of_subset Ioc_subset_Icc_self hlim,
      ae_restrict_of_ae_restrict_of_subset Ioc_subset_Icc_self hp] with x hx hp
    have hc' : ContinuousAt (fun m : ℝ => (Real.sqrt m)⁻¹) (Mlim (t,x)) :=
      Real.continuous_sqrt.continuousAt.inv₀ (Real.sqrt_pos.mpr hp).ne'
    exact hc'.tendsto.comp hx
  have hlimBound := ae_spatial_energy_le_of_ae_limit ν (Ioc a b) hs F₀ f hF₀ hF₀lim _ hF₀bound
  filter_upwards [hlimBound, hFsec] with t ht ⟨_, he, _⟩
  have hEq : (fun x => f (t,x)) =ᵐ[μ] fun x => F (t,x) :=
    ae_restrict_of_ae_restrict_of_subset Ioc_subset_Icc_self he
  have hh := lintegral_congr_ae (hEq.mono (fun _ hx => congrArg (fun z : ℝ => ENNReal.ofReal |z| ^ s) hx))
  exact hh.symm.trans_le ht

end LSV
