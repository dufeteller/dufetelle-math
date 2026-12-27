/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.StrongExistence.ScalarStoppedItoData
import LSV.StrongExistence.StoppedPriceDifference

/-! Quadratic data of the difference of two scalar coordinates driven by
the same two Brownian inputs. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal

noncomputable section

namespace LSV.OriginalLSVCoefficientValues

variable {d : OriginalLSVCoefficientValues} {hT : 0 < d.T}
  {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration (Icc (0 : ℝ) d.T) (inferInstance : MeasurableSpace Ω)}

set_option maxHeartbeats 3200000 in
/-- The state difference after a common stop has the signed drift difference
and the sum of the two squared diffusion differences as its bracket density. -/
theorem exists_stopped_two_driver_difference_ito_data
    (hc : relativeCompletedFiltration μ ℱ = ℱ)
    (U V a₁ a₂ c₁ c₂ : Icc (0 : ℝ) d.T → Ω → ℝ)
    (hU : FiniteHorizonBrownian d.T hT.le μ ℱ U) (hV : FiniteHorizonBrownian d.T hT.le μ ℱ V)
    (hUc : ∀ ξ, Continuous (U · ξ)) (hVc : ∀ ξ, Continuous (V · ξ))
    (hUV : Martingale (fun t ξ => U t ξ * V t ξ) ℱ μ)
    (ha₁ : IsStronglyProgressive ℱ a₁) (ha₂ : IsStronglyProgressive ℱ a₂)
    (hc₁ : IsStronglyProgressive ℱ c₁) (hc₂ : IsStronglyProgressive ℱ c₂)
    (Z J₁ J₂ K₁ K₂ : Ω → C(Icc (0 : ℝ) d.T, ℝ))
    (hZa : StronglyAdapted ℱ (fun t ξ => Z ξ t))
    (hJ₁ : d.IsContinuousLocalUnitClockItoIntegral hT.le μ ℱ U
      (d.progressiveRealExtension hT.le a₁) J₁)
    (hJ₂ : d.IsContinuousLocalUnitClockItoIntegral hT.le μ ℱ U
      (d.progressiveRealExtension hT.le a₂) J₂)
    (hK₁ : d.IsContinuousLocalUnitClockItoIntegral hT.le μ ℱ V
      (d.progressiveRealExtension hT.le c₁) K₁)
    (hK₂ : d.IsContinuousLocalUnitClockItoIntegral hT.le μ ℱ V
      (d.progressiveRealExtension hT.le c₂) K₂)
    (b : ℝ → Ω → ℝ) (hb : Measurable (fun z : ℝ × Ω => b z.1 z.2))
    (hZ : ∀ᵐ ξ ∂μ, ∀ t, Z ξ t = Z ξ ⟨0,le_rfl,hT.le⟩ +
      ((J₁ ξ t-J₂ ξ t)+(K₁ ξ t-K₂ ξ t)) + ∫ r in Ioc 0 t.val, b r ξ)
    (τ : Ω → Icc (0 : ℝ) d.T)
    (hτ : IsStoppingTime ℱ (fun ξ => (τ ξ : WithTop (Icc (0 : ℝ) d.T))))
    (R L A : ℝ) (hR : 0 ≤ R) (hL : 0 ≤ L) (hA : 0 ≤ A)
    (hS : ∀ᵐ ξ ∂μ, ∀ t, |Z ξ (min t (τ ξ))| ≤ R)
    (hbd : ∀ᵐ z : Ω × ℝ ∂μ.prod (volume.restrict (Ioc 0 d.T)),
      z.2 ≤ (τ z.1).val → |b z.2 z.1| ≤ L ∧
        |d.progressiveRealExtension hT.le a₁ z.2 z.1| ≤ A ∧
        |d.progressiveRealExtension hT.le a₂ z.2 z.1| ≤ A ∧
        |d.progressiveRealExtension hT.le c₁ z.2 z.1| ≤ A ∧
        |d.progressiveRealExtension hT.le c₂ z.2 z.1| ≤ A) :
    let F := d.progressiveRealExtension hT.le (Ω := Ω)
    let θ := d.stoppedBracketDensity (fun _ _ => 1) τ
    ∃ Q : BoundedScalarItoData μ ℱ (2*R+L*d.T) L,
      Q.state = (fun t ξ => Z ξ (min t (τ ξ))) ∧ Q.drift = d.stoppedBracketDensity b τ ∧
      ∀ s ξ, (Q.diff s ξ)^2 = ((F a₁ s ξ-F a₂ s ξ)^2+(F c₁ s ξ-F c₂ s ξ)^2)*θ s ξ := by
  intro F θ
  let : Fact (0 ≤ d.T) := ⟨hT.le⟩
  let stop := fun (J : Ω → C(Icc (0 : ℝ) d.T, ℝ)) t ξ => J ξ (min t (τ ξ))
  obtain ⟨hm₁,hi₁,_⟩ := d.finite_scalar_integral_at_bounded_stop (hT := hT)
    hc U a₁ hU hUc ha₁ J₁ hJ₁ τ hτ A hA (hbd.mono fun _ h hz => (h hz).2.1)
  obtain ⟨hm₂,hi₂,_⟩ := d.finite_scalar_integral_at_bounded_stop (hT := hT)
    hc U a₂ hU hUc ha₂ J₂ hJ₂ τ hτ A hA (hbd.mono fun _ h hz => (h hz).2.2.1)
  obtain ⟨hn₁,hk₁,_⟩ := d.finite_scalar_integral_at_bounded_stop (hT := hT)
    hc V c₁ hV hVc hc₁ K₁ hK₁ τ hτ A hA (hbd.mono fun _ h hz => (h hz).2.2.2.1)
  obtain ⟨hn₂,hk₂,_⟩ := d.finite_scalar_integral_at_bounded_stop (hT := hT)
    hc V c₂ hV hVc hc₂ K₂ hK₂ τ hτ A hA (hbd.mono fun _ h hz => (h hz).2.2.2.2)
  obtain ⟨_,hM,hcomp⟩ := d.stopped_price_integrals_difference_compensator hT μ ℱ hc
    U V a₁ a₂ c₁ c₂ (stop J₁) (stop J₂) (stop K₁) (stop K₂)
    hU hV hUc hVc hUV τ hτ ha₁ ha₂ hc₁ hc₂ hm₁ hm₂ hn₁ hn₂ hi₁ hi₂ hk₁ hk₂
  let M := fun t ξ => (stop J₁ t ξ-stop J₂ t ξ)+(stop K₁ t ξ-stop K₂ t ξ)
  let B := d.stoppedBracketDensity b τ
  let q := fun s ξ => ((F a₁ s ξ-F a₂ s ξ)^2+(F c₁ s ξ-F c₂ s ξ)^2)*θ s ξ
  let D := fun s ξ => Real.sqrt (q s ξ)
  have he (s : ℝ) (ξ : Ω) : (D s ξ)^2 = q s ξ :=
    Real.sq_sqrt (mul_nonneg (by positivity) (indicator_nonneg (fun _ _ => zero_le_one) _))
  have hD₂ : Martingale (fun t ξ => (M t ξ)^2-∫ r in Ioc 0 t.val,(D r ξ)^2) ℱ μ := by
    simp_rw [he]
    exact hcomp
  have hMc : ∀ᵐ ξ ∂μ, Continuous (M · ξ) := by
    refine ae_of_all _ fun ξ => ?_
    have hstop (J : Ω → C(Icc (0 : ℝ) d.T, ℝ)) :
        Continuous (fun t => stop J t ξ) := (J ξ).continuous.comp (continuous_id.min continuous_const)
    exact ((hstop J₁).sub (hstop J₂)).add ((hstop K₁).sub (hstop K₂))
  have hτm := d.finite_stoppingTime_measurable ℱ τ hτ
  have hBm := (d.stoppedBracketDensity_measurable b hb τ hτm).comp measurable_swap
  have hθm := d.stoppedBracketDensity_measurable (fun _ _ => (1 : ℝ)) measurable_const τ hτm
  have hF (a : Icc (0 : ℝ) d.T → Ω → ℝ) (ha : IsStronglyProgressive ℱ a) :
      Measurable (fun z : ℝ × Ω => F a z.1 z.2) :=
    d.progressiveRealExtension_measurable hT.le ℱ a ha
  have hDm : Measurable (fun z : Ω × ℝ => D z.2 z.1) :=
    (Real.continuous_sqrt.measurable.comp
      (((((hF a₁ ha₁).sub (hF a₂ ha₂)).pow_const 2).add
        (((hF c₁ hc₁).sub (hF c₂ hc₂)).pow_const 2)).mul hθm)).comp measurable_swap
  have hE : ∀ᵐ ξ ∂μ, ∀ t, Z ξ (min t (τ ξ)) =
      Z ξ ⟨0,le_rfl,hT.le⟩+M t ξ+∫ r in Ioc 0 t.val,B r ξ := by
    filter_upwards [hZ] with ξ hξ t
    change Z ξ (min t (τ ξ)) = Z ξ ⟨0,le_rfl,hT.le⟩+M t ξ+d.bracketDensityPrimitive B t ξ
    rw [d.stoppedBracketDensity_primitive]
    exact hξ _
  have hB : ∀ᵐ z : Ω × ℝ ∂μ.prod (volume.restrict (Ioc 0 d.T)),
      |B z.2 z.1| ≤ L ∧ |D z.2 z.1| ≤ 4*A := by
    filter_upwards [hbd] with z hz
    by_cases h : z.2 ≤ (τ z.1).val
    · obtain ⟨hb',h₁,h₂,h₃,h₄⟩ := hz h
      have haGap := (abs_sub (F a₁ z.2 z.1) (F a₂ z.2 z.1)).trans (add_le_add h₁ h₂)
      have hcGap := (abs_sub (F c₁ z.2 z.1) (F c₂ z.2 z.1)).trans (add_le_add h₃ h₄)
      have ha₂ := pow_le_pow_left₀ (abs_nonneg _) haGap 2
      have hc₂ := pow_le_pow_left₀ (abs_nonneg _) hcGap 2
      rw [sq_abs] at ha₂ hc₂
      refine ⟨by simpa [B,stoppedBracketDensity,h] using hb',?_⟩
      rw [abs_of_nonneg (Real.sqrt_nonneg _)]
      refine (Real.sqrt_le_sqrt (?_ : q z.2 z.1 ≤ (4*A)^2)).trans_eq (Real.sqrt_sq (by positivity))
      simp only [q,θ,stoppedBracketDensity,indicator_of_mem (show z.2 ∈ Iic (τ z.1).val from h),mul_one]
      nlinarith only [ha₂,hc₂,sq_nonneg A]
    · simpa [B,D,q,θ,stoppedBracketDensity,h] using And.intro hL (show 0 ≤ 4*A by positivity)
  obtain ⟨Q,hQs,_,hQb,hQd⟩ := d.exists_stopped_expected_ito_data (hT := hT)
    Z hZa τ hτ M hM hMc B D hBm hDm hD₂ hE R L (4*A) hR hL hS hB
  exact ⟨Q,hQs,hQb,by simpa only [hQd] using he⟩

end LSV.OriginalLSVCoefficientValues
