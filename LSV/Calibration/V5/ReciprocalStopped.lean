/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.V5.ReciprocalStop

/-!
# Reciprocal identity on each event where the localization reaches the horizon
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace LSV.Calibration.V5
noncomputable section

open ProbabilityTheory
namespace CIRLoading
namespace Mesh



open OriginalLSVCoefficientValues
variable {d : OriginalLSVCoefficientValues} {hT : 0 < d.T}
  {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration (Icc (0:ℝ) d.T) (inferInstance : MeasurableSpace Ω)}
  {W k u : Icc (0:ℝ) d.T → Ω → ℝ}
  {X M N : Ω → C(Icc (0:ℝ) d.T,ℝ)} {L : Ω → Icc (0:ℝ) d.T}


theorem row_bound {R y : ℝ} (g : ℝ) (hr : 0 < R) (hy : R⁻¹ ≤ y) :
    |slope g y| ≤ g^2*R^2 ∧ |curvature g y| ≤ g^2*R^3 := by
  have hn := (inv_pos.mpr hr).trans_le hy
  have hd : y⁻¹ ≤ R := (inv_le_comm₀ hr hn).mp hy
  unfold slope curvature
  rw [abs_div,abs_neg,abs_of_nonneg (sq_nonneg g),abs_of_nonneg (sq_nonneg y),
    abs_of_nonneg (by positivity : 0 ≤ g^2/y^3),div_eq_mul_inv,div_eq_mul_inv,← inv_pow,← inv_pow]
  exact ⟨mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hd 2) (sq_nonneg _),
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hd 3) (sq_nonneg _)⟩

set_option maxHeartbeats 5500000 in
theorem stopped [Fact (0 ≤ d.T)]
    (hcomplete : relativeCompletedFiltration μ ℱ = ℱ)
    (hW : FiniteHorizonBrownian d.T hT.le μ ℱ W) (hWc : ∀ w, Continuous (W · w))
    (hk : IsStronglyProgressive ℱ k) (hu : IsStronglyProgressive ℱ u)
    (hI : d.IsContinuousLocalUnitClockItoIntegral hT.le μ ℱ W
      (d.progressiveRealExtension hT.le k) M)
    (hJ : d.IsContinuousLocalUnitClockItoIntegral hT.le μ ℱ W
      (d.progressiveRealExtension hT.le u) N)
    {σ τ : ℕ → Ω → Icc (0:ℝ) d.T}
    (hMs : d.LocalBracketIntegralOnStops hT.le μ ℱ W (d.progressiveRealExtension hT.le k)
      (fun _ _ => 1) σ M)
    (hNs : d.LocalBracketIntegralOnStops hT.le μ ℱ W (d.progressiveRealExtension hT.le u)
      (fun _ _ => 1) τ N) (n : ℕ)
    (hσ : IsStoppingTime ℱ (fun w => (σ n w : WithTop (Icc (0:ℝ) d.T))))
    (hτ : IsStoppingTime ℱ (fun w => (τ n w : WithTop (Icc (0:ℝ) d.T))))
    (hL : IsStoppingTime ℱ (fun w => (L w : WithTop (Icc (0:ℝ) d.T))))
    (hl : ∀ w, L w ≤ σ n w) (hl' : ∀ w, L w ≤ τ n w)
    (hx : StronglyAdapted ℱ (fun t w => X w t))
    (b : ℝ → Ω → ℝ) (hb : ∀ᵐ w ∂μ, Measurable (b · w) ∧ IntegrableOn (b · w) (Ioc 0 d.T))
    (he : ∀ᵐ w ∂μ, ∀ t, X w t = X w ⟨0,le_rfl,hT.le⟩ + M w t + primitive (b · w) t)
    (g : ℝ) (hs : ∀ t w, u t w = slope g (X w t)*k t w)
    {R : ℝ} (hr : 0 < R)
    (hrange : ∀ w, 0 < (L w).val → ∀ u ≤ L w, |M w u| ≤ R ∧
      |primitive (fun x => (d.progressiveRealExtension hT.le k x w)^2) u| ≤ R ∧
      R⁻¹ ≤ X w u)
    (t : Icc (0:ℝ) d.T) :
    ∀ᵐ w ∂μ, (L w).val = d.T →
      reciprocal g (X w t) - reciprocal g (X w ⟨0,le_rfl,hT.le⟩) =
        N w t + (∫ x in Ioc 0 t.val,slope g (X w (scalarTimeClamp d.T hT.le x))*b x w) +
        (∫ x in Ioc 0 t.val,curvature g (X w (scalarTimeClamp d.T hT.le x))*
          (d.progressiveRealExtension hT.le k x w)^2) := by
  let t₀ : Icc (0:ℝ) d.T := ⟨0,le_rfl,hT.le⟩
  let Y := floorPath L X R⁻¹
  let F := d.progressiveRealExtension hT.le k
  let θ := d.stoppedBracketDensity (fun _ _ => 1) L
  let q := fun s w => (F s w)^2*θ s w
  let B := d.stoppedBracketDensity b L
  let A (t : Icc (0:ℝ) d.T) w := primitive (q · w) t
  have hYeq (w) (h : 0 < (L w).val) (v) (hv : v ≤ L w) : Y v w = X w v := by
    simp only [Y,floorPath,cut,min_eq_left hv,max_eq_right (hrange w h v hv).2.2]
  obtain ⟨hm,hn,hn₂,hqm,hqi,hMa,hNa,hMN⟩ := brackets (hT := hT)
    hcomplete hW hWc hk hu hI hJ hMs hNs n hσ hτ hL hl hl' (fun v w => slope g (Y v w))
    (fun w v hv => by rw [hs,hYeq w (hv.1.trans_le hv.2) v hv.2])
  have hθae : ∀ᵐ z : Ω × ℝ ∂μ.prod (volume.restrict (Ioc 0 d.T)), 0 ≤ θ z.2 z.1 :=
    ae_of_all _ (fun z => indicator_nonneg (fun _ _ => zero_le_one) _)
  have hClock := weighted_energy_primitive_continuous_monotone μ d.T hT.le F θ hqi hθae
  have hAi (v w) : A v w = primitive (fun x => (F x w)^2) (min v (L w)) := by
    have hh (s w) : q s w = d.stoppedBracketDensity (fun x z => (F x z)^2) L s w := by
      by_cases hg : s ∈ Iic (L w).val <;> simp [q,θ,stoppedBracketDensity,hg]
    simp only [A,primitive,hh]
    exact d.stoppedBracketDensity_primitive _ L v w
  have hBi (v w) : primitive (B · w) v = primitive (b · w) (min v (L w)) :=
    d.stoppedBracketDensity_primitive _ L v w
  have hbi : ∀ᵐ w ∂μ, Measurable (B · w) ∧ IntegrableOn (B · w) (Ioc 0 d.T) :=
    hb.mono (fun w hw => ⟨hw.1.indicator measurableSet_Iic,hw.2.indicator measurableSet_Iic⟩)
  have hYa : StronglyAdapted ℱ Y := by
    have hs : StronglyAdapted ℱ (fun t w => X w (min t (L w))) := by
      convert hx.stoppedProcess (fun w => (X w).continuous) hL using 1
      funext t w
      unfold stoppedProcess
      rw [← WithTop.coe_min,WithTop.untopA_eq_untop WithTop.coe_ne_top,WithTop.untop_coe]
    exact fun t => (continuous_const.max continuous_id).comp_stronglyMeasurable (hs t)
  have hYc (w) : Continuous (Y · w) :=
    (continuous_const.max continuous_id).comp ((X w).continuous.comp (continuous_id.min continuous_const))
  have hYp := hYa.isStronglyProgressive_of_continuous hYc
  have hYm : Measurable (fun z : Icc (0 : ℝ) d.T × Ω => Y z.1 z.2) := by
    have hm : Measurable (fun z : Icc (0 : ℝ) d.T × Ω => (z.1.val,z.2)) :=
      (measurable_subtype_coe.comp measurable_fst).prodMk measurable_snd
    have he := (d.progressiveRealExtension_measurable hT.le ℱ Y hYp).comp hm
    convert he using 1
    funext z
    have hz : scalarTimeClamp d.T hT.le z.1.val = z.1 :=
      Subtype.ext (scalarTimeClamp_value d.T hT.le z.1.val z.1.2)
    simp only [Function.comp_apply,progressiveRealExtension,hz]

  have he' : ∀ᵐ w ∂μ, ∀ u v, Y v w-Y u w = cut L M v w-cut L M u w+
      (primitive (B · w) v-primitive (B · w) u) := by
    filter_upwards [he] with w hw u v
    rw [hBi,hBi]
    unfold cut
    rcases (L w).2.1.eq_or_lt with h|h
    · simp only [Y,floorPath,cut,min_eq_right (show L w ≤ u from h.symm.trans_le u.2.1),
        min_eq_right (show L w ≤ v from h.symm.trans_le v.2.1)]
      ring
    have heq (r) : Y r w = X w (min r (L w)) :=
      max_eq_right (hrange w h _ (min_le_right r _)).2.2
    rw [heq,heq,hw (min v _),hw (min u _)]
    ring
  let D := max (max 1 R) (max (g^2*R^2) (g^2*R^3))
  have hd : R ≤ D := le_trans (le_max_right _ _) (le_max_left _ _)
  have hD : 1 ≤ D := le_trans (le_max_left _ _) (le_max_left _ _)
  have hh := reciprocal_ito hT.le (s := t₀) (t := t) t.2.1 g Y B hYa hYm
    (ae_of_all _ (fun w => ⟨hYc w,fun v => (inv_pos.mpr hr).trans_le (le_max_left _ _)⟩))
    hm hn hn₂ (ae_of_all _ (fun w => (M w).continuous.comp (continuous_id.min continuous_const)))
    hMa hNa hMN hqm hqi hbi he' hD (by
      filter_upwards [hClock,hI.initial_zero] with w hw hw₀
      refine ⟨hw.1,hw.2,fun v => ?_⟩
      obtain ⟨h₁,h₂⟩ := row_bound g hr (show R⁻¹ ≤ Y v w from le_max_left _ _)
      refine ⟨?_,?_,h₁.trans ((le_max_left _ _).trans (le_max_right _ _)),
        h₂.trans ((le_max_right _ _).trans (le_max_right _ _))⟩
      · rcases (L w).2.1.eq_or_lt with h|h
        · have hz : L w = t₀ := Subtype.ext h.symm
          change M w t₀ = 0 at hw₀
          simpa only [cut,hz,min_eq_right (show t₀ ≤ v from v.2.1),hw₀,abs_zero] using hr.le.trans hd
        exact (hrange w h _ (min_le_right v _)).1.trans hd
      change |A v w| ≤ D
      rw [hAi]
      rcases (L w).2.1.eq_or_lt with h|h
      · have hz : L w = t₀ := Subtype.ext h.symm
        simpa [hz,min_eq_right (show t₀ ≤ v from v.2.1),primitive,t₀] using hr.le.trans hd
      exact (hrange w h _ (min_le_right v _)).2.1.trans hd)
  filter_upwards [hh,hJ.initial_zero] with w hw hw₀ h
  have ht (r : Icc (0:ℝ) d.T) : r ≤ L w := r.2.2.trans_eq h.symm
  have hy (r) := hYeq w (hT.trans_eq h.symm) r (ht r)
  change N w t₀ = 0 at hw₀
  simp only [hy,cut,min_eq_left (ht _),hw₀,sub_zero] at hw
  refine hw.trans ?_
  have hθ (x : ℝ) (hx : x ∈ Ioc 0 t.val) : x ∈ Iic (L w).val :=
    hx.2.trans (ht t)
  congr 1
  · congr 1
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    rw [show B x w = b x w from indicator_of_mem (hθ x hx) _]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  simp only [stoppedBracketDensity,indicator_of_mem (hθ x hx),mul_one]

end Mesh
end CIRLoading

end
end LSV.Calibration.V5
