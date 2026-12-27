/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.LocalizedItoIntegrandCongruence
import LSV.LocalizedItoRepresentatives

/-!
# Changing a stochastic integrand on a null set of paths

The elementary finite-energy approximation is unaffected. For the
compensator of each stopped integral, relative completion transports
adaptedness to the new Borel version as well as the martingale identities.
The energy argument is adapted from LSV.LocalizedItoIntegrandCongruence.
-/

open MeasureTheory ProbabilityTheory Set Filter
set_option autoImplicit false
namespace LSV.Interval
noncomputable section

variable {ι Ω : Type*} [Preorder ι] [MeasurableSpace Ω] {μ : Measure Ω}
  {F : Filtration ι (inferInstance : MeasurableSpace Ω)} {X Y : ι → Ω → ℝ}

theorem martingale_version (h : Martingale X F μ) (ha : StronglyAdapted F Y)
    (he : ∀ t, X t =ᵐ[μ] Y t) : Martingale Y F μ := by
  refine ⟨ha,fun s t hst => ?_⟩
  exact (condExp_congr_ae (he t).symm).trans ((h.condExp_ae_eq hst).trans (he s))

theorem martingale_completed (h : Martingale X F μ) (hc : relativeCompletedFiltration μ F = F)
    (hm : ∀ t, Measurable (Y t)) (he : ∀ t, X t =ᵐ[μ] Y t) : Martingale Y F μ := by
  apply martingale_version h _ he
  have hh := stronglyAdapted_relativeCompleted_of_ae μ F Y hm
    (fun t => (h.stronglyMeasurable t).aestronglyMeasurable.congr (he t))
  rwa [hc] at hh

variable {d : OriginalLSVCoefficientValues} {hT : 0 ≤ d.T}
  {ℱ : Filtration (Icc (0:ℝ) d.T) (inferInstance : MeasurableSpace Ω)}
  {W : Icc (0:ℝ) d.T → Ω → ℝ} {a b θ : ℝ → Ω → ℝ}

theorem energy_version {J : Icc (0:ℝ) d.T → Ω → ℝ}
    (h : d.IsFiniteBracketEnergyItoIntegral hT μ ℱ W θ a J)
    (hm : Measurable (fun w : ℝ × Ω => b w.1 w.2))
    (he : ∀ᵐ z ∂μ, (fun s => a s z) =ᵐ[volume.restrict (Ioc 0 d.T)] (fun s => b s z)) :
    d.IsFiniteBracketEnergyItoIntegral hT μ ℱ W θ b J := by
  have hp : (fun w : Ω × ℝ => a w.2 w.1) =ᵐ[μ.prod (volume.restrict (Ioc 0 d.T))]
      (fun w => b w.2 w.1) :=
    (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun
      (h.integrand_measurable.comp measurable_swap) (hm.comp measurable_swap))).mpr he
  have hw : (fun w : Ω × ℝ => a w.2 w.1) =ᵐ[d.bracketEnergyMeasure μ θ]
      (fun w => b w.2 w.1) := (withDensity_absolutelyContinuous _ _).ae_eq hp
  obtain ⟨Fn,Jn,hJn,hJa,hE,hI⟩ := h.approximation
  refine ⟨hm,h.integrand_memLp.ae_eq hw,h.integral_memLp,Fn,Jn,hJn,hJa,?_,hI⟩
  have heq (n : ℕ) : (∫ w, (Fn n w.2 w.1-b w.2 w.1)^2 ∂d.bracketEnergyMeasure μ θ) =
      ∫ w, (Fn n w.2 w.1-a w.2 w.1)^2 ∂d.bracketEnergyMeasure μ θ :=
    integral_congr_ae (hw.mono (fun _ h' => by dsimp only at h' ⊢; rw [h']))
  simpa only [heq] using hE

theorem integral_version {J : Ω → C(Icc (0:ℝ) d.T,ℝ)}
    (h : d.IsContinuousLocalUnitClockItoIntegral hT μ ℱ W a J)
    (hc : relativeCompletedFiltration μ ℱ = ℱ)
    (hm : Measurable (fun w : ℝ × Ω => b w.1 w.2))
    (he : ∀ᵐ z ∂μ, (fun s => a s z) =ᵐ[volume.restrict (Ioc 0 d.T)] (fun s => b s z)) :
    d.IsContinuousLocalUnitClockItoIntegral hT μ ℱ W b J := by
  obtain ⟨σ,hσ,hmono,hend,hJ⟩ := h
  refine ⟨σ,hσ,hmono,hend,hJ.measurable_integral,hJ.integral_adapted,hJ.integral_martingale,
    fun n => energy_version (hJ.integral_property n) hm he,?_⟩
  intro n
  apply martingale_completed (hJ.integral_compensator n) hc
  · intro t
    have hs := d.finite_stoppingTime_measurable ℱ (σ n) (hσ n)
    have hθ := d.stoppedBracketDensity_measurable (fun _ _ => 1) measurable_const _ hs
    have hx := ((hJ.integral_martingale n).stronglyMeasurable t).measurable.mono (ℱ.le t) le_rfl
    exact (hx.pow_const 2).sub (((hm.pow_const 2).mul hθ).stronglyMeasurable.integral_prod_left'
      (μ := volume.restrict (Ioc 0 t.val))).measurable
  intro t
  filter_upwards [he] with z hz
  congr 1
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc le_rfl t.2.2) hz] with r hr
  rw [hr]

end
end LSV.Interval
