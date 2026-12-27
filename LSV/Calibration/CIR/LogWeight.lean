/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.LogBands

/-!
# Time weights for the scalar estimate including the singular initial end
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open scoped ContDiff
namespace LogApprox
open Flux (radius radius_pos radius_le radius_limit)
open CIR.Dynamic (Budget)
variable {x y l r a b P K C L Z : ℝ} {n N : ℕ}

variable {q f g : ℝ → ℝ}

variable {Q E : ℝ × ℝ → ℝ} {I : Set ℝ} {τ : Measure ℝ} {z : ℝ × ℝ}

variable {T m j s : ℝ}


def clock (T m : ℝ) :=
  (volume.restrict (Ioc (0:ℝ) T)).withDensity (fun t => ENNReal.ofReal (t^m))

instance (T m : ℝ) : SFinite (clock T m) := by unfold clock; infer_instance

theorem clock_ae (T m : ℝ) : ∀ᵐ t ∂clock T m, t ∈ Ioo 0 T := by
  apply (withDensity_absolutelyContinuous _ _).ae_le
  rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
  exact ae_restrict_mem measurableSet_Ioo

theorem clock_transfer (T m : ℝ) (f : ℝ → ℝ) :
    (Integrable f (clock T m) ↔ IntegrableOn (fun t => t^m*f t) (Ioc 0 T)) ∧
    (∫ t, f t ∂clock T m) = ∫ t in Ioc (0:ℝ) T, t^m*f t := by
  have hh : Measurable (fun t : ℝ => t^m) := measurable_id.pow_const m
  have hu := hh.aemeasurable (μ := volume.restrict (Ioc 0 T))
  have hn : ∀ᵐ t ∂volume.restrict (Ioc (0:ℝ) T), 0 ≤ t^m :=
    (ae_restrict_mem measurableSet_Ioc).mono fun _ ht => Real.rpow_nonneg ht.1.le _
  rw [clock,integrable_withDensity_iff_integrable_smul₀' hu.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),integral_withDensity_ofReal _ _ hu hn]
  refine ⟨integrable_congr ?_,rfl⟩
  filter_upwards [hn] with z hz
  simp only [smul_eq_mul,ENNReal.toReal_ofReal hz]

theorem clock_one (ht : 0 < T) (hm : 0 ≤ m) : Budget (clock T m) (fun _ => 1) (T^m*T) := by
  have ha := clock_transfer T m (fun _ => 1)
  simp only [mul_one] at ha
  have hi : IntegrableOn (fun t : ℝ => t^m) (Ioc 0 T) :=
    ((continuous_id.rpow_const (fun _ => Or.inr hm)).continuousOn.integrableOn_compact
      isCompact_Icc).mono_set Ioc_subset_Icc_self
  refine ⟨ha.1.mpr hi,?_⟩
  rw [ha.2]
  apply (integral_mono_ae hi (integrable_const (T^m)) ?_).trans_eq
  · rw [integral_const,Measure.real,Measure.restrict_apply_univ,Real.volume_Ioc,
      sub_zero,ENNReal.toReal_ofReal ht.le,smul_eq_mul,mul_comm]
  exact (ae_restrict_mem measurableSet_Ioc).mono fun _ h => rpow_le_rpow h.1.le h.2 hm

theorem clock_score (h : V5.ScoreBands T j K f) (ht : 0 < T)
    (hk : 0 ≤ K) (hm : 0 ≤ m) (hj : j/2 ≤ m) :
    Budget (clock T m) f (fee T m j K*T) := by
  have hh := dyadic_fee h ht hk hm hj
  have he := clock_transfer T m f
  exact ⟨he.1.mpr hh.integrable,he.2.le.trans hh.upper⟩

theorem product_budget [SFinite τ] (hE : Measurable E)
    (hn : ∀ᵐ t ∂τ, ∀ x, 0 ≤ E (t,x)) (hi : ∀ᵐ t ∂τ, Integrable (row E t))
    (h : Budget τ f K) (he : ∀ᵐ t ∂τ, (∫ x, E (t,x)) = f t) :
    Budget (plane τ) E K := by
  have hj : Integrable E (plane τ) := by
    refine (integrable_prod_iff hE.aestronglyMeasurable).mpr ⟨hi,h.integrable.congr ?_⟩
    filter_upwards [hn,he] with t ht ht'
    rw [← ht']
    simp_rw [Real.norm_of_nonneg (ht _)]
  exact ⟨hj,((integral_prod E hj).trans (integral_congr_ae he)).le.trans h.upper⟩

end LogApprox
end
end LSV.Calibration.CIR
