/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.GainFields
import LSV.Calibration.CIR.SignedLaw

/-!
# From dyadic moment bounds to real powers on the weighted price law
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open V5.Parabolic (Field)
open LSV.Interval (PriceDensity SectionDerivative)
open Flux (radius radius_pos radius_le radius_limit)
open LogApprox (law clock)
namespace Morrey

variable {T m p B s d : ℝ} {Q : ℝ → ProbabilityMeasure ℝ} {q : PriceDensity T Q}
  {n : ℕ} {f g J : Field}

theorem Whole.price (hf : Whole T Q n B f) (hQ : Continuous Q) :
    Dynamic.Budget (Fisher.occupation T Q hQ) (fun z => |z.1*f z|^(n:ℝ)) B := by
  let G : Field := fun z => |z.1*f z|^(n:ℝ)
  have he : ∀ᵐ t ∂Fisher.times T,
      Integrable (fun x => G (t,x)) (Q t : Measure ℝ) ∧
      (∫ x, ‖G (t,x)‖ ∂(Q t : Measure ℝ)) = pricePower Q n f t ∧
      (∫ x, G (t,x) ∂(Q t : Measure ℝ)) = pricePower Q n f t := by
    filter_upwards [hf.2.1,ae_restrict_mem measurableSet_Ioc] with t hi ht
    have hu (x : ℝ) : G (t,x) = t^n * |f (t,x)|^(n:ℝ) := by
      simp only [G,Real.rpow_natCast,abs_mul,abs_of_pos ht.1,mul_pow]
    have hn (x : ℝ) : 0 ≤ G (t,x) := by unfold G; positivity
    simp only [Real.norm_of_nonneg (hn _)]
    simp only [hu,integral_const_mul,pricePower,and_true]
    exact hi.const_mul _
  have hm : Measurable G :=
    (continuous_abs.measurable.comp (measurable_fst.mul hf.1)).pow_const _
  have hi : Integrable G (Fisher.occupation T Q hQ) :=
    (Measure.integrable_compProd_iff hm.aestronglyMeasurable).mpr
      ⟨he.mono fun _ h => h.1,hf.2.2.1.congr (he.mono fun _ h => h.2.1.symm)⟩
  exact ⟨hi,((Measure.integral_compProd hi).trans (integral_congr_ae
    (he.mono fun _ h => h.2.2))).le.trans hf.2.2.2⟩

theorem weighted_iff (q : PriceDensity T Q) (hQ : Continuous Q) :
    Dynamic.Budget (law (clock T m) q.q) g B ↔
      Dynamic.Budget (Fisher.occupation T Q hQ) (fun z => z.1^m*g z) B := by
  let μ := Fisher.occupation T Q hQ
  have he : law (clock T m) q.q =
      μ.withDensity (fun z => ENNReal.ofReal (z.1^m)) := by
    have ht : Measurable (fun t : ℝ => ENNReal.ofReal (t^m)) :=
      (measurable_id.pow_const m).ennreal_ofReal
    have hz : Measurable (fun z : ℝ × ℝ => ENNReal.ofReal (z.1^m)) := ht.comp measurable_fst
    unfold μ law clock LogApprox.plane
    rw [Fisher.occupation_eq q hQ,prod_withDensity_left ht,
      ← withDensity_mul _ q.measurable.ennreal_ofReal hz,
      ← withDensity_mul _ hz q.measurable.ennreal_ofReal,mul_comm]
    rfl
  have hm : AEMeasurable (fun z : ℝ × ℝ => z.1^m) μ :=
    (measurable_fst.pow_const m).aemeasurable
  have hd : ∀ᵐ z ∂μ, z.1 ∈ Ioc 0 T := by
    rw [show μ = _ from Fisher.occupation_eq q hQ]
    exact (withDensity_absolutelyContinuous _ _).ae_le (Fisher.dates T)
  have hn := hd.mono fun z hz => rpow_nonneg hz.1.le m
  rw [he]
  have hi : Integrable g (μ.withDensity (fun z => ENNReal.ofReal (z.1^m))) ↔
      Integrable (fun z => z.1^m*g z) μ := by
    rw [integrable_withDensity_iff_integrable_smul₀' hm.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    refine integrable_congr ?_
    filter_upwards [hn] with z hz
    simp only [smul_eq_mul,ENNReal.toReal_ofReal hz]
  have hu := integral_withDensity_ofReal μ _ hm hn g
  exact ⟨fun h => ⟨hi.mp h.integrable,hu.symm.le.trans h.upper⟩,
    fun h => ⟨hi.mpr h.integrable,hu.le.trans h.upper⟩⟩

theorem price_one (ht : 0 < T) (hQ : Continuous Q) :
    Dynamic.Budget (Fisher.occupation T Q hQ) (fun _ => 1) T := by
  refine ⟨integrable_const _,le_of_eq ?_⟩
  rw [integral_const,smul_eq_mul,mul_one,Measure.real,Fisher.occupation,
    Measure.compProd_apply_univ,Fisher.times,Measure.restrict_apply_univ,Real.volume_Ioc,
    sub_zero,ENNReal.toReal_ofReal ht.le]

end Morrey

end
end LSV.Calibration.CIR
